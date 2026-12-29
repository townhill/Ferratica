package f64eval

// Complex programs: the values of an expression at complex points, for compile --complex.
//
// THE FORM is that of a Program, postfix code run on a stack, with complex128 values. The walk over the
// tree, the names of the functions and their numbers of arguments are those of the real programs (walk.go).
//
// THE FUNCTIONS. The arithmetic and the powers are in complex_arith.go, the elementary functions in
// complex_elementary.go, and the special functions with a formula of their own in complex_special.go. Every
// other function is evaluated by evalf, one call at a time (ComplexElsewhere). At an argument that is exactly
// real the kernel of the real programs is used where its value is real.
//
// THE BRANCHES are those of evalf: principal, with its values on the cuts. evalf evaluates exact numbers, so
// that an argument is on a cut or it is not. Two things keep that in float64:
//
//   - No sign of a zero. Every value has its zeros positive (plus), and every kernel reads a part that is 0 as
//     "on the axis", never as one of its sides. A negation, a product or a conjugate cannot move a point to
//     the other side of a cut. The products are formed so that a part whose exact value is 0, as the
//     imaginary part of z^2 on the imaginary axis is, comes out as 0 (productDifference).
//   - A part that is 0 only up to rounding, as that of exp(-i*pi), is not read at all. Each value that leads
//     to a branch cut, to a comparison or to a step carries a bound of the errors of its two parts
//     (complexValue). Where that error leaves open the side of the cut, the program does not choose: the
//     value at that point is the one evalf gives for the whole expression. The bounds are a running error
//     analysis to first order, as EvalWithError has. A divisor that may be 0 and an argument that may be a
//     pole or a branch point, as that of 1/sin(pi*z) at z = 1, are decided in the same way.
//
// NO VALUE. A result that is not finite is no complex number. noValue is a value that does not exist, such as
// max(i, 1). lostValue is one that float64 cannot tell: a division by 0, or a step that went out of its range.
// evalf is asked for the whole expression there too: 1/cosh(720+i) has a value although cosh(720+i) has none
// in float64. overflow is a number that is too large.

import (
	"math"
	"strings"

	"ferratica/ast"
)

// ComplexElsewhere builds the evaluation of an expression by evalf, for the symbols names. The function gets
// their values, all finite, and gives a value whose parts are 0 only where evalf's are exactly 0 or below
// float64, TooLarge for one beyond float64, and NoComplexValue where evalf has none.
type ComplexElsewhere func(text string, names []string) (func(values []complex128) complex128, error)

// NoComplexValue is the value of a ComplexElsewhere where there is none.
func NoComplexValue() complex128 { return noValue }

// TooLarge is the value of a ComplexElsewhere for a number beyond float64.
func TooLarge() complex128 { return overflow }

var (
	noValue   = complex(math.NaN(), math.NaN())
	lostValue = complex(math.NaN(), 0)
	overflow  = complex(math.Inf(1), math.Inf(1))
)

func isFinite(z complex128) bool { return finite(real(z)) && finite(imag(z)) }

func isLost(z complex128) bool { return math.IsNaN(real(z)) && !math.IsNaN(imag(z)) }

// plus is z with every zero positive.
func plus(z complex128) complex128 { return complex(real(z)+0, imag(z)+0) }

// number is the value with these parts, or overflow.
func number(re, im float64) complex128 {
	if finite(re) && finite(im) {
		return complex(re+0, im+0)
	}
	if math.IsNaN(re) || math.IsNaN(im) {
		return lostValue
	}
	return overflow
}

// complexValue is a value v with bounds of the errors of its real and imaginary parts, e. An error is 0 only
// for a part that is exact.
type complexValue struct{ v, e complex128 }

// complexUnary is a function of one argument.
type complexUnary struct {
	// kernel is nil for a function that evalf evaluates.
	kernel func(complex128) complex128
	// cut is where the function jumps.
	cut cutKind
	// special is set for a kernel that leaves the arguments at which it gives lostValue to evalf.
	special bool
	// poles is set for a function with poles at which it is infinite.
	poles bool
	// parts is set for re, im, conj, arg and abs, which have no complex derivative.
	parts func(z, e complex128) complex128 // the errors of the value
	// step is a function of a real number, or of the real part with ofRealPart, that jumps.
	step       func(float64) float64
	ofRealPart bool
}

type complexInstr struct {
	op  opcode
	arg int32
	k   complexValue // opConst
	// open is set for a number whose value evalf has to give, with that of the whole expression.
	open bool
	// track is set where the error of the value matters: it leads to a cut.
	track bool
}

// complexCall is one call of a function in a program.
type complexCall struct {
	name, layout string
	arity        int
	unary        *complexUnary
	real         func(float64) float64 // of one argument
	kernel       multiKernel           // of several, at real arguments
	ofOrder      func(int, complex128) complex128
	elsewhere    func([]complex128) complex128
	relative     float64 // the relative error of the real kernel
}

// ComplexProgram is a compiled expression of complex variables. Eval keeps its state in the program: one
// goroutine at a time may use it, and Fork gives another one its own.
type ComplexProgram struct {
	code  []complexInstr
	calls []*complexCall
	nvars int
	stack []complexValue

	text   string
	vars   []string
	evalf  ComplexElsewhere
	whole  func([]complex128) complex128 // the expression by evalf, built when it is first needed
	open   bool                          // the errors leave the value open
	asides int
}

// CompileComplexString parses expr and compiles it with vars, in that order, as the arguments. evalf
// evaluates the functions without a kernel and the points that float64 does not decide; with nil the former
// are refused, and the latter have the value that float64 gives.
func CompileComplexString(expr string, vars []string, evalf ComplexElsewhere) (*ComplexProgram, error) {
	parsed, err := parseExpr(expr)
	if err != nil {
		return nil, err
	}
	t := &complexTarget{p: &ComplexProgram{nvars: len(vars), text: expr, vars: vars, evalf: evalf}, index: map[string]int32{}}
	if err := walk(parsed, vars, t); err != nil {
		return nil, err
	}
	t.markTracked()
	t.p.stack = make([]complexValue, t.maxDepth)
	return t.p, nil
}

// Fork is the same program for another goroutine.
func (p *ComplexProgram) Fork() *ComplexProgram {
	q := *p
	q.stack = make([]complexValue, len(p.stack))
	q.calls = make([]*complexCall, len(p.calls))
	for i, c := range p.calls {
		one := *c
		one.elsewhere = nil
		q.calls[i] = &one
	}
	q.whole = nil
	return &q
}

// NumVars is the number of arguments Eval takes.
func (p *ComplexProgram) NumVars() int { return p.nvars }

// Asides counts the points whose value evalf gave for the whole expression.
func (p *ComplexProgram) Asides() int { return p.asides }

// Eval is the value at a point, whose coordinates are finite, or a value that is not finite where there is
// none. The zeros of its parts are positive.
func (p *ComplexProgram) Eval(args []complex128) complex128 {
	if len(args) != p.nvars {
		panic("f64eval: the number of arguments is not that of the variables")
	}
	p.open = false
	sp := 0
	for i := range p.code {
		in := &p.code[i]
		switch in.op {
		case opConst:
			p.open = p.open || in.open
			p.stack[sp] = in.k
			sp++
		case opVar:
			p.stack[sp] = complexValue{v: plus(args[in.arg])}
			sp++
		default:
			sp = p.apply(in, p.stack, sp)
		}
		if p.open {
			break
		}
	}
	if !p.open && !isLost(p.stack[0].v) {
		return p.stack[0].v
	}
	if p.evalf == nil {
		if p.open { // float64 has to do: the errors are not looked at
			return p.evalAnyway(args)
		}
		return noValue
	}
	if p.whole == nil {
		var err error
		if p.whole, err = p.evalf(p.text, p.vars); err != nil {
			p.whole = func([]complex128) complex128 { return noValue }
		}
	}
	p.asides++
	return plus(p.whole(args))
}

// evalAnyway is Eval where nothing decides the open questions.
func (p *ComplexProgram) evalAnyway(args []complex128) complex128 {
	sp := 0
	for i := range p.code {
		in := p.code[i]
		in.track = false
		switch in.op {
		case opConst:
			p.stack[sp] = complexValue{v: in.k.v}
			sp++
		case opVar:
			p.stack[sp] = complexValue{v: plus(args[in.arg])}
			sp++
		default:
			sp = p.apply(&in, p.stack, sp)
		}
	}
	return p.stack[0].v
}

// apply runs an operation on the values below sp and returns the new top.
func (p *ComplexProgram) apply(in *complexInstr, st []complexValue, sp int) int {
	switch in.op {
	case opNeg:
		a := &st[sp-1]
		if isFinite(a.v) {
			a.v = plus(-a.v)
		}
		return sp
	case opCall:
		st[sp-1] = p.applyUnary(p.calls[in.arg], st[sp-1], in.track)
		return sp
	case opCallN:
		call := p.calls[in.arg]
		sp -= call.arity - 1
		st[sp-1] = p.applyCall(call, st[sp-1:sp-1+call.arity], in.track)
		return sp
	case opSelect:
		sp -= 2
		switch condition := real(st[sp].v); condition {
		case 1:
		case 0:
			st[sp-1] = st[sp+1]
		default:
			st[sp-1] = complexValue{v: noValue}
			if isLost(st[sp].v) {
				st[sp-1].v = lostValue
			}
		}
		return sp
	}
	sp--
	a, b := st[sp-1], st[sp]
	var out complexValue
	switch in.op {
	case opAdd:
		out = addComplex(a, b, in.track)
	case opSub:
		if b.v = plus(-b.v); !isFinite(b.v) {
			b.v = st[sp].v
		}
		out = addComplex(a, b, in.track)
	case opMul:
		out = mulComplex(a, b, in.track)
	case opDiv:
		out = divComplex(a, b, in.track)
	case opPow:
		if p.powerOpen(a, b) {
			p.open = true
			return sp
		}
		out = powComplex(a, b, in.track)
	case opAnd, opOr:
		if truth := connectiveTruth(in.op, real(a.v), real(b.v)); !math.IsNaN(truth) {
			out.v = complex(truth, 0)
		} else if out.v = noValue; isLost(a.v) || isLost(b.v) {
			out.v = lostValue
		}
	default:
		out = p.compare(in.op, a, b)
	}
	st[sp-1] = out
	return sp
}

// compare is max, min or the truth of a comparison. The sides are real, but for = and !=.
func (p *ComplexProgram) compare(op opcode, a, b complexValue) complexValue {
	switch {
	case isLost(a.v) || isLost(b.v) || a.v == overflow || b.v == overflow:
		return complexValue{v: lostValue}
	case !isFinite(a.v) || !isFinite(b.v):
		return complexValue{v: noValue}
	}
	equality := op == opEqual || op == opNotEqual
	if !equality {
		if cutRealLine.open(a.v, a.e) || cutRealLine.open(b.v, b.e) {
			p.open = true
			return a
		}
		if imag(a.v) != 0 || imag(b.v) != 0 {
			return complexValue{v: noValue}
		}
	}
	if op == opMax || op == opMin {
		if real(a.v) < real(b.v) == (op == opMax) {
			return b
		}
		return a
	}
	gapRe, gapIm := math.Abs(real(a.v)-real(b.v)), math.Abs(imag(a.v)-imag(b.v))
	eRe, eIm := real(a.e)+real(b.e), imag(a.e)+imag(b.e)
	if eRe+eIm > 0 && gapRe <= eRe && gapIm <= eIm {
		p.open = true
		return a
	}
	if equality {
		return complexValue{v: complex(truthValue((a.v == b.v) == (op == opEqual)), 0)}
	}
	return complexValue{v: complex(compareTruth(op, real(a.v), real(b.v)), 0)}
}

func truthValue(holds bool) float64 {
	if holds {
		return 1
	}
	return 0
}

// applyUnary is a function of one argument.
func (p *ComplexProgram) applyUnary(call *complexCall, a complexValue, track bool) complexValue {
	f := call.unary
	z := a.v
	if !isFinite(z) {
		if isLost(z) || z == overflow {
			return complexValue{v: lostValue}
		}
		return complexValue{v: noValue}
	}
	if a.e != 0 && f.cut.open(z, a.e) {
		p.open = true
		return a
	}
	if f.step != nil {
		x, e := real(z), real(a.e)
		if !f.ofRealPart && imag(z) != 0 {
			return complexValue{v: noValue}
		}
		v := f.step(x)
		if e > 0 && !(math.Abs(f.step(x+e)-v) < 0.5 && math.Abs(f.step(x-e)-v) < 0.5) {
			p.open = true
			return a
		}
		if math.IsNaN(v) {
			return complexValue{v: noValue}
		}
		out := complexValue{v: number(v, 0)}
		if v != math.Trunc(v) { // frac
			out.e = complex(e, 0)
		}
		return out
	}
	v, relative := p.unaryValue(call, z)
	if f.poles && a.e != 0 && isFinite(v) && size1(v)*size1(a.e) >= 0.25 {
		return complexValue{v: lostValue} // the argument may be the pole
	}
	if !track || !isFinite(v) {
		return complexValue{v: v}
	}
	if f.parts != nil {
		return complexValue{v, f.parts(z, a.e)}
	}
	e := complex(0, 0)
	if a.e != 0 {
		step := stepAt(z, a.e)
		if w, _ := p.unaryValue(call, z+step); isFinite(w) {
			e = spread((w-v)/step, a.e)
		} else {
			e = complex(math.Inf(1), math.Inf(1))
		}
	}
	return complexValue{v, e + ownError(v, relative, exactAxis(z, a.e), z == 0)}
}

// unaryValue is a function at a finite argument, with the relative error of its kernel.
func (p *ComplexProgram) unaryValue(call *complexCall, z complex128) (v complex128, relative float64) {
	if imag(z) == 0 && call.real != nil {
		if r := call.real(real(z)); finite(r) {
			return complex(r+0, 0), call.relative
		}
	}
	if call.unary.kernel != nil {
		if v = call.unary.kernel(z); !call.unary.special || !isLost(v) {
			return v, call.relative
		}
	}
	return p.evalfCall(call, []complex128{z}), elementaryKernelError
}

// evalfCall is the call by evalf.
func (p *ComplexProgram) evalfCall(call *complexCall, args []complex128) complex128 {
	if call.elsewhere == nil {
		call.elsewhere = func([]complex128) complex128 { return noValue }
		if p.evalf != nil {
			text, names := elsewhereText(call.name, call.layout, call.arity)
			if f, err := p.evalf(text, names); err == nil {
				call.elsewhere = f
			}
		}
	}
	v := call.elsewhere(args)
	if v == overflow {
		return v
	}
	if !isFinite(v) {
		// The function has no value there, or evalf cannot find it: nor has the whole expression.
		return noValue
	}
	return plus(v)
}

// applyCall is a function of several arguments.
func (p *ComplexProgram) applyCall(call *complexCall, args []complexValue, track bool) complexValue {
	allReal, exact, lost := true, true, false
	values := make([]complex128, len(args))
	for i, a := range args {
		if !isFinite(a.v) {
			if !isLost(a.v) && a.v != overflow {
				return complexValue{v: noValue}
			}
			lost = true
		}
		if a.e != 0 && cutRealLine.open(a.v, a.e) {
			p.open = true
			return a
		}
		allReal = allReal && imag(a.v) == 0
		exact = exact && imag(a.v) == 0 && imag(a.e) == 0
		values[i] = a.v
	}
	if lost {
		return complexValue{v: lostValue}
	}
	if call.name == "mod" {
		return p.applyMod(args, allReal, track)
	}
	value := func() (complex128, float64) {
		if call.kernel != nil {
			reals := make([]float64, len(values))
			onAxis := true
			for i, z := range values {
				reals[i] = real(z)
				onAxis = onAxis && imag(z) == 0
			}
			if onAxis {
				if r := call.kernel(reals, func([]float64) float64 { return math.NaN() }); finite(r) {
					return complex(r+0, 0), specialKernelError
				}
			}
		}
		if order := real(values[0]); call.ofOrder != nil && imag(values[0]) == 0 && isInteger(order) && math.Abs(order) < 1e6 {
			if v := call.ofOrder(int(order), values[1]); !isLost(v) {
				return v, specialKernelError
			}
		}
		return p.evalfCall(call, values), elementaryKernelError
	}
	v, relative := value()
	if !track || !isFinite(v) {
		return complexValue{v: v}
	}
	e := ownError(v, relative, exact, false)
	for i, a := range args {
		if a.e == 0 {
			continue
		}
		step := stepAt(a.v, a.e)
		values[i] = a.v + step
		if w, _ := value(); isFinite(w) {
			e += spread((w-v)/step, a.e)
		} else {
			e = complex(math.Inf(1), math.Inf(1))
		}
		values[i] = a.v
	}
	return complexValue{v, e}
}

func (p *ComplexProgram) applyMod(args []complexValue, allReal, track bool) complexValue {
	if !allReal {
		return complexValue{v: noValue}
	}
	x, m := real(args[0].v), real(args[1].v)
	ex, em := real(args[0].e), real(args[1].e)
	if ex+em > 0 {
		q := x / m
		e := (ex+math.Abs(q)*em)/math.Abs(m) + unitRoundoff*math.Abs(q)
		if !(math.Floor(q-e) == math.Floor(q+e)) {
			p.open = true
			return args[0]
		}
	}
	v := realMod(x, m)
	if !finite(v) {
		return complexValue{v: noValue}
	}
	if !track {
		return complexValue{v: complex(v+0, 0)}
	}
	return complexValue{complex(v+0, 0), complex(ex+math.Abs(math.Floor(x/m))*em+2*unitRoundoff*math.Abs(x), 0)}
}

// exactAxis reports an argument that is exactly real or exactly imaginary.
func exactAxis(z, e complex128) bool {
	return imag(z) == 0 && imag(e) == 0 || real(z) == 0 && real(e) == 0
}

// leastError is the error of a part that may only have fallen below float64.
const leastError = 0x1p-1070

// ownError bounds the rounding error of a kernel. A part of f(z) that is 0 is exact where the axis on which z is
// makes it so, and otherwise it may have been too small for float64.
func ownError(v complex128, relative float64, onAxis, atZero bool) complex128 {
	size := relative * (math.Abs(real(v)) + math.Abs(imag(v)))
	re, im := size, size
	exactZero := atZero || onAxis && v != 0
	if real(v) == 0 {
		re = leastError
		if exactZero {
			re = 0
		}
	}
	if imag(v) == 0 {
		im = leastError
		if exactZero {
			im = 0
		}
	}
	return complex(re, im)
}

// stepAt is the step over which a function is differentiated: twice the error, along the axis on which z
// exactly is, and away from the real axis, on which the cuts of the functions with one lie.
func stepAt(z, e complex128) complex128 {
	size := math.Max(2*math.Max(real(e), imag(e)), 8*unitRoundoff*math.Max(math.Abs(real(z)), math.Abs(imag(z))))
	if imag(e) == 0 || math.IsInf(size, 1) {
		return complex(size, 0)
	}
	return complex(0, math.Copysign(size, imag(z)))
}

// spread is the error of a value whose derivative is d, for the error e of the argument.
func spread(d, e complex128) complex128 {
	dr, di := math.Abs(real(d)), math.Abs(imag(d))
	return complex(scaled(dr, real(e))+scaled(di, imag(e)), scaled(dr, imag(e))+scaled(di, real(e)))
}

// scaled is d*e, and 0 where e is 0, even for an infinite d.
func scaled(d, e float64) float64 {
	if e == 0 || d == 0 {
		return 0
	}
	return d * e
}

// ---- the code ----

// complexTarget emits the code of a ComplexProgram (walk.go).
type complexTarget struct {
	p        *ComplexProgram
	index    map[string]int32
	depth    int
	maxDepth int
}

func (c *complexTarget) push(in complexInstr) {
	c.p.code = append(c.p.code, in)
	c.depth++
	c.maxDepth = max(c.maxDepth, c.depth)
}

func (c *complexTarget) constant(re, im float64, exact bool) error {
	k := complexValue{v: number(re, im)}
	if !exact {
		k.e = complex(unitRoundoff*math.Abs(re), unitRoundoff*math.Abs(im))
	}
	c.push(complexInstr{op: opConst, k: k})
	return nil
}

func (c *complexTarget) none() { c.push(complexInstr{op: opConst, k: complexValue{v: noValue}}) }

func (c *complexTarget) variable(i int32) { c.push(complexInstr{op: opVar, arg: i}) }

func (c *complexTarget) negate() { c.operation(complexInstr{op: opNeg}, 1) }

func (c *complexTarget) binary(op opcode) { c.operation(complexInstr{op: op}, 2) }

func (c *complexTarget) selection() { c.operation(complexInstr{op: opSelect}, 3) }

func (c *complexTarget) constTail(n int) bool {
	if len(c.p.code) < n {
		return false
	}
	for _, in := range c.p.code[len(c.p.code)-n:] {
		if in.op != opConst {
			return false
		}
	}
	return true
}

// operation emits an operation on n operands, or folds it when they are numbers.
func (c *complexTarget) operation(in complexInstr, n int) {
	c.depth -= n - 1
	if !c.constTail(n) {
		c.p.code = append(c.p.code, in)
		return
	}
	in.track = true
	st := make([]complexValue, n)
	open := false
	from := len(c.p.code) - n
	for i, k := range c.p.code[from:] {
		st[i], open = k.k, open || k.open
	}
	c.p.open = false
	c.p.apply(&in, st, n)
	c.p.code = append(c.p.code[:from], complexInstr{op: opConst, k: st[0], open: open || c.p.open})
	c.p.open = false
}

func (c *complexTarget) constants(n int) ([]float64, bool) {
	if !c.constTail(n) {
		return nil, false
	}
	values := make([]float64, n)
	for i, in := range c.p.code[len(c.p.code)-n:] {
		if imag(in.k.v) != 0 {
			return nil, false
		}
		values[i] = real(in.k.v)
	}
	return values, true
}

func (c *complexTarget) replace(n int, v float64) {
	c.depth -= n
	c.p.code = c.p.code[:len(c.p.code)-n]
	_ = c.constant(v, 0, false)
}

func (c *complexTarget) hasElsewhere() bool { return c.p.evalf != nil }

func (c *complexTarget) knows(name string) bool {
	f, ok := complexFunctions[name]
	return ok && (f.kernel != nil || f.step != nil || c.p.evalf != nil)
}

func (c *complexTarget) call(name string) {
	at, seen := c.index[name]
	if !seen {
		f := complexFunctions[name]
		call := &complexCall{name: name, arity: 1, unary: &f, relative: specialKernelError}
		if f.parts == nil && !elementaryKernels[name] {
			call.real = realFunctions[name] // the elementary functions have formulas for every argument
		}
		if elementaryKernels[name] || f.parts != nil {
			call.relative = elementaryKernelError
		}
		at = int32(len(c.p.calls))
		c.p.calls = append(c.p.calls, call)
		c.index[name] = at
	}
	c.operation(complexInstr{op: opCall, arg: at}, 1)
}

func (c *complexTarget) callN(name, layout string, kernel multiKernel, n int) {
	if multiFunctions[strings.ToLower(name)].kernel == nil && !listFunctions[strings.ToLower(name)] {
		kernel = nil // the kernel is evalf
	}
	if strings.EqualFold(name, "mod") {
		name = "mod"
	}
	c.p.calls = append(c.p.calls, &complexCall{name: name, layout: layout, arity: n, kernel: kernel, ofOrder: complexOfOrder[strings.ToLower(name)]})
	c.operation(complexInstr{op: opCallN, arg: int32(len(c.p.calls) - 1)}, n)
}

// settle lets evalf give the value of the number e where float64 left it open, or one of its parts 0 only up
// to rounding: exp(i*pi) is -1.
func (c *complexTarget) settle(e ast.Expr) {
	if c.p.evalf == nil || !c.constTail(1) {
		return
	}
	in := &c.p.code[len(c.p.code)-1]
	vague := func(x, e float64) bool { return e > 0 && math.Abs(x) <= e }
	k := in.k
	if !in.open && !isLost(k.v) && !vague(real(k.v), real(k.e)) && !vague(imag(k.v), imag(k.e)) {
		return
	}
	f, err := c.p.evalf(ast.Format(e), nil)
	if err != nil {
		return
	}
	if v := f(nil); isFinite(v) {
		v = plus(v)
		in.k = complexValue{v, complex(unitRoundoff*math.Abs(real(v)), unitRoundoff*math.Abs(imag(v)))}
		in.open = false
	}
}

// markTracked finds the instructions whose errors matter: those whose values lead to a cut, a comparison, a
// step or a pole.
func (c *complexTarget) markTracked() {
	code := c.p.code
	operands := make([][]int, len(code))
	var stack []int
	for i := range code {
		n := 0
		switch code[i].op {
		case opConst, opVar:
		case opNeg, opCall:
			n = 1
		case opCallN:
			n = c.p.calls[code[i].arg].arity
		case opSelect:
			n = 3
		default:
			n = 2
		}
		operands[i] = append([]int(nil), stack[len(stack)-n:]...)
		stack = append(stack[:len(stack)-n], i)
	}
	integer := func(at int) bool {
		k := code[at]
		return k.op == opConst && imag(k.k.v) == 0 && real(k.k.v) == math.Trunc(real(k.k.v))
	}
	for i := len(code) - 1; i >= 0; i-- { // an operand comes before its operation
		matters := code[i].track
		switch code[i].op {
		case opCall:
			f := c.p.calls[code[i].arg].unary
			matters = matters || f.cut != cutNone || f.step != nil || f.poles
		case opCallN:
			matters = true
			switch strings.ReplaceAll(strings.ToLower(c.p.calls[code[i].arg].name), "_", "") {
			case "besselj", "besseli": // entire for an integer order
				matters = code[i].track || !integer(operands[i][0])
			}
		case opPow:
			matters = matters || !integer(operands[i][1]) || real(code[operands[i][1]].k.v) < 0
		case opDiv: // the divisor may be 0
			code[operands[i][1]].track = true
		case opMax, opMin, opLess, opLessEqual, opEqual, opNotEqual:
			matters = true
		}
		if matters {
			for _, at := range operands[i] {
				code[at].track = true
			}
		}
	}
}
