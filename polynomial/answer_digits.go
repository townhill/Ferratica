package polynomial

// Numeric values to a chosen number of digits, with the number of digits that are certain (evalf --digits).
//
// HOW. The expression is evaluated in ball arithmetic (internal/ball): every number is a midpoint with a radius
// that bounds all errors, of rounding and of the truncated series alike. When the ball at the end is too wide for the
// digits asked for, or a ball met on the way does not decide a branch or a division, everything is evaluated
// again with twice the precision.
//
// WHAT NO PRECISION DECIDES. sin(pi), sqrt(2)^2-2 or the imaginary part of a sum of conjugate logarithms is 0, and its
// ball holds 0 at every precision. Such questions go to the exact side of the program: the normal form of the
// definite integrals (dfEnv) and simplify (digitsRun.isZero, digitsRun.isReal). A value it proves to be 0 is 0, a
// denominator it proves to be 0 makes the value undefined. What it does not prove stays open: a value that may be 0 has
// no certain digit, and a denominator that may be 0 gives no value.
//
// POINTS. The coordinates are exact numbers, put into the expression before it is evaluated.
//
// BRANCHES. The conventions are those of AnswerEvaluator (answer_numeric_eval.go).

import (
	"errors"
	"fmt"
	"math/big"
	"math/cmplx"
	"sort"
	"strconv"
	"strings"
	"sync"

	"ferratica/ast"
	"ferratica/internal/ball"
	"ferratica/parser"
)

// Coordinate is the value of one symbol at a point: an exact number.
type Coordinate struct {
	expr ast.Expr
	// float is set for a coordinate given as a float64, and short then holds the number that its shortest
	// decimal form writes. The conditions of a function by cases read that one where the two could differ.
	float bool
	short ast.Expr
}

// ErrNotFinite is the error of a coordinate that is infinite or no number.
var ErrNotFinite = errors.New("not finite")

// FloatCoordinate is the number a complex128 is.
func FloatCoordinate(z complex128) (Coordinate, error) {
	if cmplx.IsNaN(z) || cmplx.IsInf(z) {
		return Coordinate{}, ErrNotFinite
	}
	number := func(read func(x float64) *big.Rat) ast.Expr {
		return complexNumberExpr(ast.NewNumberLiteral(read(real(z))), ast.NewNumberLiteral(read(imag(z))))
	}
	return Coordinate{
		expr:  number(func(x float64) *big.Rat { return new(big.Rat).SetFloat64(x) }),
		float: true,
		short: number(func(x float64) *big.Rat {
			q, _ := new(big.Rat).SetString(strconv.FormatFloat(x, 'g', -1, 64))
			return q
		}),
	}, nil
}

// ReadCoordinate reads a coordinate from the texts of its real and imaginary parts ("" for none): a decimal number,
// "1e-7" included, a fraction or an expression without symbols, such as pi/3.
func ReadCoordinate(re, im string) (Coordinate, error) {
	parts := [2]ast.Expr{ast.NewNumberLiteral(nil), ast.NewNumberLiteral(nil)}
	for i, text := range []string{re, im} {
		if text = strings.TrimSpace(text); text == "" && i == 1 {
			continue
		}
		if q, ok := readDecimal(text); ok {
			parts[i] = ast.NewNumberLiteral(q)
			continue
		}
		if NIntegrateInfiniteBound(text) || strings.EqualFold(text, "nan") {
			return Coordinate{}, fmt.Errorf("%q: %w", text, ErrNotFinite)
		}
		e, errs := parser.Parse(text)
		if len(errs) > 0 || e == nil {
			return Coordinate{}, fmt.Errorf("%q is not a number", text)
		}
		if name := unboundDigitsSymbol(e); name != "" {
			return Coordinate{}, fmt.Errorf("%q is not a number: it holds the symbol %s", text, name)
		}
		parts[i] = e
	}
	return Coordinate{expr: complexNumberExpr(parts[0], parts[1])}, nil
}

// maxDecimalExponent bounds the exponent of a coordinate that is kept as a fraction.
const maxDecimalExponent = 100000

// readDecimal reads a decimal number or a fraction, exactly.
func readDecimal(text string) (*big.Rat, bool) {
	if strings.ContainsAny(text, "_xXpPbBoO") {
		return nil, false // the other notations of big.Rat
	}
	if i := strings.IndexAny(text, "eE"); i >= 0 {
		if n, err := strconv.Atoi(text[i+1:]); err != nil || n > maxDecimalExponent || n < -maxDecimalExponent {
			return nil, false
		}
	}
	return new(big.Rat).SetString(text)
}

func complexNumberExpr(re, im ast.Expr) ast.Expr {
	if im.IsZero() {
		return re
	}
	unit := ast.NewComplex(new(big.Float), big.NewFloat(1))
	if re.IsZero() {
		return ast.NewMul(im, unit)
	}
	return ast.NewAdd(re, ast.NewMul(im, unit))
}

// ValueKind says what kind of value or failure a DigitsValue is.
type ValueKind int

const (
	ValueFound       ValueKind = iota
	ValueUndefined             // the expression has no value there: a pole, no case that applies, an infinite symbol
	ValueUnsupported           // the value could not be computed
	ValueUnbound               // a symbol without a number
)

// DigitsValue is the value of an expression at one point.
type DigitsValue struct {
	Kind ValueKind
	// Re and Im are the parts, in the form of FormatAnswerValue; "0.0" is the number 0.
	Re, Im string
	// Digits is how many digits of each part, from the first, are those of the exact value rounded to as many as are
	// printed. It is the smaller number of the two parts; a part that is exactly 0 does not count.
	Digits int
	// Err is the reason there is no value.
	Err string
}

// DigitsEvaluator evaluates one expression at many points. Eval may be called concurrently.
type DigitsEvaluator struct {
	answer, variable string
	expr             ast.Expr
	blocks           []numericRootSumBlock
	old              *AnswerEvaluator
}

// NewDigitsEvaluator reads an expression, or an answer of the integrator with its sums over roots.
func NewDigitsEvaluator(answer, variable string) (*DigitsEvaluator, error) {
	old, err := NewAnswerEvaluator(answer, variable)
	if err != nil {
		return nil, err
	}
	old.EvaluateSteps()
	return &DigitsEvaluator{answer: answer, variable: variable, expr: old.expr, blocks: old.blocks, old: old}, nil
}

// digitsWork bounds the work for one value, in multiplications of 64-bit words.
const digitsWork = int64(5e9)

// Eval is the value at a point, with the number of significant digits asked for.
func (ev *DigitsEvaluator) Eval(point map[string]Coordinate, digits int) DigitsValue {
	run := &digitsRun{point: point, digits: digits, work: digitsWork, zeros: map[string]bool{}, reals: map[string]bool{}}
	var value DigitsValue
	stopped := ball.Catch(func() { value = run.evaluate(ev) })
	if stopped == nil {
		return value
	}
	switch stopped.Kind {
	case ball.Undefined:
		return DigitsValue{Kind: ValueUndefined, Err: stopped.Reason}
	case ball.Precision, ball.Limit:
		if stopped.Kind == ball.Limit && digits > 1000 {
			return ev.Eval(point, 1000)
		}
		// The value of the 256-bit evaluator, which reads a number that is real up to rounding as real. Nothing
		// bounds its error, so no digit of it is certain.
		if v, ok := ev.uncertain(point); ok && !run.openDivisor && (v.Re.Sign() != 0 || v.Im.Sign() != 0) {
			return DigitsValue{Re: FormatAnswerValue(v.Re, min(digits, 25)), Im: FormatAnswerValue(v.Im, min(digits, 25))}
		}
	}
	if run.unbound != "" {
		return DigitsValue{Kind: ValueUnbound, Err: stopped.Reason}
	}
	return DigitsValue{Kind: ValueUnsupported, Err: stopped.Reason}
}

// digitsExact is held while the exact side works: Eval may be called for many points at once, and the simplifier
// and its caches are not made for that.
var digitsExact sync.Mutex

func (d *digitsRun) exactly(f func()) {
	if d.holdsExact {
		f()
		return
	}
	digitsExact.Lock()
	d.holdsExact = true
	defer func() {
		d.holdsExact = false
		digitsExact.Unlock()
	}()
	f()
}

func (ev *DigitsEvaluator) uncertain(point map[string]Coordinate) (AnswerValue, bool) {
	at := make(map[string]complex128, len(point))
	for name, c := range point {
		part := &digitsRun{digits: 17, work: digitsWork, round: 1, zeros: map[string]bool{}, reals: map[string]bool{}}
		var z ball.Complex
		if ball.Catch(func() {
			part.c = ball.NewCtx(128, digitsWork)
			z = part.value(part.build(c.expr)).b
		}) != nil {
			return AnswerValue{}, false
		}
		re, _ := z.Re.Mid().Float64()
		im, _ := z.Im.Mid().Float64()
		at[name] = complex(re, im)
	}
	digitsExact.Lock()
	defer digitsExact.Unlock()
	v := ev.old.Eval(at)
	return v, v.Err == ""
}

// digitsRun is the evaluation of one expression at one point.
type digitsRun struct {
	point  map[string]Coordinate
	digits int
	work   int64

	c     ball.Ctx
	round int // the attempts so far; the exact side is asked from the second on
	last  bool

	zeros, reals map[string]bool // what the exact side has said
	unbound      string
	openDivisor  bool // a divisor may be 0
	holdsExact   bool // this run holds digitsExact
	ballsOnly    bool // the exact side is not asked: the equation solver, which it may use itself, is running
	shared       map[digitsKey]*digitsNode
	blocks       []*digitsBlock
	turns        int          // the bits of the largest angle
	rootValue    digitsNumber // the root whose term is being evaluated
}

func fail(kind ball.Kind, format string, args ...any) { ball.Fail(kind, fmt.Sprintf(format, args...)) }

// shortText is an expression for a message.
func shortText(e ast.Expr) string {
	text := []rune(ast.Format(e))
	if len(text) > 60 {
		return string(text[:57]) + "..."
	}
	return string(text)
}

func (d *digitsRun) evaluate(ev *DigitsEvaluator) DigitsValue {
	put := func(e ast.Expr) ast.Expr { return d.putPoint(e, false) }
	expr := put(ev.expr)
	d.checkSymbols(expr, ev.blocks)
	base := uint(float64(d.digits)*3.33) + 64
	limit := uint(max(int(4*base), 4096))

	expr = d.withoutCases(expr, base, limit)
	d.shared = map[digitsKey]*digitsNode{}
	for _, b := range ev.blocks {
		d.blocks = append(d.blocks, d.buildBlock(b, put))
	}
	root := d.build(expr)

	var v digitsNumber
	for prec := base; ; prec *= 2 {
		if needed := base + uint(d.turns); prec < needed {
			prec = needed
		}
		d.last = prec >= limit
		stopped := d.attempt(prec, func() { v = d.value(root) })
		if stopped == nil {
			if value, done := d.write(root, v); done {
				return value
			}
			continue
		}
		if stopped.Kind != ball.Precision || d.last {
			panic(stopped)
		}
	}
}

// attempt runs f at a precision.
func (d *digitsRun) attempt(prec uint, f func()) *ball.Stop {
	d.c = ball.NewCtx(prec, d.work)
	d.round++
	return ball.Catch(f)
}

// putPoint puts the coordinates of the point into e.
func (d *digitsRun) putPoint(e ast.Expr, short bool) ast.Expr {
	if len(d.point) == 0 {
		return e
	}
	return mapExprAST(e, func(n ast.Expr) ast.Expr {
		s, ok := n.(*ast.Symbol)
		if !ok {
			return n
		}
		c, ok := d.point[s.Name]
		if !ok {
			c, ok = d.point[strings.ToLower(s.Name)]
		}
		switch {
		case !ok:
			return n
		case short && c.float:
			return c.short
		}
		return c.expr
	})
}

func isInfiniteName(name string) bool {
	switch strings.ToLower(name) {
	case "oo", "inf", "infinity", "∞":
		return true
	}
	return false
}

func digitsConstant(name string) bool {
	switch strings.ToLower(name) {
	case "pi", "e", "eulergamma", "catalan":
		return true
	}
	return false
}

// unboundDigitsSymbol is the first symbol of e, in name order, that is no constant; "" for none.
func unboundDigitsSymbol(e ast.Expr, local ...string) string {
	var names []string
	mapExprAST(e, func(n ast.Expr) ast.Expr {
		if s, ok := n.(*ast.Symbol); ok && !digitsConstant(s.Name) && (len(local) == 0 || s.Name != local[0]) {
			names = append(names, s.Name)
		}
		return n
	})
	if len(names) == 0 {
		return ""
	}
	sort.Strings(names)
	return names[0]
}

func (d *digitsRun) checkSymbols(e ast.Expr, blocks []numericRootSumBlock) {
	check := func(e ast.Expr, local ...string) {
		name := unboundDigitsSymbol(e, local...)
		if name == "" {
			return
		}
		if isInfiniteName(name) {
			if sign, ok := onlyInfinite(e); ok {
				fail(ball.Undefined, "the value is infinite: %s", sign)
			}
			fail(ball.Undefined, "%s is infinite, not a number", name)
		}
		d.unbound = name
		fail(ball.Unsupported, "unbound symbol %s", name)
	}
	check(e)
	for _, b := range blocks {
		for _, part := range []ast.Expr{b.rootPoly, b.coeff, b.arg} {
			check(d.putPoint(part, false), b.zVar)
		}
	}
}

// onlyInfinite reads oo and -oo.
func onlyInfinite(e ast.Expr) (string, bool) {
	switch n := e.(type) {
	case *ast.Symbol:
		return n.Name, isInfiniteName(n.Name)
	case *ast.UnaryExpr:
		text, ok := onlyInfinite(n.Expr)
		if n.Op == ast.UnaryMinus {
			if strings.HasPrefix(text, "-") {
				return text[1:], ok
			}
			return "-" + text, ok
		}
		return text, ok
	}
	return "", false
}

// ---- the exact side ----

// maxExactNodes bounds the size of an expression that is given to simplify.
const maxExactNodes = 400

func exprSize(e ast.Expr) int {
	size := 0
	mapExprAST(e, func(n ast.Expr) ast.Expr { size++; return n })
	return size
}

// isZero reports that e is proved to be 0. It is asked only when a first evaluation could not tell e from 0.
func (d *digitsRun) isZero(e ast.Expr) bool {
	if e == nil || d.ballsOnly || d.round < 2 || exprSize(e) > maxExactNodes {
		return false
	}
	if known, ok := d.partIsZero(e); ok {
		return known
	}
	text := ast.Format(e)
	known, seen := d.zeros[text]
	if !seen {
		d.exactly(func() {
			known = decideConstants(ast.NewCall(ast.EqualHead, e, ast.NewNumberLiteral(nil))) == pwTrue
			if !known {
				simple, err := SimplifyAutoString(text)
				known = err == nil && simple == "0"
			}
		})
		d.zeros[text] = known
	}
	return known
}

// isInteger reports that e is proved to be n.
func (d *digitsRun) isInteger(e ast.Expr, n *big.Int) bool {
	const longest = 4096 // bits of n
	return e != nil && n.BitLen() <= longest && d.isZero(ast.NewSub(e, ast.NewNumberLiteral(new(big.Rat).SetInt(n))))
}

// isReal reports that e is proved to be real.
func (d *digitsRun) isReal(e ast.Expr) bool {
	if e == nil || d.ballsOnly || d.round < 2 || exprSize(e) > maxExactNodes {
		return false
	}
	text := ast.Format(e)
	known, seen := d.reals[text]
	if seen {
		return known
	}
	d.reals[text] = false // while it is being decided
	if holdsParts(e) {
		known = d.withPartsIsReal(e)
		d.reals[text] = known
		return known
	}
	d.exactly(func() {
		v := newDfEnv()
		dfTry(func() {
			u := v.fromAST(e)
			known = u.isConstant() && v.isReal(u)
		})
		if !known {
			known = d.realWhenSimplified(text)
		}
	})
	d.reals[text] = known
	return known
}

func (d *digitsRun) realWhenSimplified(text string) bool {
	simple, err := SimplifyAutoString(text)
	if err != nil || simple == text {
		return false
	}
	e, errs := parser.Parse(simple)
	if len(errs) > 0 || e == nil {
		return false
	}
	part := &digitsRun{zeros: d.zeros, reals: d.reals, c: d.c, round: 1, shared: map[digitsKey]*digitsNode{}}
	real := false
	ball.Catch(func() { real = part.value(part.build(e)).b.IsReal() })
	return real
}

// ---- cases ----

// withoutCases takes the functions by cases out of e: each condition is decided at the point.
func (d *digitsRun) withoutCases(e ast.Expr, base, limit uint) ast.Expr {
	if !holdsCases(e) {
		return e
	}
	var failed *ball.Stop
	reduced := pwReduce(e, func(comparison ast.Expr) pwTruth {
		if failed != nil {
			return pwNone
		}
		truth := pwOpen
		for prec := base; truth == pwOpen; prec *= 2 {
			stopped := d.attempt(prec, func() { truth = d.compare(comparison, prec >= limit) })
			if stopped != nil && (stopped.Kind != ball.Precision || prec >= limit) {
				failed = &ball.Stop{Kind: stopped.Kind, Reason: fmt.Sprintf("the condition %s has no truth value: %s",
					shortText(comparison), stopped.Reason)}
				return pwNone
			}
		}
		return truth
	})
	d.round = 0
	if failed != nil {
		panic(failed)
	}
	if isPwUndefined(reduced) {
		fail(ball.Undefined, "%s", noCaseApplies)
	}
	return reduced
}

func (d *digitsRun) compare(comparison ast.Expr, last bool) pwTruth {
	sign, left, right, _ := ast.ComparisonParts(comparison)
	d.shared = map[digitsKey]*digitsNode{}
	l, r := d.build(left), d.build(right)
	a, b := d.value(l), d.value(r)
	equality := sign == ast.EqualHead || sign == ast.NotEqualHead
	if !equality {
		for i, side := range []digitsNumber{a, b} {
			n := []*digitsNode{l, r}[i]
			if side.b.IsReal() || d.isReal(n.e) {
				continue
			}
			if s, known := side.b.Im.Sign(); known && s != 0 {
				fail(ball.Undefined, "a side is not real")
			}
			fail(ball.Precision, "whether a side is real is not decided")
		}
	}
	gap := d.c.Sub(a.b, b.b)
	near := false // so near that the rounding of a coordinate may decide
	if s, known := gap.Re.Sign(); known && s != 0 {
		size := max(a.b.Re.Mid().MantExp(nil), b.b.Re.Mid().MantExp(nil))
		near = d.holdsFloat() && gap.Re.Mid().MantExp(nil) < size-caseTieBits
		if !near {
			return compareSign(sign, s)
		}
	} else if s, known := gap.Im.Sign(); equality && known && s != 0 {
		return pwTruthOf(sign == ast.NotEqualHead)
	}
	if !near && d.round < 2 {
		fail(ball.Precision, "")
	}
	if near {
		comparison = d.shortComparison(comparison)
	}
	if comparison = d.withoutParts(comparison); comparison != nil {
		if truth := decideConstants(comparison); truth != pwOpen || !last {
			return truth
		}
	} else if !last {
		return pwOpen
	}
	fail(ball.Precision, "whether it holds is not decided")
	return pwOpen
}

func (d *digitsRun) holdsFloat() bool {
	for _, c := range d.point {
		if c.float {
			return true
		}
	}
	return false
}

// shortComparison reads the float64 coordinates in e as the numbers their shortest decimal forms write: x = 1/10 holds
// for the coordinate 0.1.
func (d *digitsRun) shortComparison(e ast.Expr) ast.Expr {
	short := map[string]ast.Expr{}
	for _, c := range d.point {
		if c.float {
			short[ast.Format(c.expr)] = c.short
		}
	}
	return mapExprAST(e, func(n ast.Expr) ast.Expr {
		switch n.(type) {
		case *ast.NumberLiteral, *ast.BinaryExpr:
			if s := short[ast.Format(n)]; s != nil {
				return s
			}
		}
		return n
	})
}

// ---- output ----

// write is the value with its digits; done is false when more precision could give more of them.
func (d *digitsRun) write(root *digitsNode, v digitsNumber) (value DigitsValue, done bool) {
	digits := d.digits
	done = true
	part := func(a ball.Real, exact *big.Rat, zero func() bool) string {
		if exact != nil {
			return ball.RatDecimal(exact, d.digits)
		}
		if a.HasZero() && !a.IsZero() && zero() {
			return "0.0"
		}
		text, certain := d.c.Decimal(a, d.digits)
		if certain < d.digits && certain > 0 && d.last {
			// Every precision leaves open how a number halfway between two decimal ones is rounded.
			if q := d.exactPart(root, a); q != nil {
				return ball.RatDecimal(q, d.digits)
			}
		}
		if certain < d.digits && !d.last {
			done = false
		}
		digits = min(digits, certain)
		return text
	}
	var re, im *big.Rat
	if v.lin != nil && v.lin.pi.isZero() {
		re, im = v.lin.one.re, v.lin.one.im
	}
	timesI := func() ast.Expr { return ast.NewMul(ast.NewComplex(new(big.Float), big.NewFloat(1)), root.e) }
	value.Im = part(v.b.Im, im, func() bool { return d.isReal(root.e) || d.isZero(root.e) })
	value.Re = part(v.b.Re, re, func() bool {
		if value.Im == "0.0" {
			return d.isZero(root.e)
		}
		return d.isReal(timesI())
	})
	value.Digits = digits
	return value, done
}

// exactPart is the rational number that the real expression is, if simplify finds one inside the ball.
func (d *digitsRun) exactPart(root *digitsNode, a ball.Real) *big.Rat {
	if root.e == nil || exprSize(root.e) > maxExactNodes || !d.isReal(root.e) {
		return nil
	}
	e := d.withoutParts(root.e)
	if e == nil {
		return nil
	}
	simple, err := SimplifyAutoString(ast.Format(e))
	if err != nil {
		return nil
	}
	e, errs := parser.Parse(simple)
	if len(errs) > 0 || e == nil {
		return nil
	}
	q, _, ok := evalGaussianConstant(e)
	if !ok || q.im.Sign() != 0 {
		return nil
	}
	if gap := d.c.Sub(ball.FromReal(a), ball.FromReal(d.c.Rat(q.re))); !gap.HasZero() {
		return nil
	}
	return q.re
}

// ---- numbers ----

// digitsLinear is one + pi*pi with Gaussian rational coefficients.
type digitsLinear struct{ one, pi gaussianRat }

// digitsNumber is a value: its ball, and its exact form where it is a digitsLinear.
type digitsNumber struct {
	b   ball.Complex
	lin *digitsLinear
}

// maxLinearBits bounds the size of a number that is kept exactly.
const maxLinearBits = 40000

func gaussianBits(z gaussianRat) int {
	bits := 0
	for _, q := range []*big.Rat{z.re, z.im} {
		bits = max(bits, max(q.Num().BitLen(), q.Denom().BitLen()))
	}
	return bits
}

func gaussianInt(re, im int64) gaussianRat {
	return gaussianRat{new(big.Rat).SetInt64(re), new(big.Rat).SetInt64(im)}
}

func (d *digitsRun) gaussianBall(z gaussianRat) ball.Complex {
	return ball.Complex{Re: d.c.Rat(z.re), Im: d.c.Rat(z.im)}
}

func (d *digitsRun) exact(l digitsLinear) digitsNumber {
	v := d.gaussianBall(l.one)
	if !l.pi.isZero() {
		v = d.c.Add(v, d.c.Mul(d.gaussianBall(l.pi), ball.FromReal(d.c.Pi())))
	}
	if max(gaussianBits(l.one), gaussianBits(l.pi)) > maxLinearBits {
		return digitsNumber{b: v}
	}
	return digitsNumber{b: v, lin: &l}
}

func (d *digitsRun) rational(q *big.Rat) digitsNumber {
	return d.exact(digitsLinear{one: gaussianRat{q, new(big.Rat)}, pi: gaussianInt(0, 0)})
}

func (d *digitsRun) integer(n int64) digitsNumber { return d.rational(new(big.Rat).SetInt64(n)) }

func inexact(b ball.Complex) digitsNumber { return digitsNumber{b: b} }

// number is the Gaussian rational that the value is.
func (v digitsNumber) number() (gaussianRat, bool) {
	if v.lin == nil || !v.lin.pi.isZero() {
		return gaussianRat{}, false
	}
	return v.lin.one, true
}

// rat is the rational number that the value is.
func (v digitsNumber) rat() (*big.Rat, bool) {
	z, ok := v.number()
	if !ok || z.im.Sign() != 0 {
		return nil, false
	}
	return z.re, true
}

func (d *digitsRun) add(a, b digitsNumber, minus bool) digitsNumber {
	if a.lin != nil && b.lin != nil {
		sum := func(x, y gaussianRat) gaussianRat {
			if minus {
				return gaussianRat{new(big.Rat).Sub(x.re, y.re), new(big.Rat).Sub(x.im, y.im)}
			}
			return gaussianRat{new(big.Rat).Add(x.re, y.re), new(big.Rat).Add(x.im, y.im)}
		}
		return d.exact(digitsLinear{sum(a.lin.one, b.lin.one), sum(a.lin.pi, b.lin.pi)})
	}
	if minus {
		return inexact(d.c.Sub(a.b, b.b))
	}
	return inexact(d.c.Add(a.b, b.b))
}

func (d *digitsRun) mul(a, b digitsNumber) digitsNumber {
	if a.lin != nil && b.lin != nil {
		if _, ok := a.number(); !ok {
			a, b = b, a
		}
		if z, ok := a.number(); ok {
			return d.exact(digitsLinear{z.mul(b.lin.one), z.mul(b.lin.pi)})
		}
	}
	return inexact(d.c.Mul(a.b, b.b))
}

func (d *digitsRun) div(a, b digitsNumber) digitsNumber {
	inverse := func(z gaussianRat) gaussianRat {
		norm := z.norm()
		return gaussianRat{new(big.Rat).Quo(z.re, norm), new(big.Rat).Neg(new(big.Rat).Quo(z.im, norm))}
	}
	if a.lin != nil && b.lin != nil {
		switch {
		case b.lin.pi.isZero():
			w := inverse(b.lin.one)
			return d.exact(digitsLinear{w.mul(a.lin.one), w.mul(a.lin.pi)})
		case b.lin.one.isZero() && a.lin.one.isZero():
			return d.exact(digitsLinear{inverse(b.lin.pi).mul(a.lin.pi), gaussianInt(0, 0)})
		}
	}
	return inexact(d.c.Div(a.b, b.b))
}

// ---- the tree ----

type digitsOp int

const (
	digitsNumberOp   digitsOp = iota
	digitsPi                  // the constants pi, e and EulerGamma
	digitsE                   //
	digitsGamma               //
	digitsCatalan             // Catalan's constant
	digitsSum                 // the kids with their signs
	digitsProduct             // the kids, dividing by those marked
	digitsPower               //
	digitsCall                //
	digitsList                // a parameter list
	digitsRootSum             // a sum over the roots of a polynomial
	digitsRoot                // the root in such a sum
	digitsRootNumber          // an algebraic number RootOf(P, k)
)

// digitsKey identifies the value of an expression up to its sign: equal keys and signs mean equal values. The operands
// of sums and products are in a fixed order, so that a conjugate is recognized however it is written.
type digitsKey [16]byte

type digitsSigned struct {
	key   digitsKey
	minus bool
}

// digitsNode is an expression that is evaluated.
type digitsNode struct {
	op     digitsOp
	e      ast.Expr // for the exact side; nil inside a sum over roots
	value  digitsLinear
	name   string // of the function
	kids   []*digitsNode
	minus  []bool // a term that is subtracted, a factor that divides
	block  int
	number rootNumber // for digitsRootNumber
	inRoot bool       // it holds the root of the enclosing sum

	self, conjugate, conj digitsSigned

	partCall string // re, im, arg or conj for a call of it (answer_digits_parts.go)
	parts    bool   // such a call is in it

	// The value of the latest evaluation. safe: no function in it was evaluated on its branch cut, so that the value
	// of the conjugate expression is the conjugate value.
	round int
	v     digitsNumber
	safe  bool
}
