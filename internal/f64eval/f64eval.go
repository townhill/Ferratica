// Package f64eval compiles an expression once into a program that evaluates it in float64 at
// many points, for the CLI's compile command.
//
// THE FORM. The expression is parsed once and compiled into postfix bytecode: one instruction per
// node, run on a stack of float64 values. A call runs the instructions and nothing else: it does
// not read the text, walk the syntax tree or rewrite anything. A subtree without variables is
// folded into one constant while the code is emitted (a peephole on the last instructions), with
// the same float64 operations, in the same order, as the call would have run, so folding never
// changes a value.
//
// THE ARITHMETIC is IEEE double, operation by operation in the order the expression is written:
// the value is that of a plain double-precision evaluation of the tree. sin and cos are correctly
// rounded (crtrig.go says why); the other elementary functions, erf, erfc, gamma and loggamma are Go's
// math package, guarded where it fails on a representable value (realLog, realPow, realExp and the
// hyperbolic kernels). A value that is not real on the principal branch (sqrt or log of a negative number,
// cbrt of a negative number, which is the principal z^(1/3), a negative number to a non-integer power,
// arcsin(2)) is NaN, as is any later value computed from it, and a pole gives an infinity or NaN. The
// caller reports a value that is not finite as missing.
//
// THE FUNCTIONS are all those of the evaluator behind evalf (polynomial.AnswerEvaluator), under every name
// it reads, with its conventions and its principal branches restricted to real values, and round, trunc,
// frac and mod. The special functions of one argument are in special.go, those of several in
// special_multi.go, special_hyper.go and special_bessel.go, and their measured accuracy in accuracy.go. evalf's Ei(x), Ci(x),
// Chi(x) and ln Gamma(x) contain ln x, and so have an imaginary part for x < 0, as li(x) = Ei(ln x) has for
// x < 1: they are NaN there, not the real part. round takes a half to the even integer, trunc goes towards 0, frac(x) is
// x - trunc(x), and mod(x, m) is x - m floor(x/m), with the sign of m.
//
// THE FALLBACK. A few functions and arguments have no kernel here. Their calls go to the evaluator that the
// caller gives to CompileStringWith (type Elsewhere); accuracy.go lists them and says what they cost.
//
// CASES. A function by cases, piecewise(value, condition, ..., otherwise), has the value of the
// first condition that holds, whatever the other values are. A condition is 1, 0, or NaN when it has
// no truth value, because a side of a comparison is not finite; the function is NaN where such a
// condition is reached, and where none holds. = and != compare the two float64 values exactly.
// heaviside(0) is NaN: its value is a convention that this program does not fix.
package f64eval

import (
	"fmt"
	"math"
	"slices"
	"sort"
	"strings"

	"ferratica/ast"
	"ferratica/parser"
)

// SyntaxError is an expression the parser cannot read.
type SyntaxError struct{ msg string }

func (e *SyntaxError) Error() string { return e.msg }

// UnboundError is a symbol that is neither a variable of the program nor a constant.
type UnboundError struct{ Name string }

func (e *UnboundError) Error() string {
	return fmt.Sprintf("the symbol %s is not among the variables", e.Name)
}

// UnsupportedError is an expression that has no float64 evaluation: a function that evalf does not
// evaluate, the imaginary unit, a list.
type UnsupportedError struct{ msg string }

func (e *UnsupportedError) Error() string { return e.msg }

type opcode uint8

const (
	opConst opcode = iota // push k
	opVar                 // push args[arg]
	opAdd
	opSub
	opMul
	opDiv
	opPow
	opNeg
	opCall  // replace the top by funcs[arg](top)
	opCallN // replace the arguments of calls[arg], the last on top, by its value
	opMax
	opMin
	// The truth of a comparison or a connective: 1, 0, or NaN for none.
	opLess
	opLessEqual
	opEqual
	opNotEqual
	opAnd
	opOr
	opSelect // value, condition, rest: the value where the condition is 1, the rest where it is 0
)

type instr struct {
	op  opcode
	arg int32
	k   float64
}

// Program is a compiled expression. Its Eval reuses one value stack, so one Program must not be
// evaluated from two goroutines at once.
type Program struct {
	code  []instr
	funcs []func(float64) float64
	// funcErrors holds the relative error of each of funcs at an exact argument (rounding.go).
	funcErrors []float64
	calls      []*callN
	nvars      int
	stack      []float64
}

// Functions lists, sorted, the lower-case names of the functions a Program evaluates. A name
// is matched without regard to case, as evalf matches it. The names of FurtherNames are left out.
func Functions() []string {
	out := make([]string, 0, len(realFunctions)+len(multiFunctions)+len(listFunctions)+len(zeroFunctions)+2)
	out = append(out, "max", "min") // of any number of arguments
	for name := range realFunctions {
		out = append(out, name)
	}
	for name := range multiFunctions {
		if _, unary := realFunctions[name]; !unary {
			out = append(out, name)
		}
	}
	for name := range listFunctions {
		out = append(out, name)
	}
	for name := range zeroFunctions {
		out = append(out, name)
	}
	out = slices.DeleteFunc(out, func(name string) bool { return slices.Contains(furtherNames, name) })
	sort.Strings(out)
	return out
}

// furtherNames are evaluated, but are not in Functions: diff takes the names it does not read as undefined
// functions from Functions, and omega(t), above all, is one there. omega(n, k) is the root of unity
// exp(2 pi i k/n) in answers of the integrator.
var furtherNames = []string{"lambert_w", "omega", "polylogarithm"}

// FurtherNames lists the names a Program evaluates that Functions leaves out.
func FurtherNames() []string { return slices.Clone(furtherNames) }

// realFunctions are the real float64 kernels. Each is the principal branch of the function evalf
// evaluates under the same name, restricted to the real arguments where that value is real, and
// NaN elsewhere (math.Sqrt, math.Log, math.Asin, math.Acos, math.Acosh and math.Atanh already
// return NaN outside their real domains).
var realFunctions = map[string]func(float64) float64{
	"sqrt": math.Sqrt,
	"exp":  realExp,
	"log":  realLog,
	"ln":   realLog,
	"sin":  Sin,
	"cos":  Cos,
	"tan":  math.Tan,
	"sec":  func(x float64) float64 { return 1 / Cos(x) },
	"csc":  func(x float64) float64 { return 1 / Sin(x) },
	"cot":  func(x float64) float64 { return Cos(x) / Sin(x) },
	// The hyperbolic kernels below (hyperbolicSinh, ...) avoid an overflow in an intermediate
	// result whose final value is representable.
	"sinh": hyperbolicSinh,
	"cosh": hyperbolicCosh,
	"tanh": math.Tanh,
	"sech": hyperbolicSech,
	"csch": hyperbolicCsch,
	"coth": func(x float64) float64 { return 1 / math.Tanh(x) },
	// arcsin, arccos, arctan and their hyperbolic forms: principal values, NaN where the principal
	// value is not real (|x| > 1 for arcsin, arccos and arctanh, x < 1 for arccosh).
	"asin":    math.Asin,
	"arcsin":  math.Asin,
	"acos":    math.Acos,
	"arccos":  math.Acos,
	"atan":    math.Atan,
	"arctan":  math.Atan,
	"asinh":   math.Asinh,
	"arcsinh": math.Asinh,
	"acosh":   math.Acosh,
	"arccosh": math.Acosh,
	"atanh":   math.Atanh,
	"arctanh": math.Atanh,
	// acoth(x) = atanh(1/x), asech(x) = acosh(1/x), acsch(x) = asinh(1/x): real exactly where the
	// principal value is (|x| > 1, 0 < x <= 1, x != 0).
	"acoth":   func(x float64) float64 { return math.Atanh(1 / x) },
	"arccoth": func(x float64) float64 { return math.Atanh(1 / x) },
	"asech":   hyperbolicAsech,
	"arcsech": hyperbolicAsech,
	"acsch":   hyperbolicAcsch,
	"arccsch": hyperbolicAcsch,
	// cbrt is the principal z^(1/3) in this program, not the real cube root: for x < 0 its value
	// is not real.
	"cbrt": func(x float64) float64 {
		if x < 0 {
			return math.NaN()
		}
		return math.Cbrt(x)
	},
	// arccot(x) = arctan(1/x), arcsec(x) = arccos(1/x), arccsc(x) = arcsin(1/x), as evalf defines them.
	"acot":   reciprocal(math.Atan),
	"arccot": reciprocal(math.Atan),
	"asec":   reciprocal(math.Acos),
	"arcsec": reciprocal(math.Acos),
	"acsc":   reciprocal(math.Asin),
	"arccsc": reciprocal(math.Asin),
	// The special functions (special.go). Those with a logarithm in their definition, Ei, li, Ci, Chi and
	// loggamma, are evalf's principal branches, which are not real for x < 0 (for x < 1, li).
	"erf":         math.Erf,
	"erfc":        math.Erfc,
	"erfi":        realErfi,
	"fresnels":    realFresnelS,
	"fresnelc":    realFresnelC,
	"ei":          realEi,
	"li":          realLi,
	"si":          realSi,
	"ci":          realCi,
	"shi":         realShi,
	"chi":         realChi,
	"gamma":       realGamma,
	"lngamma":     realLogGamma,
	"loggamma":    realLogGamma,
	"digamma":     realDigamma,
	"psi":         realDigamma,
	"factorial":   realFactorial,
	"li2":         realDilog,
	"li_2":        realDilog,
	"dilog":       realDilog,
	"dilogarithm": realDilog,
	"lambertw":    realLambertW,
	"lambert_w":   realLambertW,
	"productlog":  realLambertW,
	"abs":         math.Abs,
	"modulus":     math.Abs,
	// The functions with a step.
	"sign":      sign,
	"sgn":       sign,
	"floor":     math.Floor,
	"ceil":      math.Ceil,
	"ceiling":   math.Ceil,
	"heaviside": heaviside,
	"round":     math.RoundToEven, // a half goes to the even integer
	"trunc":     math.Trunc,
	"frac":      realFrac,
}

func sign(x float64) float64 {
	switch {
	case x > 0:
		return 1
	case x < 0:
		return -1
	}
	return math.Abs(x) // 0, and NaN for NaN
}

func heaviside(x float64) float64 {
	switch {
	case x > 0:
		return 1
	case x < 0:
		return 0
	}
	return math.NaN()
}

// comparisonOps are the opcodes of the comparisons. a > b is b < a, with the operands swapped.
var comparisonOps = map[string]struct {
	op   opcode
	swap bool
}{
	ast.LessHead:         {opLess, false},
	ast.LessEqualHead:    {opLessEqual, false},
	ast.GreaterHead:      {opLess, true},
	ast.GreaterEqualHead: {opLessEqual, true},
	ast.EqualHead:        {opEqual, false},
	ast.NotEqualHead:     {opNotEqual, false},
}

func finite(x float64) bool { return !math.IsNaN(x) && !math.IsInf(x, 0) }

// compareTruth is the truth of a comparison: NaN when a side is not finite, that is, has no value or
// lies beyond the float64 numbers.
func compareTruth(op opcode, a, b float64) float64 {
	if !finite(a) || !finite(b) {
		return math.NaN()
	}
	holds := false
	switch op {
	case opLess:
		holds = a < b
	case opLessEqual:
		holds = a <= b
	case opEqual:
		holds = a == b
	case opNotEqual:
		holds = a != b
	}
	if holds {
		return 1
	}
	return 0
}

// connectiveTruth is a and b, or a or b: decided by one part when that part settles it.
func connectiveTruth(op opcode, a, b float64) float64 {
	settles := 0.0
	if op == opOr {
		settles = 1
	}
	switch {
	case a == settles || b == settles:
		return settles
	case math.IsNaN(a) || math.IsNaN(b):
		return math.NaN()
	}
	return 1 - settles
}

func selectCase(value, condition, rest float64) float64 {
	switch condition {
	case 1:
		return value
	case 0:
		return rest
	}
	return math.NaN()
}

// Go's math package, on amd64 with go1.25, fails on some arguments whose value is representable,
// where C's libm does not:
//   - math.Log of a subnormal x returns about -709.09 whatever x is (math.Log(4.06e-313) =
//     -709.0895 and math.Log(5e-324) = -709.0896, where ln x is -719.3080 and -744.4401).
//     math.Pow inherits it for a subnormal base and a non-integer exponent (math.Pow(1e-310, 0.3)
//     = 4.116e-93, where the value is 1e-93).
//   - math.Exp returns +Inf a few ulps below ln(MaxFloat64) (math.Exp(709.78271289338386)),
//     where e^x is still finite.
//
// Scaling a subnormal by 2^52 is exact and makes it normal, and e^x = (e^(x/2))^2.
func realLog(x float64) float64 {
	if x > 0 && x < 0x1p-1022 {
		return math.Log(x*0x1p52) - 52*math.Ln2
	}
	return math.Log(x)
}

// realPow is a^b. A NaN operand, a value that is not real, gives NaN: math.Pow(NaN, 0) and
// math.Pow(1, NaN) are 1, which would turn sqrt(-1)^0 into a number. For a subnormal base,
// a^b = (a 2^52)^b (2^-52)^b. Where the second factor overflows or underflows (|b| > 19.6), so
// does the true value, whose magnitude is beyond 2^(±1022 |b|).
func realPow(a, b float64) float64 {
	if math.IsNaN(a) || math.IsNaN(b) {
		return math.NaN()
	}
	if a != 0 && math.Abs(a) < 0x1p-1022 {
		return math.Pow(a*0x1p52, b) * math.Pow(0x1p-52, b)
	}
	return math.Pow(a, b)
}

func realExp(x float64) float64 {
	v := math.Exp(x)
	if math.IsInf(v, 1) && !math.IsInf(x, 1) {
		w := math.Exp(0.5 * x)
		return w * w
	}
	return v
}

// Hyperbolic kernels without intermediate overflow. Each value that is representable is
// returned, never an infinity or a zero that only an intermediate result caused:
//   - Go's math.Sinh and math.Cosh compute e^|x|/2, which overflows near |x| = ln(MaxFloat64)
//     (and earlier, with math.Exp, above) although sinh and cosh stay finite up to
//     ln(MaxFloat64) + ln 2. Where they return an infinity for a finite x, the value is
//     (e^(|x|/2)/2)*e^(|x|/2), as fdlibm, and so glibc, computes it.
//   - 1/cosh x and 1/sinh x are 0 once cosh x overflows, yet sech x and csch x stay above the
//     smallest subnormal up to |x| near 745. For |x| > 22, e^(-2|x|) < 2^-63, so sech x =
//     2e^(-|x|)/(1 + e^(-2|x|)) and csch x = sign(x) 2e^(-|x|)/(1 - e^(-2|x|)) are 2e^(-|x|)
//     to within rounding, which is computed with no overflow (reciprocalHyperbolicTail).
//   - asech x = acosh(1/x) and acsch x = asinh(1/x), but 1/x overflows for |x| below
//     1/MaxFloat64. There acosh(y) and asinh(y) equal ln(2y) to within rounding (y > 2^28), so
//     the value is ln 2 - ln|x|, with the sign of x for acsch.
const hyperbolicTail = 22 // e^(-2*22) < 2^-63

func hyperbolicSinh(x float64) float64 {
	v := math.Sinh(x)
	if math.IsInf(v, 0) && !math.IsInf(x, 0) {
		w := math.Exp(0.5 * math.Abs(x))
		return math.Copysign(0.5*w*w, x)
	}
	return v
}

func hyperbolicCosh(x float64) float64 {
	v := math.Cosh(x)
	if math.IsInf(v, 0) && !math.IsInf(x, 0) {
		w := math.Exp(0.5 * math.Abs(x))
		return 0.5 * w * w
	}
	return v
}

func hyperbolicSech(x float64) float64 {
	if a := math.Abs(x); a > hyperbolicTail {
		return reciprocalHyperbolicTail(a)
	}
	return 1 / math.Cosh(x)
}

func hyperbolicCsch(x float64) float64 {
	if a := math.Abs(x); a > hyperbolicTail {
		return math.Copysign(reciprocalHyperbolicTail(a), x)
	}
	return 1 / math.Sinh(x)
}

// reciprocalHyperbolicTail is 2e^(-a) for a > hyperbolicTail. While e^(-a) is normal (a < 708,
// e^(-708) = 3.3e-308) that is 2 times math.Exp(-a), exactly. Beyond, e^(-a) is subnormal, and
// rounding it before doubling loses half the range: e^(-745.5) rounds to 0 although 2e^(-745.5)
// = 3.4e-324 rounds to the smallest subnormal, and e^(-745) rounds up to it, so that doubled it
// is 2 units where 2e^(-745) = 5.7e-324 is 1. There it is (2e^(-a/2)) e^(-a/2): e^(-a/2) is
// normal, and the product is rounded once.
func reciprocalHyperbolicTail(a float64) float64 {
	if a < 708 {
		return 2 * math.Exp(-a)
	}
	w := math.Exp(-0.5 * a)
	return 2 * w * w
}

// hyperbolicAsech is acosh(1/x): NaN for x < 0 or x > 1, where the principal value is not real,
// and +Inf at x = +0.
func hyperbolicAsech(x float64) float64 {
	y := 1 / x
	if math.IsInf(y, 1) && x > 0 {
		return math.Ln2 - realLog(x)
	}
	return math.Acosh(y)
}

func hyperbolicAcsch(x float64) float64 {
	y := 1 / x
	if math.IsInf(y, 0) && x != 0 {
		return math.Copysign(math.Ln2-realLog(math.Abs(x)), x)
	}
	return math.Asinh(y)
}

// CompileString parses expr and compiles it with vars, in that order, as the arguments.
// A function without a kernel for some arguments is NaN there; CompileStringWith has their value too.
func CompileString(expr string, vars []string) (*Program, error) {
	return CompileStringWith(expr, vars, nil)
}

// CompileStringWith is CompileString, with elsewhere for the calls that have no kernel here.
func CompileStringWith(expr string, vars []string, elsewhere Elsewhere) (*Program, error) {
	if strings.TrimSpace(expr) == "" {
		return nil, &SyntaxError{"empty expression"}
	}
	parsed, errs := parser.Parse(expr)
	if len(errs) > 0 || parsed == nil {
		msgs := make([]string, len(errs))
		for i, e := range errs {
			msgs[i] = fmt.Sprintf("%s at %d:%d", e.Message, e.Span.Start.Line, e.Span.Start.Column)
		}
		return nil, &SyntaxError{"parse error: " + strings.Join(msgs, "; ")}
	}
	return CompileWith(parsed, vars, elsewhere)
}

// Compile compiles a parsed expression with vars, in that order, as the arguments.
func Compile(e ast.Expr, vars []string) (*Program, error) { return CompileWith(e, vars, nil) }

// CompileWith is Compile, with elsewhere for the calls that have no kernel here.
func CompileWith(e ast.Expr, vars []string, elsewhere Elsewhere) (*Program, error) {
	c := &compiler{
		elsewhere: elsewhere,
		p:         &Program{nvars: len(vars)},
		vars:      make(map[string]int32, len(vars)),
		funcIdx:   map[string]int32{},
	}
	for i, v := range vars {
		if _, dup := c.vars[v]; dup {
			return nil, fmt.Errorf("the variable %s is listed twice", v)
		}
		c.vars[v] = int32(i)
	}
	if err := c.compile(e); err != nil {
		return nil, err
	}
	c.p.stack = make([]float64, c.maxDepth)
	return c.p, nil
}

type compiler struct {
	p         *Program
	elsewhere Elsewhere
	vars      map[string]int32
	funcIdx   map[string]int32
	depth     int // stack depth after the code emitted so far
	maxDepth  int
}

func (c *compiler) push(in instr) {
	c.p.code = append(c.p.code, in)
	c.depth++
	if c.depth > c.maxDepth {
		c.maxDepth = c.depth
	}
}

// constTail reports whether the last n instructions are all constants. In postfix code, the
// operands of an operator are constants exactly when they compiled to one constant each.
func (c *compiler) constTail(n int) bool {
	code := c.p.code
	if len(code) < n {
		return false
	}
	for _, in := range code[len(code)-n:] {
		if in.op != opConst {
			return false
		}
	}
	return true
}

// binary emits op, or folds it when both operands are constants.
func (c *compiler) binary(op opcode) {
	c.depth--
	if c.constTail(2) {
		n := len(c.p.code)
		v := applyBinary(op, c.p.code[n-2].k, c.p.code[n-1].k)
		c.p.code = c.p.code[:n-1]
		c.p.code[n-2] = instr{op: opConst, k: v}
		return
	}
	c.p.code = append(c.p.code, instr{op: op})
}

// selection emits opSelect, or folds it when its three operands are constants.
func (c *compiler) selection() {
	c.depth -= 2
	if c.constTail(3) {
		n := len(c.p.code)
		v := selectCase(c.p.code[n-3].k, c.p.code[n-2].k, c.p.code[n-1].k)
		c.p.code = c.p.code[:n-2]
		c.p.code[n-3] = instr{op: opConst, k: v}
		return
	}
	c.p.code = append(c.p.code, instr{op: opSelect})
}

// unary emits op (opNeg, or opCall of funcs[arg]), or folds it on a constant operand.
func (c *compiler) unary(op opcode, arg int32) {
	if c.constTail(1) {
		last := &c.p.code[len(c.p.code)-1]
		if op == opNeg {
			last.k = -last.k
		} else {
			last.k = c.p.funcs[arg](last.k)
		}
		return
	}
	c.p.code = append(c.p.code, instr{op: op, arg: arg})
}

func (c *compiler) compile(e ast.Expr) error {
	switch n := e.(type) {
	case *ast.NumberLiteral:
		if n.Value == nil {
			return &SyntaxError{"a number without a value"}
		}
		v, _ := n.Value.Float64()
		c.push(instr{op: opConst, k: v})
	case *ast.ComplexLiteral:
		if n.Imag != nil && n.Imag.Sign() != 0 {
			return &UnsupportedError{"the imaginary unit i has no float64 value"}
		}
		v := 0.0
		if n.Real != nil {
			v, _ = n.Real.Float64()
		}
		c.push(instr{op: opConst, k: v})
	case *ast.Symbol:
		// A variable first, then the constants, as evalf binds them.
		if i, ok := c.vars[n.Name]; ok {
			c.push(instr{op: opVar, arg: i})
			return nil
		}
		switch strings.ToLower(n.Name) {
		case "pi":
			c.push(instr{op: opConst, k: math.Pi})
		case "e":
			c.push(instr{op: opConst, k: math.E})
		case "eulergamma":
			c.push(instr{op: opConst, k: eulerGamma})
		default:
			return &UnboundError{Name: n.Name}
		}
	case *ast.UnaryExpr:
		if err := c.compile(n.Expr); err != nil {
			return err
		}
		switch n.Op {
		case ast.UnaryPlus:
		case ast.UnaryMinus:
			c.unary(opNeg, 0)
		default:
			return &UnsupportedError{fmt.Sprintf("the operator %v has no float64 evaluation", n.Op)}
		}
	case *ast.BinaryExpr:
		var op opcode
		switch n.Op {
		case ast.BinaryAdd:
			op = opAdd
		case ast.BinarySub:
			op = opSub
		case ast.BinaryMul:
			op = opMul
		case ast.BinaryDiv:
			op = opDiv
		case ast.BinaryPow:
			op = opPow
		default:
			return &UnsupportedError{fmt.Sprintf("the operator %v has no float64 evaluation", n.Op)}
		}
		if err := c.compile(n.Left); err != nil {
			return err
		}
		if err := c.compile(n.Right); err != nil {
			return err
		}
		c.binary(op)
	case *ast.CallExpr:
		if n.Callee == nil {
			return &UnsupportedError{"a call without a function name"}
		}
		if ast.IsListCall(n) {
			return &UnsupportedError{"a list has no float64 value"}
		}
		if ast.IsPiecewiseCall(n) {
			return c.cases(ast.PiecewiseCases(n))
		}
		name := strings.ToLower(n.Callee.Name)
		if name == "max" || name == "min" {
			op := opMax
			if name == "min" {
				op = opMin
			}
			return c.chain(op, n.Args)
		}
		fn, ok := realFunctions[name]
		if !ok || len(n.Args) != 1 {
			if known, err := c.multiCall(n); known {
				return err
			}
		}
		if !ok {
			return &UnsupportedError{fmt.Sprintf("the function %s has no float64 evaluation", n.Callee.Name)}
		}
		if len(n.Args) != 1 {
			return &UnsupportedError{fmt.Sprintf("%s takes one argument here, got %d", n.Callee.Name, len(n.Args))}
		}
		if err := c.compile(n.Args[0]); err != nil {
			return err
		}
		idx, seen := c.funcIdx[name]
		if !seen {
			idx = int32(len(c.p.funcs))
			c.p.funcs = append(c.p.funcs, fn)
			kernelError := specialKernelError
			if elementaryKernels[name] {
				kernelError = elementaryKernelError
			}
			c.p.funcErrors = append(c.p.funcErrors, kernelError)
			c.funcIdx[name] = idx
		}
		c.unary(opCall, idx)
	default:
		return &UnsupportedError{fmt.Sprintf("%T has no float64 evaluation", e)}
	}
	return nil
}

// chain emits the operands with op between them, from the left.
func (c *compiler) chain(op opcode, operands []ast.Expr) error {
	if len(operands) == 0 {
		return &UnsupportedError{"max and min need an argument"}
	}
	for i, a := range operands {
		if err := c.operand(a); err != nil {
			return err
		}
		if i > 0 {
			c.binary(op)
		}
	}
	return nil
}

// operand compiles a value or a condition.
func (c *compiler) operand(e ast.Expr) error {
	if sign, left, right, ok := ast.ComparisonParts(e); ok {
		how := comparisonOps[sign]
		if how.swap {
			left, right = right, left
		}
		if err := c.compile(left); err != nil {
			return err
		}
		if err := c.compile(right); err != nil {
			return err
		}
		c.binary(how.op)
		return nil
	}
	if head, parts, ok := ast.ConnectiveParts(e); ok {
		op := opAnd
		if head == ast.OrHead {
			op = opOr
		}
		return c.chain(op, parts)
	}
	return c.compile(e)
}

func (c *compiler) cases(cases []ast.Case) error {
	selections := 0
	for _, one := range cases {
		if err := c.compile(one.Value); err != nil {
			return err
		}
		if one.Condition == nil {
			break
		}
		if err := c.operand(one.Condition); err != nil {
			return err
		}
		selections++
	}
	if selections == len(cases) {
		c.push(instr{op: opConst, k: math.NaN()})
	}
	for range selections {
		c.selection()
	}
	return nil
}

func applyBinary(op opcode, a, b float64) float64 {
	switch op {
	case opMax, opMin:
		if math.IsNaN(a) || math.IsNaN(b) {
			return math.NaN() // math.Max(+Inf, NaN) is +Inf
		}
		if op == opMax {
			return math.Max(a, b)
		}
		return math.Min(a, b)
	case opLess, opLessEqual, opEqual, opNotEqual:
		return compareTruth(op, a, b)
	case opAnd, opOr:
		return connectiveTruth(op, a, b)
	case opAdd:
		return a + b
	case opSub:
		return a - b
	case opMul:
		return a * b
	case opDiv:
		return a / b
	}
	return realPow(a, b)
}

// Len is the number of instructions.
func (p *Program) Len() int { return len(p.code) }

// NumVars is the number of arguments Eval takes.
func (p *Program) NumVars() int { return p.nvars }

// Eval runs the program with args as the values of the variables, in the order given to
// Compile. len(args) must be NumVars().
func (p *Program) Eval(args []float64) float64 {
	if len(args) != p.nvars {
		panic(fmt.Sprintf("f64eval: %d arguments for %d variables", len(args), p.nvars))
	}
	st := p.stack
	sp := 0
	for i := range p.code {
		in := &p.code[i]
		switch in.op {
		case opConst:
			st[sp] = in.k
			sp++
		case opVar:
			st[sp] = args[in.arg]
			sp++
		case opAdd:
			sp--
			st[sp-1] += st[sp]
		case opSub:
			sp--
			st[sp-1] -= st[sp]
		case opMul:
			sp--
			st[sp-1] *= st[sp]
		case opDiv:
			sp--
			st[sp-1] /= st[sp]
		case opPow:
			sp--
			st[sp-1] = realPow(st[sp-1], st[sp])
		case opNeg:
			st[sp-1] = -st[sp-1]
		case opCall:
			st[sp-1] = p.funcs[in.arg](st[sp-1])
		case opCallN:
			call := p.calls[in.arg]
			sp -= call.arity - 1
			st[sp-1] = call.value(st[sp-1 : sp-1+call.arity])
		case opSelect:
			sp -= 2
			st[sp-1] = selectCase(st[sp-1], st[sp], st[sp+1])
		default:
			sp--
			st[sp-1] = applyBinary(in.op, st[sp-1], st[sp])
		}
	}
	return st[0]
}
