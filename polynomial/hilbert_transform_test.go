package polynomial

import (
	"fmt"
	"math"
	"math/big"
	"math/cmplx"
	"math/rand"
	"strings"
	"testing"

	"ferratica/ast"
)

// Tests for the Hilbert transform of rational functions, H f(x) = (1/pi) PV int f(t)/(t - x) dt
// (Debnath-Bhatta (9.2.1), NIST 1.14.41). Every answer is also checked against an independent
// numerical principal value, and the Table B-7 entries against the table's own formula at a
// parameter point that satisfies the table's condition.

// hilbertTestEval evaluates an expression at complex values of its symbols. sqrt is the
// principal branch; sgn takes a real argument.
func hilbertTestEval(e ast.Expr, env map[string]complex128) (complex128, error) {
	switch n := e.(type) {
	case *ast.NumberLiteral:
		f, _ := n.Value.Float64()
		return complex(f, 0), nil
	case *ast.ComplexLiteral:
		re, _ := n.Real.Float64()
		im, _ := n.Imag.Float64()
		return complex(re, im), nil
	case *ast.Symbol:
		if v, ok := env[n.Name]; ok {
			return v, nil
		}
		return 0, fmt.Errorf("unbound symbol %q", n.Name)
	case *ast.UnaryExpr:
		v, err := hilbertTestEval(n.Expr, env)
		if err != nil {
			return 0, err
		}
		if n.Op == ast.UnaryMinus {
			return -v, nil
		}
		return v, nil
	case *ast.BinaryExpr:
		return hilbertTestEvalBinary(n, env)
	case *ast.CallExpr:
		return hilbertTestEvalCall(n, env)
	}
	return 0, fmt.Errorf("cannot evaluate %T", e)
}

func hilbertTestEvalBinary(n *ast.BinaryExpr, env map[string]complex128) (complex128, error) {
	l, err := hilbertTestEval(n.Left, env)
	if err != nil {
		return 0, err
	}
	r, err := hilbertTestEval(n.Right, env)
	if err != nil {
		return 0, err
	}
	switch n.Op {
	case ast.BinaryAdd:
		return l + r, nil
	case ast.BinarySub:
		return l - r, nil
	case ast.BinaryMul:
		return l * r, nil
	case ast.BinaryDiv:
		return l / r, nil
	case ast.BinaryPow:
		if imag(r) == 0 && real(r) == math.Trunc(real(r)) && math.Abs(real(r)) <= 64 {
			k := int(real(r))
			out := complex(1, 0)
			for range max(k, -k) {
				out *= l
			}
			if k < 0 {
				out = 1 / out
			}
			return out, nil
		}
		return cmplx.Pow(l, r), nil
	}
	return 0, fmt.Errorf("unknown operator %v", n.Op)
}

func hilbertTestEvalCall(n *ast.CallExpr, env map[string]complex128) (complex128, error) {
	if len(n.Args) != 1 {
		return 0, fmt.Errorf("%s takes one argument", n.Callee.Name)
	}
	v, err := hilbertTestEval(n.Args[0], env)
	if err != nil {
		return 0, err
	}
	switch n.Callee.Name {
	case "sqrt":
		return cmplx.Sqrt(v), nil
	case "re":
		return complex(real(v), 0), nil
	case "im":
		return complex(imag(v), 0), nil
	case "sgn":
		if math.Abs(imag(v)) > 1e-12 || real(v) == 0 {
			return 0, fmt.Errorf("sgn of %v", v)
		}
		return complex(math.Copysign(1, real(v)), 0), nil
	}
	return 0, fmt.Errorf("unknown function %s", n.Callee.Name)
}

// hilbertTestFunc compiles an expression into a function of the variable v.
func hilbertTestFunc(t *testing.T, text, v string, params map[string]complex128) func(complex128) complex128 {
	t.Helper()
	e, err := parseStandaloneExpr(text)
	if err != nil {
		t.Fatalf("parse %q: %v", text, err)
	}
	env := map[string]complex128{"i": 1i, "I": 1i}
	for k, val := range params {
		env[k] = val
	}
	return func(z complex128) complex128 {
		env[v] = z
		val, err := hilbertTestEval(e, env)
		if err != nil {
			t.Fatalf("evaluate %q at %s = %v: %v", text, v, z, err)
		}
		return val
	}
}

// hilbertTestGaussLegendre returns the n-point Gauss-Legendre nodes and weights on [-1, 1].
func hilbertTestGaussLegendre(n int) ([]float64, []float64) {
	nodes, weights := make([]float64, n), make([]float64, n)
	for k := range n {
		z := math.Cos(math.Pi * (float64(k) + 0.75) / (float64(n) + 0.5))
		var dp float64
		for range 100 {
			p0, p1 := 1.0, z
			for j := 2; j <= n; j++ {
				p0, p1 = p1, ((2*float64(j)-1)*z*p1-(float64(j)-1)*p0)/float64(j)
			}
			dp = float64(n) * (z*p1 - p0) / (z*z - 1)
			dz := p1 / dp
			z -= dz
			if math.Abs(dz) < 1e-16 {
				break
			}
		}
		nodes[k], weights[k] = z, 2/((1-z*z)*dp*dp)
	}
	return nodes, weights
}

// hilbertTestPV is the principal value (1/pi) PV int f(t)/(t - x) dt, folded to
// (1/pi) int_0^inf (f(x + s) - f(x - s))/s ds and mapped to (0, 1) by s = u/(1 - u). The
// integrand is smooth on [0, 1] for a decaying f with no real poles.
func hilbertTestPV(f func(complex128) complex128, x float64) complex128 {
	nodes, weights := hilbertTestGaussLegendre(16)
	const panels = 400
	var sum complex128
	for p := range panels {
		a, b := float64(p)/panels, float64(p+1)/panels
		for k := range nodes {
			u := (a+b)/2 + (b-a)/2*nodes[k]
			s := u / (1 - u)
			g := (f(complex(x+s, 0)) - f(complex(x-s, 0))) / complex(s, 0)
			sum += complex(weights[k]*(b-a)/2/((1-u)*(1-u)), 0) * g
		}
	}
	return sum / math.Pi
}

var hilbertTestPoints = []float64{-2.3, -0.7, 0.4, 1.9}

// hilbertTestTolerance bounds the relative error of the quadrature on these inputs.
const hilbertTestTolerance = 1e-9

// hilbertTestMaxError is the largest relative gap between an answer and the numerical
// principal value over the test points.
func hilbertTestMaxError(t *testing.T, input, output string, params map[string]complex128) float64 {
	t.Helper()
	f := hilbertTestFunc(t, input, "t", params)
	g := hilbertTestFunc(t, output, "x", params)
	worst := 0.0
	for _, x := range hilbertTestPoints {
		want := hilbertTestPV(f, x)
		worst = math.Max(worst, cmplx.Abs(g(complex(x, 0))-want)/(1+cmplx.Abs(want)))
	}
	return worst
}

// checkHilbertNumerically compares the transform with the numerical principal value.
func checkHilbertNumerically(t *testing.T, input, output string, params map[string]complex128) {
	t.Helper()
	if e := hilbertTestMaxError(t, input, output, params); e > hilbertTestTolerance {
		t.Errorf("H[%s] with %v: answer %q is %.3g away from the principal value", input, params, output, e)
	}
}

// The numerical check is a real check: it rejects the answer with the opposite sign
// convention (Poularikas 7.1), a wrong half-plane for one pole, and the wrong sgn condition.
func TestHilbertNumericOracleRejectsWrongAnswers(t *testing.T) {
	cases := []struct {
		input, wrong string
		params       map[string]complex128
	}{
		{"1/(t^2+1)", "x/(x^2 + 1)", nil},
		{"1/(t^2+2*i*t+3)", "(x + i)/(2*(x + 3*i)*(x - i))", nil},
		{"1/(t^2+2*i*t+3)", "-i/(x^2 + 2*i*x + 3)", nil},
		{"1/(t+a)", "i*sgn(re(a))/(x + a)", map[string]complex128{"a": 1.5 - 0.4i}},
		{"1/(1+t^4)", "-sqrt(2)*(x^3 - x)/(2*(x^4 + 1))", nil},
	}
	for _, tc := range cases {
		if e := hilbertTestMaxError(t, tc.input, tc.wrong, tc.params); e < 1e3*hilbertTestTolerance {
			t.Errorf("H[%s]: the wrong answer %q passes the numerical check (gap %.3g)", tc.input, tc.wrong, e)
		}
	}
}

// checkHilbertSame compares two expressions in x numerically.
func checkHilbertSame(t *testing.T, a, b string, params map[string]complex128) {
	t.Helper()
	fa := hilbertTestFunc(t, a, "x", params)
	fb := hilbertTestFunc(t, b, "x", params)
	for _, x := range hilbertTestPoints {
		va, vb := fa(complex(x, 0)), fb(complex(x, 0))
		if cmplx.Abs(va-vb) > 1e-12*(1+cmplx.Abs(vb)) {
			t.Errorf("at x = %v with %v: %q = %v, table formula %q = %v", x, params, a, va, b, vb)
		}
	}
}

// Parameter samples in all four quadrants, off every sign boundary of the test inputs.
var hilbertParamSamples = []map[string]complex128{
	{"a": 1.5 + 0.4i, "b": 0.3 - 0.8i, "alpha": 0.7 + 0.2i, "beta": -1.1 + 0.5i},
	{"a": -0.9 + 1.3i, "b": -0.6 + 0.35i, "alpha": 2, "beta": 0.5i},
	{"a": -1.2 - 0.7i, "b": 1.4 + 0.2i, "alpha": -0.3, "beta": 1.7},
	{"a": 0.8 - 1.6i, "b": -0.2 - 0.45i, "alpha": 1i, "beta": -2},
}

type hilbertCase struct {
	name, input, want string
	// table, when set, is the source's formula, valid at tableParams.
	table       string
	tableParams map[string]complex128
}

// Debnath-Bhatta (9.2.10) and Table B-7 (pp.659-661) entries 3, 4, 6, 7, 8 and 12. The table
// states real or one-sided conditions; the answers here hold for complex parameters, with the
// condition carried by sgn.
var hilbertTableCases = []hilbertCase{
	{name: "(9.2.10) a = 1", input: "t/(t^2+1)", want: "1/(x^2 + 1)"},
	{name: "(9.2.10) and B-7.6", input: "t/(t^2+a^2)", want: "a*sgn(re(a))/(x^2 + a^2)",
		table: "a/(x^2+a^2)", tableParams: map[string]complex128{"a": 1.3 - 0.6i}},
	{name: "B-7.3", input: "1/(t+a)", want: "i*sgn(im(a))/(x + a)",
		table: "i/(x+a)", tableParams: map[string]complex128{"a": -0.4 + 0.9i}},
	{name: "B-7.4", input: "1/(t+a)", want: "i*sgn(im(a))/(x + a)",
		table: "-i/(x+a)", tableParams: map[string]complex128{"a": 0.6 - 1.1i}},
	{name: "B-7.3 a = i", input: "1/(t+i)", want: "i/(x + i)"},
	{name: "B-7.4 a = -i", input: "1/(t-i)", want: "-i/(x - i)"},
	{name: "B-7.7", input: "1/(t^2+a^2)", want: "-x*sgn(re(a))/(a*(x^2 + a^2))",
		table: "-x/(a*(x^2+a^2))", tableParams: map[string]complex128{"a": 0.7 + 1.2i}},
	{name: "B-7.7 a = 1", input: "1/(t^2+1)", want: "-x/(x^2 + 1)"},
	{name: "B-7.8", input: "(alpha*t+beta*a)/(t^2+a^2)", want: "-sgn(re(a))*(beta*x - a*alpha)/(x^2 + a^2)",
		table: "(alpha*a-beta*x)/(x^2+a^2)", tableParams: map[string]complex128{"a": 2.1 - 0.3i, "alpha": 0.4, "beta": -1.3}},
	{name: "B-7.12", input: "a/(a^2+(t+b)^2)",
		want:  "-sgn(re(a) + im(b))/(2*(x + i*a + b)) - sgn(re(a) - im(b))/(2*(x - i*a + b))",
		table: "-(b+x)/(a^2+(b+x)^2)", tableParams: map[string]complex128{"a": 1.5, "b": -0.4}},
}

var hilbertExampleCases = []hilbertCase{
	{name: "repeated pole", input: "1/(t^2+1)^2", want: "-(x^3 + 3*x)/(2*(x^2 + 1)^2)"},
	{name: "repeated pole, numerator", input: "t^3/(t^2+1)^2", want: "(3*x^2 + 1)/(2*(x^2 + 1)^2)"},
	{name: "triple pole", input: "t/(t^2+1)^3", want: "-(x^4 + 6*x^2 - 3)/(8*(x^2 + 1)^3)"},
	{name: "one-sided Gaussian cube", input: "1/(t-i)^3", want: "-i/(x - i)^3"},
	{name: "two factors", input: "1/((t^2+1)*(t^2+4))", want: "-(x^3 + 7*x)/(6*(x^2 + 1)*(x^2 + 4))"},
	{name: "shifted quadratic", input: "1/(t^2+2*t+5)", want: "-(x + 1)/(2*(x^2 + 2*x + 5))"},
	{name: "cancelling factor", input: "(t^2+1)/(t^4+5*t^2+4)", want: "-x/(2*(x^2 + 4))"},
	{name: "rational scale", input: "1/(t^2/4+1)", want: "-2*x/(x^2 + 4)"},
	{name: "rational radical scale", input: "1/(t^2+1/4)", want: "-8*x/(4*x^2 + 1)"},
	{name: "sqrt(2) quadratic", input: "1/(t^2+2)", want: "-sqrt(2)*x/(2*(x^2 + 2))"},
	{name: "sqrt(6) quadratic", input: "1/(2*t^2+3)", want: "-sqrt(6)*x/(3*(2*x^2 + 3))"},
	{name: "sqrt(3) quadratic", input: "1/(t^2+t+1)", want: "-sqrt(3)*(2*x + 1)/(3*(x^2 + x + 1))"},
	{name: "irreducible quartic", input: "1/(1+t^4)", want: "-sqrt(2)*(x^3 + x)/(2*(x^4 + 1))"},
	{name: "sextic", input: "1/(t^6+1)", want: "-(2*x^5 + x^3 + 2*x)/(3*(x^2 + 1)*(x^4 - x^2 + 1))"},
	// A Gaussian constant numerator prints as a sum and must be bracketed (review of rr8za).
	{name: "Gaussian constant numerator", input: "(1+i)/(t-i)", want: "(1 - i)/(x - i)"},
	{name: "Gaussian constant numerator with content", input: "(2+2*i)/(t-i)", want: "2*(1 - i)/(x - i)"},
	{name: "Gaussian constant numerator, lower pole", input: "(3-i)/(t+2*i)", want: "(1 + 3*i)/(x + 2*i)"},
	{name: "Gaussian constant numerator after a radical", input: "t/(t^2+i)", want: "sqrt(2)*(1 + i)/(2*(x^2 + i))"},
	{name: "Gaussian quadratic, rational modulus", input: "1/(t^2+3/2+2*i)", want: "-2*sqrt(2)*(2 - i)*x/(5*(2*x^2 + 3 + 4*i))"},
	{name: "Gaussian quadratic, Gaussian radical", input: "1/(t^2+1+2*i)", want: "-sqrt(1 + 2*i)*(1 - 2*i)*x/(5*(x^2 + 1 + 2*i))"},
	{name: "Gaussian quadratic, i", input: "1/(t^2+i)", want: "-sqrt(2)*(1 - i)*x/(2*(x^2 + i))"},
	{name: "Gaussian, both roots above", input: "1/(t^2-2*i*t-2)", want: "-i/((x + 1 - i)*(x - 1 - i))"},
	{name: "Gaussian, split", input: "1/(t^2+3+4*i)", want: "-(2 - i)*x/(5*(x - 1 + 2*i)*(x + 1 - 2*i))"},
	{name: "Gaussian, mixed", input: "(t+3)/((t-2*i)*(t+i))", want: "-((6 + i)*x - 4 - 3*i)/(3*(x + i)*(x - 2*i))"},
	{name: "Gaussian, one above one below", input: "1/(t^2 + 2*i*t + 3)", want: "-(x + i)/(2*(x + 3*i)*(x - i))"},
	{name: "repeated two-sided quadratic", input: "1/(t^2+2)^2", want: "-sqrt(2)*(x^3 + 6*x)/(8*(x^2 + 2)^2)"},
	{name: "repeated quartic", input: "1/(t^4+1)^2", want: "-sqrt(2)*(3*x^7 + x^5 + 7*x^3 + 5*x)/(8*(x^4 + 1)^2)"},
	{name: "repeated sqrt(3) block", input: "(t^3+2*t)/(t^2+t+1)^3", want: "sqrt(3)*(6*x^5 + 10*x^4 + 23*x^3 + 18*x^2 + 14*x + 10)/(9*(x^2 + x + 1)^3)"},
	{name: "parametric, lower or upper", input: "1/(t-a)", want: "-i*sgn(im(a))/(x - a)"},
	{name: "parametric, repeated", input: "1/(t+a)^2", want: "i*sgn(im(a))/(x + a)^2"},
	{name: "parametric, two roots", input: "1/((t+a)*(t+b))", want: "-i*sgn(im(a))/((a - b)*(x + a)) + i*sgn(im(b))/((a - b)*(x + b))"},
	{name: "parametric, shifted", input: "1/(t^2-2*a*t+a^2+1)", want: "-sgn(im(a) + 1)/(2*(x - a - i)) + sgn(im(a) - 1)/(2*(x - a + i))"},
	{name: "parametric, repeated quadratic", input: "1/(t^2+a^2)^2", want: "-sgn(re(a))*(x^3 + 3*a^2*x)/(2*a^3*(x^2 + a^2)^2)"},
	{name: "parametric plus constant", input: "1/(t^2+1) + 1/(t+a)", want: "-x/(x^2 + 1) + i*sgn(im(a))/(x + a)"},
	{name: "parametric, non-affine root", input: "1/(t+a^2)", want: "i*sgn(im(a^2))/(x + a^2)"},
	{name: "parametric, product root", input: "1/(t-a*b)", want: "-i*sgn(im(a*b))/(x - a*b)"},
	{name: "parametric, Gaussian constant numerator", input: "(1+i)/(t-a)", want: "sgn(im(a))*(1 - i)/(x - a)"},
	// A fractional square content, a^2/9, gives a factorization unit 4/9 (Codex review of PR 484).
	{name: "parametric, fractional scale", input: "1/(t^2+a^2/9)", want: "-27*x*sgn(re(a))/(a*(9*x^2 + a^2))"},
	{name: "parametric, fractional scale, leading coefficient", input: "1/(9*t^2+a^2)", want: "-3*x*sgn(re(a))/(a*(9*x^2 + a^2))"},
	{name: "parametric, fractional scale, odd", input: "t/(t^2+a^2/9)", want: "3*a*sgn(re(a))/(9*x^2 + a^2)"},
	{name: "parametric, fractional square scale", input: "1/(t^2+4*a^2/9)", want: "-27*x*sgn(re(a))/(2*a*(9*x^2 + 4*a^2))"},
	{name: "parametric, both scales", input: "1/(25*t^2+9*a^2)", want: "-5*x*sgn(re(a))/(3*a*(25*x^2 + 9*a^2))"},
	{name: "parametric, two parameters", input: "1/((t+a)^2+b^2)", want: "-sgn(im(a) + re(b))/(2*b*(x + a + i*b)) + sgn(im(a) - re(b))/(2*b*(x + a - i*b))"},
	{name: "parametric, scaled form", input: "1/(t+a/2+3*b)", want: "2*i*sgn(im(a) + 6*im(b))/(2*x + a + 6*b)"},
	{name: "parametric and constant poles", input: "(t+b)/((t-a)*(t^2+1))", want: "(a*b*x - x - a - b)/((a^2 + 1)*(x^2 + 1)) - i*sgn(im(a))*(a + b)/((a^2 + 1)*(x - a))"},
	{name: "parametric, sum squared", input: "1/(t^2+(a+b)^2)", want: "-x*sgn(re(a) + re(b))/((a + b)*(x^2 + 2*a*b + a^2 + b^2))"},
	{name: "parametric, opposite roots", input: "1/((t+a)*(t-a))", want: "-i*x*sgn(im(a))/(a*(x + a)*(x - a))"},
}

func TestHilbertTransformTableAndExamples(t *testing.T) {
	for _, tc := range append(append([]hilbertCase{}, hilbertTableCases...), hilbertExampleCases...) {
		t.Run(tc.name, func(t *testing.T) {
			got, err := HilbertTransformString(tc.input, "t", "x")
			if err != nil {
				t.Fatalf("H[%s]: %v", tc.input, err)
			}
			if tc.want != "" && got != tc.want {
				t.Errorf("H[%s] = %q, want %q", tc.input, got, tc.want)
			}
			if !strings.ContainsAny(tc.input, "ab") {
				checkHilbertNumerically(t, tc.input, got, nil)
			} else {
				for _, p := range hilbertParamSamples {
					checkHilbertNumerically(t, tc.input, got, p)
				}
			}
			if tc.table != "" {
				checkHilbertNumerically(t, tc.input, got, tc.tableParams)
				checkHilbertSame(t, got, tc.table, tc.tableParams)
			}
		})
	}
	if got, err := HilbertTransformString("0", "t", "x"); err != nil || got != "0" {
		t.Errorf("H[0] = %q, %v; want 0", got, err)
	}
}

// H is anti-involutive on these functions, H(H f) = -f (Debnath-Bhatta (9.2.5)-(9.2.6)).
// Checked exactly for answers that are rational over Q(i).
func TestHilbertTransformTwiceIsMinusIdentity(t *testing.T) {
	inputs := []string{
		"1/(t^2+1)", "t/(t^2+1)", "1/(t+i)", "1/(t-i)^3", "1/(t^2+1)^2", "t/(t^2+1)^3",
		"(t+3)/((t-2*i)*(t+i))", "1/(t^2+3+4*i)", "1/(t^6+1)", "1/((t^2+1)*(t^2+4))",
		"(t^5 - 2*t + 7)/((t^2+2*t+5)^2*(t^2+9))",
	}
	for _, in := range inputs {
		once, err := HilbertTransformString(in, "t", "x")
		if err != nil {
			t.Fatalf("H[%s]: %v", in, err)
		}
		twice, err := HilbertTransformString(once, "x", "y")
		if err != nil {
			t.Fatalf("H[%s] = %s, then H again: %v", in, once, err)
		}
		sum, err := hfReduce(hfAdd(hilbertTestRead(t, in, "t"), hilbertTestRead(t, twice, "y")))
		if err != nil {
			t.Fatal(err)
		}
		if len(sum.num) != 0 {
			t.Errorf("H(H[%s]) = %s, not the negative of the input", in, twice)
		}
	}
}

func hilbertTestRead(t *testing.T, text, v string) hfrac {
	t.Helper()
	e, err := parseStandaloneExpr(text)
	if err != nil {
		t.Fatalf("parse %q: %v", text, err)
	}
	f, err := (&hilbertReader{t: v, params: map[string]bool{}}).read(e)
	if err != nil {
		t.Fatalf("read %q: %v", text, err)
	}
	return f
}

func TestHilbertTransformDeclines(t *testing.T) {
	cases := []struct{ input, want string }{
		{"1/(t-1)", "pole on the real line"},
		{"1/(t^2-1)", "pole on the real line"},
		{"1/(t^3+1)", "pole on the real line"},
		{"1/((t^2+1)*(t-1/3))", "pole on the real line"},
		{"t", "does not decay"},
		{"1", "does not decay"},
		{"t^2/(t^2+1)", "does not decay"},
		{"(t^3+1)/(t^2+1)", "does not decay"},
		{"1/(t^4+2)", "extension of degree above 2"},
		{"1/(t^4+4*t^2+1)", "extension of degree above 2"},
		{"1/(t^4+t+1)", "extension of degree above 2"},
		{"exp(t)/(t^2+1)", "not a rational function"},
		{"sqrt(2)/(t^2+1)", "not a rational function"},
		{"1/(t^2+pi)", "constant pi"},
		{"1/(t^2+a)", "cannot be stated exactly"},
		{"1/(t^2+a^2+1)", "cannot be stated exactly"},
		{"1/(t^2+2*a^2)", "cannot be stated exactly"},
		{"1/(t^2+a^2/2)", "cannot be stated exactly"},
		{"x/(t^2+1)", "already contains the transform variable"},
		{"((t^2+1)^256)^256", "has degree above"},
		{"1/(t^2+1)^300", "not an integer of size at most"},
	}
	for _, tc := range cases {
		got, err := HilbertTransformString(tc.input, "t", "x")
		if err == nil {
			t.Errorf("H[%s] = %q, want a decline mentioning %q", tc.input, got, tc.want)
			continue
		}
		if !strings.Contains(err.Error(), tc.want) {
			t.Errorf("H[%s]: error %q does not mention %q", tc.input, err, tc.want)
		}
	}
	if _, err := HilbertTransformString("1/(t^2+1)", "t", "t"); err == nil {
		t.Error("the same name for t and x was accepted")
	}
	// I is the imaginary unit to the parser, and pi and e are constants: none is a variable.
	for _, v := range []string{"I", "i", "pi", "e", "2x"} {
		if got, err := HilbertTransformString("1/(t^2+1)", "t", v); err == nil {
			t.Errorf("output variable %q accepted: %q", v, got)
		}
		if got, err := HilbertTransformString("1/(t^2+1)", v, "x"); err == nil {
			t.Errorf("integration variable %q accepted: %q", v, got)
		}
	}
}

// The exact half-plane count agrees with the signs of the imaginary parts of known roots.
func TestHilbertHalfPlaneCountsMatchRootSigns(t *testing.T) {
	rng := rand.New(rand.NewSource(20261218))
	for trial := range 300 {
		h := hpOne()
		realRoots := map[string]bool{}
		upper := 0
		var roots []string
		for range 1 + rng.Intn(6) {
			re := big.NewRat(int64(rng.Intn(11)-5), int64(1+rng.Intn(3)))
			im := big.NewRat(int64(rng.Intn(7)-3), int64(1+rng.Intn(3)))
			switch im.Sign() {
			case 0:
				realRoots[re.RatString()] = true
			case 1:
				upper++
			}
			roots = append(roots, re.RatString()+"+"+im.RatString()+"i")
			h = hpMul(h, hpLinear(hqGauss(re, im)))
		}
		gotReal, gotUpper, err := hilbertHalfPlaneCounts(h)
		if err != nil {
			t.Fatalf("trial %d, roots %v: %v", trial, roots, err)
		}
		if gotReal != len(realRoots) {
			t.Errorf("trial %d, roots %v: %d distinct real roots, want %d", trial, roots, gotReal, len(realRoots))
			continue
		}
		if len(realRoots) == 0 && gotUpper != upper {
			t.Errorf("trial %d, roots %v: %d roots above, want %d", trial, roots, gotUpper, upper)
		}
	}
}

// A second table: Erdélyi, Tables of Integral Transforms Vol. II (1954), Ch. XV, with the same
// convention g(y) = pi^-1 PV int f(x) (x - y)^-1 dx (p.239). Entries 15.2 (6), (7), (10), (11)
// and (12) (pp.244-245), in Erdélyi's own variables x -> y, checked against the printed formula
// at points where its condition holds.
func TestHilbertTransformErdelyiTable(t *testing.T) {
	cases := []struct {
		entry, input, table string
		params              []map[string]complex128
	}{
		{"15.2 (6), Im a > 0", "1/(x+a)", "i/(y+a)",
			[]map[string]complex128{{"a": 0.3 + 0.8i}, {"a": -2.4 + 0.05i}}},
		{"15.2 (7), Im a < 0", "1/(x+a)", "-i/(y+a)",
			[]map[string]complex128{{"a": 1.1 - 0.6i}, {"a": -0.2 - 1.9i}}},
		{"15.2 (10), Re a > 0", "1/(x^2+a^2)", "-y/(a*(y^2+a^2))",
			[]map[string]complex128{{"a": 0.9}, {"a": 0.4 - 1.7i}}},
		{"15.2 (11), Re a > 0", "x/(x^2+a^2)", "a/(y^2+a^2)",
			[]map[string]complex128{{"a": 2.5}, {"a": 1.2 + 0.9i}}},
		{"15.2 (12), Re a > 0", "(lambda*x+mu*a)/(x^2+a^2)", "(lambda*a-mu*y)/(y^2+a^2)",
			[]map[string]complex128{{"a": 0.7, "lambda": 1.5, "mu": -0.4}, {"a": 1.3 - 0.2i, "lambda": 0.2i, "mu": 2 - 1i}}},
	}
	for _, tc := range cases {
		got, err := HilbertTransformString(tc.input, "x", "y")
		if err != nil {
			t.Fatalf("%s: H[%s]: %v", tc.entry, tc.input, err)
		}
		for _, p := range tc.params {
			fGot := hilbertTestFunc(t, got, "y", p)
			fTable := hilbertTestFunc(t, tc.table, "y", p)
			for _, y := range hilbertTestPoints {
				g, w := fGot(complex(y, 0)), fTable(complex(y, 0))
				if cmplx.Abs(g-w) > 1e-12*(1+cmplx.Abs(w)) {
					t.Errorf("%s at y = %v with %v: %q = %v, Erdélyi %q = %v", tc.entry, y, p, got, g, tc.table, w)
				}
			}
		}
	}
}

// hilbert(x/(t^2+1)) with no transform variable was declined, because the default x is a
// parameter of the function. The answer is now in the first numbered name that is unused.
func TestHilbertTransformString_DefaultVariableAvoidsTheFunction(t *testing.T) {
	for _, form := range []string{"P/(t^2+1)", "P*t/(t^2+4)", "1/(t^2+1) + P^2/(t^2+9)", "(P*t+1)/(t^2+2*t+5)"} {
		control, err := HilbertTransformString(strings.ReplaceAll(form, "P", "a"), "t", "")
		if err != nil {
			t.Errorf("H[%s] with the parameter a: %v", form, err)
			continue
		}
		clash, err := HilbertTransformString(strings.ReplaceAll(form, "P", "x"), "t", "")
		if err != nil {
			t.Errorf("H[%s] with the parameter x: %v", form, err)
			continue
		}
		if names := identifiersIn(clash); !names["x1"] {
			t.Errorf("H[%s] with the parameter x is %q: no variable x1", form, clash)
			continue
		}
		sameValueUnderRenaming(t, form, control, [2]string{"a", "x"}, clash, [2]string{"x", "x1"})
		if got, err := HilbertTransformString(strings.ReplaceAll(form, "P", "x"), "t", "x"); err == nil {
			t.Errorf("H[%s] with the parameter x and the variable x: got %q, want an error", form, got)
		}
		named, err := HilbertTransformString(strings.ReplaceAll(form, "P", "a"), "t", "x")
		if err != nil || named != control {
			t.Errorf("H[%s]: %q (%v) with x given, %q without", form, named, err, control)
		}
	}
	// A function of x is answered in x1, as when it is written in t.
	inX, err1 := HilbertTransformString("1/(x^2+1)", "x", "")
	inT, err2 := HilbertTransformString("1/(t^2+1)", "t", "x1")
	if err1 != nil || err2 != nil || inX != inT {
		t.Errorf("H[1/(x^2+1)] in x: %q (%v); H[1/(t^2+1)] with the variable x1: %q (%v)", inX, err1, inT, err2)
	}
	if got, err := HilbertTransformString("x1/(t^2+x^2)", "t", ""); err != nil || !identifiersIn(got)["x2"] {
		t.Errorf("H[x1/(t^2+x^2)]: got %q, %v; want an answer in x2", got, err)
	}
}
