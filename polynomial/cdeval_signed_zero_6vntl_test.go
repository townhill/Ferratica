package polynomial

// Ferratica-6vntl: cdEval read the SIGN of a zero imaginary part.
//
// math/cmplx honours that sign (Sqrt(-1-0i) = -i, Log(-1-0i) = -i*pi), and float64 negation of the real
// constant 1 is (-1, -0). So in the default (off-axis) mode a constant on the negative real axis was
// evaluated on the CONJUGATE branch whenever it had been produced by a negation or by a product/quotient
// of opposite signs: sqrt(-1) = -i but sqrt(0-1) = +i. The principal branch is closed on the top of its
// cut (Corless-Jeffrey 1996, p.28: -pi < arg z <= pi), so the principal values are sqrt(-1) = +i and
// log(-1) = +i*pi. The real-axis mode (cdRealAxisKey) already snapped every node; cdEval now reads an
// exactly-zero imaginary part as +0 in every mode.
//
// The expected values below are built from the negative real N with the math package, not from cdEval, so
// the test does not restate the evaluator.

import (
	"fmt"
	"math"
	"math/cmplx"
	"testing"

	"ferratica/parser"
)

// cdSignedZero6vntlPoint is an off-axis sample of the differentiation variable.
var cdSignedZero6vntlPoint = complex(0.3, 0.7)

// cdSignedZero6vntlForms are expressions whose EXACT value is the negative real number n. They differ in
// how the number is produced, because the sign of the zero imaginary part depends on it: a negated
// literal, a difference, a product or quotient of opposite signs, a double negation.
var cdSignedZero6vntlForms = []struct {
	src string
	n   float64
}{
	{"-1", -1}, {"0-1", -1}, {"-(1)", -1}, {"-(-(-1))", -1}, {"(-1)*1", -1}, {"1*(-1)", -1},
	{"(-1)*(-1)*(-1)", -1}, {"1/(-1)", -1}, {"(-1)/1", -1},
	{"-2", -2}, {"(-1)*2", -2}, {"2*(-1)", -2}, {"(1-3)", -2},
	{"-4", -4}, {"(-2)*2", -4}, {"2*(-2)", -4}, {"(-8)/2", -4}, {"8/(-2)", -4}, {"(-1)+(-3)", -4},
	{"1-5", -4}, {"-(2*2)", -4}, {"-(1+3)", -4},
	{"-9/4", -2.25}, {"(1-10)/4", -2.25}, {"1/(-2)", -0.5}, {"(-1)/2", -0.5}, {"2/(-4)", -0.5},
	{"(-2)*(-3)*(-1)", -6}, {"-6", -6},
}

func cdSignedZero6vntlParse(t *testing.T, src string) cdual {
	t.Helper()
	e, errs := parser.Parse(src)
	if len(errs) > 0 || e == nil {
		t.Fatalf("%s did not parse: %v", src, errs)
	}
	got, err := cdEval(e, "x", map[string]complex128{"x": cdSignedZero6vntlPoint})
	if err != nil {
		t.Fatalf("cdEval(%s): %v", src, err)
	}
	return got
}

func cdSignedZero6vntlClose(a, b complex128) bool {
	return cmplx.Abs(a-b) <= 1e-12*(1+cmplx.Abs(b))
}

// cdSignedZero6vntlNoNegativeZero asserts the invariant of the fix: an imaginary part that is exactly
// zero is +0 in both the value and the derivative.
func cdSignedZero6vntlNoNegativeZero(t *testing.T, src string, got cdual) {
	t.Helper()
	if imag(got.v) == 0 && math.Signbit(imag(got.v)) {
		t.Errorf("%s: value %v carries a negative-zero imaginary part", src, got.v)
	}
	if imag(got.d) == 0 && math.Signbit(imag(got.d)) {
		t.Errorf("%s: derivative %v carries a negative-zero imaginary part", src, got.d)
	}
}

// TestCdEvalSignedZeroPrincipalValues6vntl: sqrt, log and fractional powers of a negative real take the
// principal value (from above) however the negative real was produced, and the derivative part follows.
func TestCdEvalSignedZeroPrincipalValues6vntl(t *testing.T) {
	x0 := cdSignedZero6vntlPoint
	for _, f := range cdSignedZero6vntlForms {
		mag := -f.n
		root := complex(0, math.Sqrt(mag))                // sqrt(n) = i*sqrt|n|
		logv := complex(math.Log(mag), math.Pi)           // log(n) = ln|n| + i*pi
		cubeRoot := cmplx.Rect(math.Cbrt(mag), math.Pi/3) // n^(1/3), principal
		invRoot := complex(0, -1/math.Sqrt(mag))          // n^(-1/2) = 1/(i*sqrt|n|)
		rows := []struct {
			name      string
			src       string
			wantValue complex128
			wantDeriv complex128
		}{
			{"sqrt", "sqrt(" + f.src + ")", root, 0},
			{"log", "log(" + f.src + ")", logv, 0},
			{"ln", "ln(" + f.src + ")", logv, 0},
			{"pow 1/2", "(" + f.src + ")^(1/2)", root, 0},
			{"pow 1/3", "(" + f.src + ")^(1/3)", cubeRoot, 0},
			{"cbrt", "cbrt(" + f.src + ")", cubeRoot, 0},
			{"pow -1/2", "(" + f.src + ")^(-1/2)", invRoot, 0},
			{"negated sqrt", "-sqrt(" + f.src + ")", -root, 0},
			// A constant factor times the variable: the derivative part is the constant itself, so a
			// conjugated constant shows up in the derivative as well as in the value.
			{"sqrt*x", "sqrt(" + f.src + ")*x", root * x0, root},
			{"log*x^2", "log(" + f.src + ")*x^2", logv * x0 * x0, logv * 2 * x0},
			{"exp(sqrt*x)", "exp(sqrt(" + f.src + ")*x)", cmplx.Exp(root * x0), root * cmplx.Exp(root*x0)},
			{"x*cbrt", "x^3*cbrt(" + f.src + ")", x0 * x0 * x0 * cubeRoot, 3 * x0 * x0 * cubeRoot},
		}
		for _, row := range rows {
			t.Run(f.src+"/"+row.name, func(t *testing.T) {
				got := cdSignedZero6vntlParse(t, row.src)
				if !cdSignedZero6vntlClose(got.v, row.wantValue) {
					t.Errorf("%s: value %v, want %v", row.src, got.v, row.wantValue)
				}
				if !cdSignedZero6vntlClose(got.d, row.wantDeriv) {
					t.Errorf("%s: derivative %v, want %v", row.src, got.d, row.wantDeriv)
				}
				cdSignedZero6vntlNoNegativeZero(t, row.src, got)
			})
		}
	}
}

// TestCdEvalSignedZeroNamedRows6vntl pins the rows reported in the bead, by name.
func TestCdEvalSignedZeroNamedRows6vntl(t *testing.T) {
	x0 := cdSignedZero6vntlPoint
	rows := []struct {
		src       string
		wantValue complex128
		wantDeriv complex128
	}{
		{"sqrt(-1)", 1i, 0},
		{"log(-1)", complex(0, math.Pi), 0},
		{"(-1)^(1/2)", 1i, 0},
		{"(-1)^(1/3)", cmplx.Rect(1, math.Pi/3), 0},
		{"sqrt((-1)*1)", 1i, 0},
		{"sqrt(0-1)", 1i, 0},
		{"sqrt(-4)", 2i, 0},
		{"sqrt((-1)*2)", complex(0, math.Sqrt2), 0},
		{"-sqrt(-1)", -1i, 0},
		{"log(-2)*x", complex(math.Log(2), math.Pi) * x0, complex(math.Log(2), math.Pi)},
		// (-8)^(1/3) = 1 + i*sqrt(3), not its conjugate.
		{"(-8)^(1/3)", complex(1, math.Sqrt(3)), 0},
		{"cbrt(-8)", complex(1, math.Sqrt(3)), 0},
	}
	for _, row := range rows {
		t.Run(row.src, func(t *testing.T) {
			got := cdSignedZero6vntlParse(t, row.src)
			if !cdSignedZero6vntlClose(got.v, row.wantValue) {
				t.Errorf("value %v, want %v", got.v, row.wantValue)
			}
			if !cdSignedZero6vntlClose(got.d, row.wantDeriv) {
				t.Errorf("derivative %v, want %v", got.d, row.wantDeriv)
			}
			cdSignedZero6vntlNoNegativeZero(t, row.src, got)
		})
	}
}

// TestCdEvalSignedZeroModesAgree6vntl: for an expression with no genuine imaginary noise, the default
// (off-axis) mode and the real-axis mode (cdRealAxisKey) must give the same value and derivative. The
// real-axis mode already read an exact zero imaginary part as +0; the default mode did not.
//
// The inverse trigonometric and hyperbolic rows evaluate on a branch cut, where NIST Handbook 4.23(ii)
// and 4.37(ii) say only that the function is two-valued. They assert NO particular on-cut value: only
// that the two modes agree, which is the consistency the fix establishes.
func TestCdEvalSignedZeroModesAgree6vntl(t *testing.T) {
	var constants []string
	for _, f := range cdSignedZero6vntlForms {
		constants = append(constants, "sqrt("+f.src+")", "log("+f.src+")", "("+f.src+")^(1/3)")
	}
	for _, f := range []string{"arcsin", "arccos", "arctanh", "arccoth", "arccosh", "arcsinh", "arctan",
		"arcsec", "arccsc", "arccot"} {
		for _, arg := range []string{"2", "-2", "0-2", "(-1)*2", "(-1)*(1/2)", "2*i", "-2*i", "0-2*i", "(-1)*(2*i)"} {
			constants = append(constants, f+"("+arg+")")
		}
	}
	realPoint := complex(0.3, 0)
	for _, src := range constants {
		for _, shape := range []string{"%s", "(%s)*x"} {
			expr := fmt.Sprintf(shape, src)
			t.Run(expr, func(t *testing.T) {
				e, errs := parser.Parse(expr)
				if len(errs) > 0 || e == nil {
					t.Fatalf("did not parse: %v", errs)
				}
				off, errOff := cdEval(e, "x", map[string]complex128{"x": complex(0.3, 0.7)})
				onAxis, errReal := cdEval(e, "x", map[string]complex128{"x": realPoint, cdRealAxisKey: 0})
				if (errOff == nil) != (errReal == nil) {
					t.Fatalf("one mode failed: off %v, real-axis %v", errOff, errReal)
				}
				if errOff != nil {
					return
				}
				// The (..)*x shape multiplies by x, which differs between the modes (0.3+0.7i against 0.3),
				// so compare the value only for the bare constant and the derivative for both.
				if shape == "%s" && !cdSignedZero6vntlClose(off.v, onAxis.v) {
					t.Errorf("value differs: default mode %v, real-axis mode %v", off.v, onAxis.v)
				}
				if !cdSignedZero6vntlClose(off.d, onAxis.d) {
					t.Errorf("derivative differs: default mode %v, real-axis mode %v", off.d, onAxis.d)
				}
			})
		}
	}
}

// TestComplexADSignedZeroAnswerVerdicts6vntl: through the answer-level verifier that samples off the
// real axis (verifyHypergeometricAnswerByComplexAD, the default mode of cdEval). A correct answer written
// with sqrt(-1) or log(-1) must be certified against an integrand written with i or i*pi, and the
// answer with the conjugate constant must be REFUTED. Before the fix the verdicts were the other way
// round for every row whose constant was produced by a negation.
func TestComplexADSignedZeroAnswerVerdicts6vntl(t *testing.T) {
	rows := []struct {
		name      string
		integrand string
		good      string // d/dx good = integrand
		conjugate string // d/dx conjugate = conj(constant)*..., NOT the integrand
	}{
		{"sqrt(-1) times x", "i*x", "sqrt(-1)*x^2/2", "-sqrt(-1)*x^2/2"},
		{"sqrt(-1) via 0-1", "i*x", "sqrt(0-1)*x^2/2", "-sqrt(0-1)*x^2/2"},
		{"sqrt(-1) via product", "i*x", "sqrt((-1)*1)*x^2/2", "-sqrt((-1)*1)*x^2/2"},
		{"sqrt(-4)", "2*i", "sqrt(-4)*x", "-sqrt(-4)*x"},
		{"sqrt(-9/4)", "3*i/2", "sqrt(-9/4)*x", "-sqrt(-9/4)*x"},
		{"(-1)^(1/2)", "i*x^2", "(-1)^(1/2)*x^3/3", "-(-1)^(1/2)*x^3/3"},
		{"cube root of -8", "1+i*sqrt(3)", "(-8)^(1/3)*x", "-(-8)^(1/3)*x"},
		{"log(-1)", "i*pi", "log(-1)*x", "-log(-1)*x"},
		{"log(-2)", "log(2)+i*pi", "log(-2)*x", "(log(2)-i*pi)*x"},
		{"log(-1) times x", "i*pi*x", "log(-1)*x^2/2", "-log(-1)*x^2/2"},
		{"exp(sqrt(-1)*x)", "i*exp(i*x)", "exp(sqrt(-1)*x)", "exp(-sqrt(-1)*x)"},
		{"exp(log(-1)*x)", "i*pi*exp(i*pi*x)", "exp(log(-1)*x)", "exp(-log(-1)*x)"},
	}
	for _, row := range rows {
		t.Run(row.name, func(t *testing.T) {
			if v := verifyHypergeometricAnswerByComplexAD(row.integrand, row.good, "x"); !v.Certifies() {
				t.Errorf("correct answer %q for %q was not certified: %+v", row.good, row.integrand, v)
			}
			if v := verifyHypergeometricAnswerByComplexAD(row.integrand, row.conjugate, "x"); !v.Refuted() {
				t.Errorf("conjugate answer %q for %q was not refuted: %+v", row.conjugate, row.integrand, v)
			}
		})
	}
}

// TestComplexADSignedZeroSamplePoints6vntl: the lower-level entry point at explicit complex samples.
func TestComplexADSignedZeroSamplePoints6vntl(t *testing.T) {
	points := []complex128{complex(0.3, 0.7), complex(-0.4, 0.1), complex(0.5, -0.2), complex(1.7, 0.6)}
	good, err := verifyByComplexADAt("sqrt(-1)*x^2/2", "i*x", "x", nil, points)
	if err != nil {
		t.Fatal(err)
	}
	if good.checked != len(points) || good.worst > 1e-12 {
		t.Errorf("correct answer: checked %d of %d, worst %.3g", good.checked, len(points), good.worst)
	}
	bad, err := verifyByComplexADAt("-sqrt(-1)*x^2/2", "i*x", "x", nil, points)
	if err != nil {
		t.Fatal(err)
	}
	if bad.checked != len(points) || bad.worst < 1 {
		t.Errorf("conjugate answer: checked %d of %d, worst %.3g (want a refutation, worst >= 1)", bad.checked, len(points), bad.worst)
	}
}

// TestComplexADSignedZeroRealAxisUnchanged6vntl: the real-axis entry point was already right and must stay
// so: the verdicts there agree with the default mode's.
func TestComplexADSignedZeroRealAxisUnchanged6vntl(t *testing.T) {
	points := []complex128{0.3, -0.4, 0.5, 1.7}
	good, err := verifyByComplexADAtRealAxis("sqrt(-1)*x^2/2", "i*x", "x", nil, points)
	if err != nil {
		t.Fatal(err)
	}
	if good.checked != len(points) || good.worst > 1e-12 {
		t.Errorf("correct answer: checked %d of %d, worst %.3g", good.checked, len(points), good.worst)
	}
	bad, err := verifyByComplexADAtRealAxis("-sqrt(-1)*x^2/2", "i*x", "x", nil, points)
	if err != nil {
		t.Fatal(err)
	}
	if bad.checked != len(points) || bad.worst < 1 {
		t.Errorf("conjugate answer: checked %d of %d, worst %.3g (want a refutation, worst >= 1)", bad.checked, len(points), bad.worst)
	}
}

// TestEvalComplexASTSignedZero6vntl: evalComplexAST, the float64 evaluator of root-sum blocks
// (evalOneRootSumBlock), had the same reading of a negated constant: sqrt(-1) = -i, log(-1) = -i*pi.
func TestEvalComplexASTSignedZero6vntl(t *testing.T) {
	env := map[string]complex128{"x": cdSignedZero6vntlPoint}
	for _, form := range cdSignedZero6vntlForms {
		root := complex(0, math.Sqrt(-form.n))
		logv := complex(math.Log(-form.n), math.Pi)
		for _, row := range []struct {
			src  string
			want complex128
		}{
			{"sqrt(" + form.src + ")", root},
			{"(" + form.src + ")^(1/2)", root},
			{"log(" + form.src + ")", logv},
			{"x*sqrt(" + form.src + ")", cdSignedZero6vntlPoint * root},
		} {
			e, errs := parser.Parse(row.src)
			if len(errs) > 0 || e == nil {
				t.Fatalf("parse %q: %v", row.src, errs)
			}
			got, ok := evalComplexAST(e, env)
			if !ok {
				t.Errorf("evalComplexAST(%s) did not evaluate", row.src)
				continue
			}
			if !cdSignedZero6vntlClose(got, row.want) {
				t.Errorf("evalComplexAST(%s) = %v, want the principal value %v", row.src, got, row.want)
			}
			if imag(got) == 0 && math.Signbit(imag(got)) {
				t.Errorf("evalComplexAST(%s) = %v carries a -0 imaginary part", row.src, got)
			}
		}
	}
}

// TestCevalRadicalSumSignedZero6vntl: cevalRadicalSum, the finite-difference evaluator of the
// radical-sum, Chebyshev and format routes, read a negated constant on the cut from below too.
func TestCevalRadicalSumSignedZero6vntl(t *testing.T) {
	x := cdSignedZero6vntlPoint
	for _, form := range cdSignedZero6vntlForms {
		root := complex(0, math.Sqrt(-form.n))
		logv := complex(math.Log(-form.n), math.Pi)
		for _, row := range []struct {
			src  string
			want complex128
		}{
			{"sqrt(" + form.src + ")", root},
			{"(" + form.src + ")^(1/2)", root},
			{"log(" + form.src + ")", logv},
			{"x*sqrt(" + form.src + ")", x * root},
		} {
			e, errs := parser.Parse(row.src)
			if len(errs) > 0 || e == nil {
				t.Fatalf("parse %q: %v", row.src, errs)
			}
			got, ok := cevalRadicalSum(e, x)
			if !ok {
				t.Errorf("cevalRadicalSum(%s) did not evaluate", row.src)
				continue
			}
			if !cdSignedZero6vntlClose(got, row.want) {
				t.Errorf("cevalRadicalSum(%s) = %v, want the principal value %v", row.src, got, row.want)
			}
		}
	}
}
