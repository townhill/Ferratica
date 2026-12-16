package polynomial

import (
	"math"
	"math/cmplx"
	"strings"
	"testing"

	"ferratica/ast"
	"ferratica/parser"
)

// Ferratica-3i86i: the public text of an antiderivative prints its Ei(u), Ei(-u) pairs as
// Shi(u)/Chi(u) (NIST Handbook 6.2.15-6.2.16, 6.5.3-6.5.4).

// foldDerivativeSamples are off-axis sample points, where every Ei, Chi and log of the fixtures is
// analytic.
var foldDerivativeSamples = []complex128{0.7 + 0.3i, 1.3 - 0.4i, 2.1 + 0.6i, -0.8 + 0.5i, -1.6 - 0.7i}

var foldDerivativeParams = map[string]complex128{"a": 1.3 + 0.2i, "b": 0.7 - 0.1i, "c": 0.4 + 0.3i, "d": 1.9 - 0.2i, "e": 0.6 + 0.1i, "f": 1.1 - 0.3i}

// derivativeGap returns the largest |D(left) - D(right)| / (1 + |D(left)|) over the samples.
func derivativeGap(t *testing.T, left, right, variable string) float64 {
	t.Helper()
	l, errs := parser.Parse(left)
	if len(errs) > 0 {
		t.Fatalf("parse %q: %v", left, errs)
	}
	r, errs := parser.Parse(right)
	if len(errs) > 0 {
		t.Fatalf("parse %q: %v", right, errs)
	}
	worst := 0.0
	for _, z := range foldDerivativeSamples {
		env := map[string]complex128{variable: z}
		for k, v := range foldDerivativeParams {
			env[k] = v
		}
		dl, err := cdEval(l, variable, env)
		if err != nil {
			t.Fatalf("evaluate %q at %v: %v", left, z, err)
		}
		dr, err := cdEval(r, variable, env)
		if err != nil {
			t.Fatalf("evaluate %q at %v: %v", right, z, err)
		}
		worst = math.Max(worst, cmplx.Abs(dl.d-dr.d)/(1+cmplx.Abs(dl.d)))
	}
	return worst
}

func TestFoldExponentialIntegralPairsRewritesPairs(t *testing.T) {
	cases := []struct{ name, in, want string }{
		{"sinh(x)/x", "((-1/2)*(Ei(-1*x))) + ((1/2)*(Ei(x)))", "Shi(x)"},
		{"cosh(x)/x", "((1/2)*(Ei(-1*x))) + ((1/2)*(Ei(x)))", "Chi(x)"},
		{"sinh(x)^3/x", "((-1/8)*(Ei(-3*x))) + ((3/8)*(Ei(-1*x))) + ((-3/8)*(Ei(x))) + ((1/8)*(Ei(3*x)))",
			"(1/4)*Shi(3*x) - (3/4)*Shi(x)"},
		{"sign spelled inside a product", "(-1/2)*Ei((-x)*a) + (1/2)*Ei(x*a)", "Shi(a*x)"},
		{"unequal coefficients", "(3/2)*Ei(x) - (1/2)*Ei(-x)", "2*Shi(x) + Chi(x)"},
		{"affine argument", "Ei(1 - x) + Ei(x - 1)", "2*Chi(1 - x)"},
		{"pair written with Ei(-u) last", "(1/2)*Ei(2*x) - (1/2)*Ei(-2*x) + log(x)", "Shi(2*x) + log(x)"},
		{"exp(0) cofactors (sinh(x)/x^2)",
			"((-1)/2*-1*exp(-1*(-0))*Ei(-1*x) + (1/2*exp(-1*x))/x) + (1/2*exp(-0)*Ei(x) + ((-1)/2*exp(x))/x)",
			"Chi(x) + (1/2*exp((-1)*x))/x + ((-1)/2*exp(x))/x"},
		{"Mobius radical, parametric cofactor",
			"1/(8*a)*Ei(-3*sqrt(1 - a*x)/sqrt(1 + a*x)) + (-3)/(8*a)*Ei(-((sqrt(1 - a*x)/sqrt(1 + a*x)))) + 3/(8*a)*Ei(sqrt(1 - a*x)/sqrt(1 + a*x)) + (-1)/(8*a)*Ei(3*sqrt(1 - a*x)/sqrt(1 + a*x))",
			"3/(4*a)*Shi(sqrt(1 - a*x)/sqrt(1 + a*x)) - 1/(4*a)*Shi((3*sqrt(1 - a*x))/sqrt(1 + a*x))"},
		{"all terms negative", "(-1)/(2*a)*Ei(-((sqrt(1 - a*x)/sqrt(1 + a*x)))) + (-1)/(2*a)*Ei(sqrt(1 - a*x)/sqrt(1 + a*x))",
			"(-1)/a*Chi(sqrt(1 - a*x)/sqrt(1 + a*x))"},
		{"shifted, exp(+-k) cofactors (sinh(a+b*x)/(c+d*x))",
			"(-1)/(2*d)*exp(((-d)*a + c*b)/d)*Ei(((-c - x*d)*b)/d) + 1/(2*d)*exp((d*a - c*b)/d)*Ei(((c + x*d)*b)/d)",
			"cosh(a - (b*c)/d)/d*Shi((b*c)/d + b*x) + sinh(a - (b*c)/d)/d*Chi((b*c)/d + b*x)"},
		{"shifted, cosh carrier (cosh(a+b*x)/(c+d*x))",
			"(1 / (2*d)*exp((-d*a + c*b) / d))*Ei(((-c - x*d)*b) / d) + (1 / (2*d)*exp((d*a - c*b) / d))*Ei(((c + x*d)*b) / d)",
			"sinh(a - (b*c)/d)/d*Shi((b*c)/d + b*x) + cosh(a - (b*c)/d)/d*Chi((b*c)/d + b*x)"},
		{"shifted, numeric k oriented positive (sinh(1+2*x)/(3+x))", "(-1/2)*exp(5)*Ei(-2*x - 6) + (1/2)*exp(-5)*Ei(2*x + 6)",
			"cosh(5)*Shi(6 + 2*x) - sinh(5)*Chi(6 + 2*x)"},
		{"distributed over exp(+-a)*(...) (sinh(a+b*x)/(c+d*x)^2)",
			"exp((-1)*a)*((-1)/(2*d^2)*(-1)*b*exp((-1)*b*(-(((d*c)/d^2))))*Ei(((-1)*b*(d^2*x + d*c))/d^2) + ((1/2)*exp((-1)*b*x))/(d^2*x + d*c)) + exp(a)*(1/(2*d^2)*b*exp(b*(-(((d*c)/d^2))))*Ei((b*(d^2*x + d*c))/d^2) + ((-1/2)*exp(b*x))/(d^2*x + d*c))",
			"(b*sinh(a - (b*c)/d))/d^2*Shi((b*c)/d + b*x) + (b*cosh(a - (b*c)/d))/d^2*Chi((b*c)/d + b*x) + exp((-1)*a)*(1/2*exp((-1)*b*x))/(d^2*x + d*c) + exp(a)*((-1)/2*exp(b*x))/(d^2*x + d*c)"},
		{"pooled terms cancel", "exp(1)*Ei(x) - exp(1)*Ei(x) + exp(-1)*Ei(-x) - exp(-1)*Ei(-x) + log(x)", "log(x)"},
		{"distributed over a quotient", "((1/2)*Ei(x) - (1/2)*Ei(-x) + exp(x))/a", "1/a*Shi(x) + exp(x)/a"},
		{"k keeps its mixed signs (e - c*f/d)",
			"exp((-1)*e)*(((-i)*a)/(2*d^2)*(-1)*f*exp((-1)*f*(-(((d*c)/d^2))))*Ei(((-1)*f*(d^2*x + d*c))/d^2)) + exp(e)*((i*a)/(2*d^2)*f*exp(f*(-(((d*c)/d^2))))*Ei((f*(d^2*x + d*c))/d^2))",
			"(i*a*f*sinh(e - (c*f)/d))/d^2*Shi((c*f)/d + f*x) + (i*a*f*cosh(e - (c*f)/d))/d^2*Chi((c*f)/d + f*x)"},
		{"shifted, several exp factors (sinh(a+b*x)^2/(c+d*x))",
			"(exp(-2*(a + b*0)))*(((1)/(4*d))*exp(-2*b*(-((4*c)))/(4*d))*(Ei(-2*b*(x - (-((4*c)))/(4*d))))) + ((-1 / (2*d))*log(2*c+2*x*d)) + (exp(2*(a + b*0)))*(((1)/(4*d))*exp(2*b*(-((4*c)))/(4*d))*(Ei(2*b*(x - (-((4*c)))/(4*d)))))",
			"sinh(2*a - (2*b*c)/d)/(2*d)*Shi((2*b*c)/d + 2*b*x) + cosh(2*a - (2*b*c)/d)/(2*d)*Chi((2*b*c)/d + 2*b*x) + (-1)/(2*d)*log(2*c + 2*x*d)"},
	}
	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			got := foldExponentialIntegralPairs(tc.in, "x")
			if got != tc.want {
				t.Fatalf("fold(%q)\n got %q\nwant %q", tc.in, got, tc.want)
			}
			if strings.Contains(got, "Ei(") {
				t.Fatalf("an Ei pair survived: %q", got)
			}
			// The fold is exact as an antiderivative: the derivative is unchanged.
			if gap := derivativeGap(t, tc.in, got, "x"); gap > 1e-9 {
				t.Fatalf("derivative changed by %.3g: %q -> %q", gap, tc.in, got)
			}
		})
	}
}

func TestFoldExponentialIntegralPairsKeepsWhatItCannotFold(t *testing.T) {
	cases := []struct{ name, in, variable string }{
		{"cofactor depends on the variable", "x*Ei(x) - x*Ei(-x)", "x"},
		{"exp cofactor of the variable", "exp(x)*Ei(-x) - exp(-x)*Ei(x)", "x"},
		{"single Ei", "Ei(x)", "x"},
		{"arguments not opposite", "Ei(x) + Ei(-2*x)", "x"},
		{"different cofactors", "(1/a)*Ei(x) - (1/b)*Ei(-x)", "x"},
		{"exp(+-k) with s != +-r", "(1/2)*exp(1)*Ei(x) + (1/3)*exp(-1)*Ei(-x)", "x"},
		{"exp cofactors not opposite", "exp(1)*Ei(x) - exp(1)*Ei(-x)", "x"},
		{"product of Ei calls", "Ei(x)*Ei(-x)", "x"},
		{"two-argument Ei is E_n", "Ei(1, x) - Ei(1, -x)", "x"},
		{"unknown variable", "(1/2)*Ei(x) - (1/2)*Ei(-x)", ""},
		{"sentinel", "Non-elementary integral", "x"},
	}
	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			if got := foldExponentialIntegralPairs(tc.in, tc.variable); got != tc.in {
				t.Fatalf("fold(%q) = %q, want it unchanged", tc.in, got)
			}
		})
	}
}

// TestFoldNeedsConstantCofactors shows why a cofactor depending on the variable keeps its Ei pair:
// Ei(z) - Ei(-z) - 2*Shi(z) is the locally constant +-i*pi, which x*(...) turns into the
// nonconstant +-i*pi*x, so x*Ei(x) - x*Ei(-x) and 2*x*Shi(x) differ in their derivatives.
func TestFoldNeedsConstantCofactors(t *testing.T) {
	if gap := derivativeGap(t, "x*Ei(x) - x*Ei(-x)", "2*x*Shi(x)", "x"); gap < 0.1 {
		t.Fatalf("derivatives agree to %.3g; the variable-dependent fold would be exact", gap)
	}
}

func TestComplexShiChiValues(t *testing.T) {
	// Shi(1) and Chi(1) from the series of 6.2.15-6.2.16.
	for _, tc := range []struct {
		name string
		got  func(complex128) (complex128, bool)
		want float64
	}{
		{"Shi(1)", cmplxShi, 1.0572508753757285146},
		{"Chi(1)", cmplxChi, 0.8378669409802082409},
	} {
		v, ok := tc.got(1)
		if !ok || cmplx.Abs(v-complex(tc.want, 0)) > 1e-14 {
			t.Fatalf("%s = %v (ok=%v), want %.17g", tc.name, v, ok, tc.want)
		}
	}
	// NIST 6.5.3-6.5.4 with 6.2.6 on the positive axis, Ei(-x) being the real -E1(x).
	for _, x := range []float64{0.25, 1, 2.5, 7, 19} {
		eiPos, _ := cmplxEi(complex(x, 0))
		eiNeg, _ := cmplxEi(complex(-x, 0))
		realEiNeg := real(eiNeg)
		shi, _ := cmplxShi(complex(x, 0))
		chi, _ := cmplxChi(complex(x, 0))
		if d := math.Abs(real(shi) - (real(eiPos)-realEiNeg)/2); d > 1e-12*math.Max(1, math.Abs(real(shi))) {
			t.Errorf("Shi(%g) = %v, (Ei(x)-Ei(-x))/2 = %v", x, real(shi), (real(eiPos)-realEiNeg)/2)
		}
		if d := math.Abs(real(chi) - (real(eiPos)+realEiNeg)/2); d > 1e-12*math.Max(1, math.Abs(real(chi))) {
			t.Errorf("Chi(%g) = %v, (Ei(x)+Ei(-x))/2 = %v", x, real(chi), (real(eiPos)+realEiNeg)/2)
		}
	}
	// Off the axis the pairs differ from 2*Shi, 2*Chi by the locally constant -+i*pi.
	for _, z := range []complex128{0.6 + 0.8i, -1.2 + 0.4i, 2 - 1.5i, -0.3 - 2i} {
		eiPos, _ := cmplxEi(z)
		eiNeg, _ := cmplxEi(-z)
		shi, _ := cmplxShi(z)
		chi, _ := cmplxChi(z)
		jump := complex(0, math.Pi)
		if imag(z) < 0 {
			jump = -jump
		}
		if d := cmplx.Abs(eiPos - eiNeg - 2*shi - jump); d > 1e-12 {
			t.Errorf("Ei(z) - Ei(-z) - 2*Shi(z) - %v = %v at z = %v", jump, eiPos-eiNeg-2*shi-jump, z)
		}
		if d := cmplx.Abs(eiPos + eiNeg - 2*chi + jump); d > 1e-12 {
			t.Errorf("Ei(z) + Ei(-z) - 2*Chi(z) + %v = %v at z = %v", jump, eiPos+eiNeg-2*chi+jump, z)
		}
	}
}

func TestComplexADVerifiesShiChiAnswers(t *testing.T) {
	cases := []struct {
		integrand, answer string
		certifies         bool
	}{
		{"sinh(x)/x", "Shi(x)", true},
		{"cosh(x)/x", "Chi(x)", true},
		{"sinh(x)^3/x", "(1/4)*Shi(3*x) - (3/4)*Shi(x)", true},
		{"cosh(a*x)/x", "Chi(a*x)", true},
		{"sinh(x)/x", "Chi(x)", false},
		{"sinh(x)^3/x", "(1/4)*Shi(3*x) + (3/4)*Shi(x)", false},
	}
	for _, tc := range cases {
		if got := verifyHypergeometricAnswerByComplexAD(tc.integrand, tc.answer, "x").Certifies(); got != tc.certifies {
			t.Errorf("complex AD of %q for %q: certifies = %v, want %v", tc.answer, tc.integrand, got, tc.certifies)
		}
	}
}

// TestIntegrateStringPrintsShiChi runs the public string API end to end. Each answer must carry no Ei,
// name the expected calls, and match the RUBI reference under RubiResultEquivalent.
func TestIntegrateStringPrintsShiChi(t *testing.T) {
	cases := []struct {
		integrand string
		params    []string
		want      string // exact text, when pinned
		calls     []string
		rubi      string
	}{
		{"sinh(x)/x", nil, "Shi(x)", nil, "Shi(x)"},
		{"cosh(x)/x", nil, "Chi(x)", nil, "Chi(x)"},
		{"sinh(x)^3/x", nil, "(1/4)*Shi(3*x) - (3/4)*Shi(x)", nil, "-3/4*Shi(x)+1/4*Shi(3*x)"},
		{"sinh(2*x)/x", nil, "Shi(2*x)", nil, "Shi(2*x)"},
		{"cosh(x)^2/x", nil, "", []string{"Chi(2*x)"}, "1/2*Chi(2*x)+1/2*log(x)"},
		{"sinh(x)/x^2", nil, "", []string{"Chi(x)"}, "Chi(x)-sinh(x)/x"},
		{"cosh(x)/x^2", nil, "", []string{"Shi(x)"}, "Shi(x)-cosh(x)/x"},
		{"(cosh(x)+2*sinh(x))/x", nil, "2*Shi(x) + Chi(x)", nil, "Chi(x)+2*Shi(x)"},
		{"sinh(x+1)/x", nil, "cosh(1)*Shi(x) + sinh(1)*Chi(x)", nil, "Chi(x)*sinh(1)+cosh(1)*Shi(x)"},
		{"sinh(a*x)/x", []string{"a"}, "Shi(a*x)", nil, "Shi(a*x)"},
		{"sinh(a+b*x)/(c+d*x)", []string{"a", "b", "c", "d"}, "", []string{"Shi(", "Chi("},
			"cosh(a-b*c/d)*Shi(b*c/d+b*x)/d+Chi(b*c/d+b*x)*sinh(a-b*c/d)/d"},
		{"sinh(sqrt(1-a*x)/sqrt(1+a*x))^3/(1-a^2*x^2)", []string{"a"}, "", []string{"Shi(sqrt(1 - a*x)/sqrt(1 + a*x))"},
			"3/4*Shi(sqrt(1-a*x)/sqrt(1+a*x))/a-1/4*Shi(3*sqrt(1-a*x)/sqrt(1+a*x))/a"},
		{"cosh(sqrt(1-a*x)/sqrt(1+a*x))/(1-a^2*x^2)", []string{"a"}, "", []string{"Chi(sqrt(1 - a*x)/sqrt(1 + a*x))"},
			"-Chi(sqrt(1-a*x)/sqrt(1+a*x))/a"},
		// Powers of a shifted hyperbolic: the folded cosh(k)*Shi(u) + sinh(k)*Chi(u) cancels badly in
		// float64 and the symbolic verifier declines, so the 256-bit complex-AD certificate decides
		// (rubiHighPrecisionComplexADEquivalent; RUBI 6.1.1 rows 11 and 19, 6.2.1 row 19, 6.7.1 row 329).
		{"sinh(a+b*x)^2/(c+d*x)", []string{"a", "b", "c", "d"}, "", []string{"Shi((2*b*c)/d + 2*b*x)", "Chi((2*b*c)/d + 2*b*x)"},
			"1/2*Chi(2*b*c/d+2*b*x)*cosh(2*a-2*b*c/d)/d-1/2*log(c+d*x)/d+1/2*Shi(2*b*c/d+2*b*x)*sinh(2*a-2*b*c/d)/d"},
		{"sinh(a+b*x)^3/(c+d*x)", []string{"a", "b", "c", "d"}, "", []string{"Shi((3*b*c)/d + 3*b*x)", "Chi((b*c)/d + b*x)"},
			"-3/4*cosh(a-b*c/d)*Shi(b*c/d+b*x)/d+1/4*cosh(3*a-3*b*c/d)*Shi(3*b*c/d+3*b*x)/d+1/4*Chi(3*b*c/d+3*b*x)*sinh(3*a-3*b*c/d)/d-3/4*Chi(b*c/d+b*x)*sinh(a-b*c/d)/d"},
		{"sinh(a+b*x)/(c+d*x)^2", []string{"a", "b", "c", "d"}, "", []string{"Shi((b*c)/d + b*x)", "Chi((b*c)/d + b*x)"},
			"b*Chi(b*c/d+b*x)*cosh(a-b*c/d)/d^2+b*Shi(b*c/d+b*x)*sinh(a-b*c/d)/d^2-sinh(a+b*x)/(d*(c+d*x))"},
		{"cosh(a+b*x)^3*sinh(a+b*x)^3/x", []string{"a", "b"}, "", []string{"Shi(6*b*x)", "Chi(2*b*x)"},
			"-3/32*Chi(2*b*x)*sinh(2*a)+1/32*Chi(6*b*x)*sinh(6*a)-3/32*cosh(2*a)*Shi(2*b*x)+1/32*cosh(6*a)*Shi(6*b*x)"},
	}
	for _, tc := range cases {
		t.Run(tc.integrand, func(t *testing.T) {
			var got string
			var err error
			if tc.params == nil {
				got, err = IntegrateString(tc.integrand, "x")
			} else {
				got, err = IntegrateStringWithParams(tc.integrand, "x", tc.params)
			}
			if err != nil {
				t.Fatalf("integrate %q: %v", tc.integrand, err)
			}
			if strings.Contains(got, "Ei(") {
				t.Fatalf("∫%s dx = %q still prints Ei", tc.integrand, got)
			}
			if tc.want != "" && got != tc.want {
				t.Fatalf("∫%s dx = %q, want %q", tc.integrand, got, tc.want)
			}
			for _, call := range tc.calls {
				if !strings.Contains(got, call) {
					t.Fatalf("∫%s dx = %q, want it to contain %q", tc.integrand, got, call)
				}
			}
			if !RubiResultEquivalent(tc.integrand, "x", got, tc.rubi) {
				t.Fatalf("∫%s dx = %q is not equivalent to the RUBI answer %q", tc.integrand, got, tc.rubi)
			}
		})
	}
}

// TestRubiHighPrecisionShiChiRejectsWrongAnswers: the 256-bit fallback certifies only correct
// answers; swapping the cosh/sinh coefficients of the shifted fold, or the Shi/Chi pair, is refused.
func TestRubiHighPrecisionShiChiRejectsWrongAnswers(t *testing.T) {
	integrand := "sinh(a+b*x)^2/(c+d*x)"
	right := "sinh(2*a - (2*b*c)/d)/(2*d)*Shi((2*b*c)/d + 2*b*x) + cosh(2*a - (2*b*c)/d)/(2*d)*Chi((2*b*c)/d + 2*b*x) + (-1)/(2*d)*log(2*c + 2*x*d)"
	if !rubiHighPrecisionComplexADEquivalent(integrand, right, "x") {
		t.Fatalf("the 256-bit certificate refused the correct answer %q", right)
	}
	for _, wrong := range []string{
		"cosh(2*a - (2*b*c)/d)/(2*d)*Shi((2*b*c)/d + 2*b*x) + sinh(2*a - (2*b*c)/d)/(2*d)*Chi((2*b*c)/d + 2*b*x) + (-1)/(2*d)*log(2*c + 2*x*d)",
		"sinh(2*a - (2*b*c)/d)/(2*d)*Chi((2*b*c)/d + 2*b*x) + cosh(2*a - (2*b*c)/d)/(2*d)*Shi((2*b*c)/d + 2*b*x) + (-1)/(2*d)*log(2*c + 2*x*d)",
		"sinh(2*a - (2*b*c)/d)/(2*d)*Shi((2*b*c)/d + 2*b*x) + cosh(2*a - (2*b*c)/d)/(2*d)*Chi((2*b*c)/d + 2*b*x)",
	} {
		if rubiHighPrecisionComplexADEquivalent(integrand, wrong, "x") {
			t.Errorf("the 256-bit certificate accepted the wrong answer %q", wrong)
		}
		if RubiResultEquivalent(integrand, "x", wrong, right) {
			t.Errorf("RubiResultEquivalent accepted the wrong answer %q", wrong)
		}
	}
}

// TestShiChiFoldIsPublicOnly pins the boundary: the strings that routes exchange keep Ei (the field
// builder adjoins Ei, and routes re-parse those strings), and only the public text folds.
func TestShiChiFoldIsPublicOnly(t *testing.T) {
	internal, err := integrateStringSentinel("sinh(x)/x", "x")
	if err != nil {
		t.Fatal(err)
	}
	if !strings.Contains(internal, "Ei(") || strings.Contains(internal, "Shi(") {
		t.Fatalf("internal text %q: want the Ei pair, not Shi", internal)
	}
	public, err := IntegrateString("exp(x)/x", "x")
	if err != nil {
		t.Fatal(err)
	}
	if !strings.Contains(public, "Ei(x)") {
		t.Fatalf("∫exp(x)/x dx = %q: an unpaired Ei must stay", public)
	}
}

// TestHighPrecisionEvaluatorShiChi: the 256-bit extended evaluator admits Shi/Chi as it admits Si/Ci
// (lifted values, exact hyperbolic derivative factors), and the plain one declines them.
func TestHighPrecisionEvaluatorShiChi(t *testing.T) {
	pts := []complex128{0.37 + 0.21i, -1.2 + 0.8i, 2.4 - 1.7i, 5.5}
	cases := []struct {
		f, df string
		ref   func(complex128) (complex128, bool)
	}{
		{"Shi(x)", "sinh(x)/x", cmplxShi},
		{"Chi(x)", "cosh(x)/x", cmplxChi},
	}
	for _, c := range cases {
		f, _ := parser.Parse(c.f)
		df, _ := parser.Parse(c.df)
		for _, x := range pts {
			eval := func(e ast.Expr, extended bool) (rsBigDual, bool) {
				env, _ := newRsBigEnv(nil)
				xb, _ := rsBigFromComplex(x)
				env.syms["x"] = rsBigDual{xb, rsBigOne()}
				env.extended = extended
				return env.evalTop(e)
			}
			if _, ok := eval(f, false); ok {
				t.Fatalf("the plain evaluator admitted %s", c.f)
			}
			got, ok := eval(f, true)
			if !ok {
				t.Fatalf("%s at %v declined", c.f, x)
			}
			want, ok := eval(df, true)
			if !ok {
				t.Fatalf("%s at %v declined", c.df, x)
			}
			if d, scale := mdz9kDist(got.d, want.v), mdz9kMag(want.v); d > 1e-70*math.Max(1, scale) {
				t.Errorf("d/dx %s at %v: %v away from %s", c.f, x, d, c.df)
			}
			ref, _ := c.ref(x)
			if gc, _ := got.v.c128(); cmplx.Abs(gc-ref) > 1e-14*math.Max(1, cmplx.Abs(ref)) {
				t.Errorf("%s at %v = %v, series %v", c.f, x, gc, ref)
			}
		}
	}
}
