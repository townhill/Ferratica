package polynomial

import (
	"math"
	"strings"
	"testing"
)

// Ferratica-xrcmo: exp(quadratic) times a polynomial in t, sin(k*t), cos(k*t) integrates to error
// functions (integrate_gaussian_trig_image.go), and through the inverse-trig substitution answers the RUBI 5.1
// rows e^(arcsin(a+b*x)^2)*x^m.

func TestGaussianTrigPolynomialAnswer_CertifiedByComplexAD(t *testing.T) {
	cases := []string{
		"exp(x^2)*cos(x)",
		"exp(x^2)*sin(x)^3*cos(x)",
		"exp(-x^2)*sin(2*x)",
		"exp(-x^2/3)*cos(x/2)^2",
		"exp(2*x^2+1)*sin(x)*cos(3*x)",
		"exp(x^2+x)*cos(x)",       // c1 != 0: the phase factor cos(phi) - i*sin(phi)
		"exp(-3*x^2+2*x-1)",       // no trig at all
		"x*exp(x^2)*sin(x)",       // n = 1
		"x^2*exp(-x^2)*cos(2*x)",  // n = 2
		"x^3*exp(x^2/2)*sin(x)^2", // n = 3
		"(1+x)^2*exp(-x^2)*cos(x)",
		"exp(c*x^2)*cos(x)/c", // symbolic A
		"x*exp(x^2)",          // elementary: the erfi coefficient vanishes
	}
	for _, integrand := range cases {
		t.Run(integrand, func(t *testing.T) {
			answer, ok := gaussianTrigPolynomialAnswer(mustParseExpr(t, integrand), "x")
			if !ok {
				t.Fatalf("declined %q", integrand)
			}
			b15CertifyAndTamper(t, integrand, answer)
		})
	}
}

func TestGaussianTrigPolynomialAnswer_ElementaryCaseHasNoErrorFunction(t *testing.T) {
	answer, ok := gaussianTrigPolynomialAnswer(mustParseExpr(t, "x*exp(x^2)"), "x")
	if !ok || strings.Contains(answer, "erf") {
		t.Fatalf("x*exp(x^2): ok=%v answer=%s", ok, answer)
	}
}

func TestGaussianTrigPolynomialAnswer_DeclinesOutsideScope(t *testing.T) {
	cases := []string{
		"exp(x)*cos(x)",          // A = 0: not a Gaussian
		"exp(x^3)*cos(x)",        // degree 3
		"exp(x^2)*cos(x+1)",      // phase
		"exp(x^2)*cos(c*x)",      // symbolic frequency
		"exp(x^2)/x",             // t in a denominator
		"exp(x^2)*tan(x)",        // not a polynomial in sin, cos
		"x*exp(c*x^2)*cos(x)",    // n >= 1 with symbolic A
		"x*exp(x^2+x)*cos(x)",    // n >= 1 with c1 != 0
		"exp(x^2)*cos(x)+cos(x)", // a term without the Gaussian
	}
	for _, integrand := range cases {
		if answer, ok := gaussianTrigPolynomialAnswer(mustParseExpr(t, integrand), "x"); ok {
			t.Errorf("%q should be declined, got %s", integrand, answer)
		}
	}
}

// The check independent of complex AD: answer(x1) - answer(x0) against Simpson's rule.
func TestGaussianTrigPolynomialAnswer_DefiniteIntegral(t *testing.T) {
	answer, ok := gaussianTrigPolynomialAnswer(mustParseExpr(t, "x^2*exp(-x^2)*cos(2*x)"), "x")
	if !ok {
		t.Fatal("declined")
	}
	f := func(x float64) float64 { return x * x * math.Exp(-x*x) * math.Cos(2*x) }
	b15DefiniteIntegralAgrees(t, "x^2*exp(-x^2)*cos(2*x)", answer, nil, f, 0.1, 1.3)
}

func xrcmoIntegrate(t *testing.T, integrand string, params []string) string {
	t.Helper()
	out, err := IntegrateExpr(integrand, "x", &IntegrateOptions{
		Params: params, AllowSplit: true, AllowHeuristics: true, Verify: true, DisplayMode: AlgebraicLogDisplayExplicit,
	})
	if err != nil || out == nil {
		t.Fatalf("%q: err=%v", integrand, err)
	}
	if outcomeHasNoAntiderivative(out) || strings.Contains(out.Formatted, UndecidedIntegralText) {
		t.Fatalf("%q: no answer: %s", integrand, out.Formatted)
	}
	return out.Formatted
}

func TestRubiB15_ExpArcsinSquared_ErfiRows(t *testing.T) {
	// The corpus declares e on these rows; e^(f(x)) is still Euler's number (two rows keep that spelling).
	rows := []struct {
		integrand string
		params    []string
	}{
		{"e^(arcsin(a*x)^2)*x^3", []string{"a", "e"}},
		{"e^(arcsin(a*x)^2)*x^2", []string{"a"}},
		{"e^(arcsin(a*x)^2)*x", []string{"a"}},
		{"e^(arcsin(a*x)^2)", []string{"a"}},
		{"e^(arcsin(a+b*x)^2)*x^3", []string{"a", "b", "e"}},
		{"e^(arcsin(a+b*x)^2)*x^2", []string{"a", "b"}},
		{"e^(arcsin(a+b*x)^2)*x", []string{"a", "b"}},
		{"e^(arcsin(a+b*x)^2)", []string{"a", "b"}},
	}
	for _, row := range rows {
		t.Run(row.integrand, func(t *testing.T) {
			answer := xrcmoIntegrate(t, row.integrand, row.params)
			if !strings.Contains(answer, "erfi(") {
				t.Fatalf("expected erfi terms, got %s", answer)
			}
			b15CertifyAndTamper(t, row.integrand, answer)
		})
	}
}

// The family beyond the eight rows: arccos, a negative or non-square coefficient, a power of the inverse function.
func TestRubiB15_ExpInverseTrigSquared_Variations(t *testing.T) {
	cases := []string{
		"e^(-arccos(x)^2)*x",
		"exp(2*arcsin(x)^2+1)",
		"arcsin(x)*e^(arcsin(x)^2)*x",
		"arcsin(x)^2*e^(-arcsin(x)^2/3)",
		"exp(-arcsin(2*x)^2)*x^2",
	}
	for _, integrand := range cases {
		t.Run(integrand, func(t *testing.T) {
			b15CertifyAndTamper(t, integrand, xrcmoIntegrate(t, integrand, nil))
		})
	}
}

// The row's own definite integral, independent of complex AD.
func TestRubiB15_ExpArcsinSquared_DefiniteIntegral(t *testing.T) {
	answer := xrcmoIntegrate(t, "e^(arcsin(a*x)^2)*x^3", []string{"a"})
	const a = 0.7
	f := func(x float64) float64 { th := math.Asin(a * x); return math.Exp(th*th) * x * x * x }
	b15DefiniteIntegralAgrees(t, "e^(arcsin(a*x)^2)*x^3", answer, map[string]float64{"a": a}, f, 0.1, 1.2)
}
