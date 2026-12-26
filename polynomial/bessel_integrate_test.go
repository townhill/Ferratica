package polynomial

import (
	"errors"
	"math"
	"strings"
	"testing"

	"ferratica/internal/f64eval"
)

// TestBesselAntiderivatives checks the text of the answers of the rules, and every answer again by a central difference of
// the numeric values, which shares no code with besselVerify.
func TestBesselAntiderivatives(t *testing.T) {
	for _, tc := range []struct{ integrand, want string }{
		{"besselj(1,x)", "-besselj(0, x)"},
		{"x*besselj(0,x)", "x*besselj(1, x)"},
		{"x^2*besselj(1,x)", "x^2*besselj(2, x)"},
		{"x^5*besselj(4,x)", "x^5*besselj(5, x)"},
		{"x*besselj(0,k*x)", "x*besselj(1, k*x)/k"},
		{"x*besselj(0,k*x)^2", "x^2*(besselj(0, k*x)^2+besselj(1, k*x)^2)/2"},
		{"x*besselj(2,k*x)^2", ""}, {"x*besselj(n,k*x)^2", ""}, {"x^(n+1)*besselj(n,k*x)", ""}, {"x^(1-n)*bessely(n,k*x)", ""},
		{"x*besselj(0,(a+k)*x)", ""}, {"x^3*besselj(0,k*x)", ""}, {"x*(1-x^2)*besselj(0,k*x)", ""},
		{"besselj(3,x)", ""}, {"besselj(2,x)/x", ""}, {"besselj(1,2*x+3)", ""}, {"besselj(1,k*x+a)", ""},
		{"besselj(0,sqrt(x))", ""}, {"x*besselj(1,x^2)", ""}, {"besselj(2,1/x)/x", ""},
		{"x^(3/2)*besselj(1/2,x)", ""}, {"x*besselj(1/2,x)^2", ""}, {"x*bessely(-1/3,x)^2", ""}, {"x*besselk(-1/3,x)^2", ""}, {"x*besselk(2/3,x)^2", ""},
		{"x*bessely(0,x)", ""}, {"bessely(5,x)", ""}, {"x*besseli(0,k*x)", ""}, {"besseli(3,x)", ""}, {"x^3*besseli(0,x)", ""},
		{"x*besselk(0,k*x)", ""}, {"besselk(3,x)", ""}, {"x^3*besselk(0,x)", ""}, {"x*besselk(1,3*x)^2", ""}, {"x*besseli(2,k*x)^2", ""},
		{"x*besselj(1,x)*bessely(1,x)", ""}, {"x*besseli(0,x)*besselk(0,x)", ""},
		{"besselj(0,x)*besselj(1,x)", ""}, {"x^3*besselj(1,x)^2", ""}, {"a*x^2*besselj(0,x)*besselj(1,x)+k*besselj(0,x)*besselj(1,x)", ""},
		{"besselj(1,x)+x^2+sin(x)", ""}, {"x*besselj(0,x)+besseli(1,2*x)", ""}, {"besselj(0,1)*x*besselj(0,x)", ""},
		{"besselj_zero(0,1)*x*besselj(0,besselj_zero(0,1)*x)", ""}, {"x*bessel_j(0,x)", ""}, {"x*BesselJ(0,x)", ""},
	} {
		out, err := IntegrateExpr(tc.integrand, "x", &IntegrateOptions{AllowSplit: true, AllowHeuristics: true, Verify: true})
		if err != nil {
			t.Errorf("%s: %v", tc.integrand, err)
			continue
		}
		if tc.want != "" && out.Formatted != tc.want {
			t.Errorf("%s: %s, want %s", tc.integrand, out.Formatted, tc.want)
		}
		if out.Semantics != IntegrationSemanticCertifiedSpecialFunction || !AnswerVerified(out) {
			t.Errorf("%s: semantics %s, verified %v", tc.integrand, out.Semantics, AnswerVerified(out))
		}
		answer, integrand := besselTestFunction(t, out.Formatted), besselTestFunction(t, tc.integrand)
		for _, x := range []float64{0.8, 2.3, 6.1} {
			const h = 1e-4
			slope := (8*(answer(x+h)-answer(x-h)) - (answer(x+2*h) - answer(x-2*h))) / (12 * h)
			if want := integrand(x); math.Abs(slope-want) > 1e-7*(1+math.Abs(want)+math.Abs(answer(x))) {
				t.Errorf("%s: the derivative of %s at %v is %v, the integrand %v", tc.integrand, out.Formatted, x, slope, want)
			}
		}
	}
}

func besselTestFunction(t *testing.T, expr string) func(x float64) float64 {
	t.Helper()
	parsed, err := parseStandaloneExpr(expr)
	if err != nil {
		t.Fatalf("%s: %v", expr, err)
	}
	for name, value := range map[string]string{"k": "13/10", "a": "2/5", "n": "2"} {
		v, _ := parseStandaloneExpr(value)
		parsed = substituteSymbolAST(parsed, name, v)
	}
	program, err := f64eval.Compile(parsed, []string{"x"})
	if err != nil {
		t.Fatalf("%s: %v", expr, err)
	}
	return func(x float64) float64 { return program.Eval([]float64{x}) }
}

// TestBesselIntegralsDeclined: an integrand outside the rules is declined, not an error and not a verdict.
func TestBesselIntegralsDeclined(t *testing.T) {
	for _, integrand := range []string{
		"besselj(0,x)", "besselj(2,x)", "x^2*besselj(0,x)", "besselj(1,x)/x", "besselj(0,x)^2", "(1+besselj(1,x))^2",
		"sin(x)*besselj(0,x)", "x*besselj(0,2*x)*besselj(0,3*x)", "x*besselj(0,2*x+3)", "besselj(x,1)", "besselj(0,sin(x))",
		"1/besselj(0,x)", "x^n*besselj(0,x)", "exp(besselj(1,x))",
	} {
		if out, err := IntegrateExpr(integrand, "x", nil); !errors.Is(err, ErrFunctionNotIntegrated) {
			t.Errorf("%s: outcome %v, error %v", integrand, out, err)
		}
	}
}

// TestBesselVerifyRejects: the check refuses answers that are wrong in a sign, a factor or an order.
func TestBesselVerifyRejects(t *testing.T) {
	for _, tc := range [][2]string{
		{"besselj(0,x)", "besselj(1,x)"}, {"x*besselj(1,x)", "x*besselj(0,k*x)"}, {"x*besselj(1,k*x)", "x*besselj(0,k*x)"},
		{"-besseli(0,x)", "besseli(1,x)"}, {"x*besselk(1,x)", "x*besselk(0,x)"}, {"x^2*besselj(3,x)", "x^2*besselj(1,x)"},
		{"x^2/2*(besselj(0,x)^2-besselj(1,x)^2)", "x*besselj(0,x)^2"}, {"x*bessely(1,x)", "x*besselj(0,x)"},
	} {
		integrand, _ := parseStandaloneExpr(tc[1])
		if besselVerify(tc[0], integrand, false, "x") {
			t.Errorf("%s was accepted for the integral of %s", tc[0], tc[1])
		}
	}
	integrand, _ := parseStandaloneExpr("x*besselj(0,x)")
	if !besselVerify("x*besselj(1,x)", integrand, false, "x") {
		t.Error("the right answer was refused")
	}
}

func TestBesselAnswerConditions(t *testing.T) {
	for _, tc := range [][2]string{
		{"x*besselj(0,k*x)", "k != 0"}, {"x*besselj(0,2*x)", ""}, {"x*besselj(0,k*x)^2", ""}, {"besselj(1,k*x+1)", "k != 0"},
		{"x*besselj(0,k*x)+x*besseli(0,a*x)", "a != 0, k != 0"},
	} {
		out, err := IntegrateExpr(tc[0], "x", nil)
		if err != nil {
			t.Errorf("%s: %v", tc[0], err)
		} else if got := strings.Join(AnswerConditions(out), ", "); got != tc[1] {
			t.Errorf("%s: conditions %q, want %q", tc[0], got, tc[1])
		}
	}
}
