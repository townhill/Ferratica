package polynomial

import (
	"math/cmplx"
	"strings"
	"testing"

	"ferratica/parser"
)

// Ferratica-m47he: the ratio substitution s = T2/T1 for a radicand T1 + T2 with both terms
// depending on x (integrate_radicand_ratio_substitution.go).

func rrsMustParse(t *testing.T, text string) *rrsPlan {
	t.Helper()
	parsed, errs := parser.Parse(text)
	if len(errs) > 0 || parsed == nil {
		t.Fatalf("parse %q: %v", text, errs)
	}
	plan, ok := rrsFindPlan(parsed, "x")
	if !ok {
		return nil
	}
	return plan
}

func TestRadicandRatioSubstitutionPlan(t *testing.T) {
	cases := []struct {
		name, integrand, s, alpha, beta string
		sigma                           int
	}{
		{"timofeev row", "1/((1+x^(2*n))*(-x^2+(1+x^(2*n))^(1/n))^(1/2))", "x^2/(1 + x^(2*n))^(1/n)", "-1/2", "-1/2", -1},
		{"plus sign", "1/((1+x^(2*n))*sqrt((1+x^(2*n))^(1/n)+x^2))", "x^2/(1 + x^(2*n))^(1/n)", "-1/2", "-1/2", 1},
		{"cube root", "1/((1+x^(3*n))*((1+x^(3*n))^(1/n)-x^3)^(1/3))", "x^3/(1 + x^(3*n))^(1/n)", "-2/3", "-1/3", -1},
		{"radical in the numerator", "sqrt((1+x^(2*n))^(1/n)-x^2)/(1+x^(2*n))^(1+1/n)", "x^2/(1 + x^(2*n))^(1/n)", "-1/2", "1/2", -1},
		{"extra power of s", "x^2/((1+x^(2*n))*(1+x^(2*n))^(1/n)*sqrt((1+x^(2*n))^(1/n)-x^2))", "x^2/(1 + x^(2*n))^(1/n)", "1/2", "-1/2", -1},
		{"coefficients", "1/((a+b*x^(2*n))*sqrt((a+b*x^(2*n))^(1/n)-c*x^2))", "(c*x^2)/(a + b*x^(2*n))^(1/n)", "-1/2", "-1/2", -1},
	}
	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			plan := rrsMustParse(t, tc.integrand)
			if plan == nil {
				t.Fatalf("no plan for %q", tc.integrand)
			}
			if got := strings.TrimSpace(formatExpr(plan.s)); got != tc.s {
				t.Errorf("s = %q, want %q", got, tc.s)
			}
			if plan.alpha.RatString() != tc.alpha || plan.beta.RatString() != tc.beta || plan.sigma != tc.sigma {
				t.Errorf("alpha, beta, sigma = %s, %s, %d, want %s, %s, %d",
					plan.alpha.RatString(), plan.beta.RatString(), plan.sigma, tc.alpha, tc.beta, tc.sigma)
			}
		})
	}
}

// Integrands outside the family have no plan: an extra factor that is not a power of s or of 1 +- s, a
// radicand with a term free of x, three terms, and a function the structural derivative does not read.
func TestRadicandRatioSubstitutionDeclines(t *testing.T) {
	for _, integrand := range []string{
		"1/((1+x^(2*n))^2*sqrt((1+x^(2*n))^(1/n)-x^2))",
		"x/((1+x^(2*n))*sqrt((1+x^(2*n))^(1/n)-x^2))",
		"1/((1+x^(2*n))*sqrt((1+x^(2*n))^(1/n)-x^3))",
		"1/sqrt(1-x^(2*n))",
		"1/((1+x^(2*n))*sqrt((1+x^(2*n))^(1/n)-x^2+x^4))",
		"sin(x)/((1+x^(2*n))*sqrt((1+x^(2*n))^(1/n)-x^2))",
	} {
		if plan := rrsMustParse(t, integrand); plan != nil {
			t.Errorf("%q: unexpected plan s = %s", integrand, formatExpr(plan.s))
		}
	}
}

// The exact certificate, not the numeric fit, decides: a unit built with a wrong exponent is not constant.
func TestRadicandRatioSubstitutionCertificateRejectsWrongExponent(t *testing.T) {
	good := mustParseOrNil("(1/((1+x^(2*n))*sqrt((1+x^(2*n))^(1/n)-x^2)))/((2*x/(1+x^(2*n))^(1/n)-2*x*x^(2*n)/((1+x^(2*n))*(1+x^(2*n))^(1/n)))*(x^2/(1+x^(2*n))^(1/n))^(-1/2)*(1-x^2/(1+x^(2*n))^(1/n))^(-1/2))")
	bad := mustParseOrNil("(1/((1+x^(2*n))*sqrt((1+x^(2*n))^(1/n)-x^2)))/((2*x/(1+x^(2*n))^(1/n)-2*x*x^(2*n)/((1+x^(2*n))*(1+x^(2*n))^(1/n)))*(x^2/(1+x^(2*n))^(1/n))^(-1/3)*(1-x^2/(1+x^(2*n))^(1/n))^(-1/2))")
	if good == nil || bad == nil {
		t.Fatal("parse")
	}
	if !rrsProvablyConstant(good, "x") {
		t.Error("the unit of the Timofeev row was not proved constant")
	}
	if rrsProvablyConstant(bad, "x") {
		t.Error("a unit with exponent -1/3 in place of -1/2 was proved constant")
	}
}

func TestRadicandRatioSubstitutionStructuralDerivative(t *testing.T) {
	for _, text := range []string{
		"x^2/(1+x^(2*n))^(1/n)",
		"sqrt((1+x^(2*n))^(1/n)-x^2)/(1+x^(2*n))^(1+1/n)",
		"(a+b*x^3)^(2/3)*x^(-n)-1/(x*sqrt(x+x^5))",
	} {
		e := mustParseOrNil(text)
		d, ok := rrsDerivative(e, "x")
		if !ok || d == nil {
			t.Fatalf("%q: no derivative", text)
		}
		env := map[string]complex128{"x": complex(0.61, 0.23), "n": 1.3, "a": 0.7, "b": 1.9}
		want, err1 := cdEval(e, "x", env)
		got, err2 := cdEval(d, "x", env)
		if err1 != nil || err2 != nil {
			t.Fatalf("%q: eval %v %v", text, err1, err2)
		}
		if cmplx.Abs(got.v-want.d) > 1e-10*(1+cmplx.Abs(want.d)) {
			t.Errorf("%q: D = %v, complex AD gives %v", text, got.v, want.d)
		}
	}
}

func TestRadicandRatioSubstitutionIntegrates(t *testing.T) {
	cases := []struct{ name, integrand, expected string }{
		{"timofeev row", "1/((1+x^(2*n))*(-x^2+(1+x^(2*n))^(1/n))^(1/2))", "arctan(x/sqrt(-x^2+(1+x^(2*n))^(1/n)))"},
		{"cube root", "1/((1+x^(3*n))*((1+x^(3*n))^(1/n)-x^3)^(1/3))", "0"},
		{"coefficients", "1/((a+b*x^(2*n))*sqrt((a+b*x^(2*n))^(1/n)-c*x^2))", "0"},
		{"radical in the numerator", "sqrt((1+x^(2*n))^(1/n)-x^2)/(1+x^(2*n))^(1+1/n)", "0"},
		// RUBI 1.3.2, undecided before this route (found by the corpus screen): no symbolic exponent.
		{"rubi 1.3.2 plus", "1/((a+b*x^4)*sqrt(c*x^2+d*sqrt(a+b*x^4)))", "atanh(x*sqrt(c)/sqrt(c*x^2+d*sqrt(a+b*x^4)))/(a*sqrt(c))"},
		{"rubi 1.3.2 minus", "1/((a+b*x^4)*sqrt(-c*x^2+d*sqrt(a+b*x^4)))", "arctan(x*sqrt(c)/sqrt(-c*x^2+d*sqrt(a+b*x^4)))/(a*sqrt(c))"},
	}
	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			out, err := IntegrateStringWithParams(tc.integrand, "x", []string{"n", "a", "b", "c", "d"})
			if err != nil {
				t.Fatalf("integrate: %v", err)
			}
			if !RubiResultEquivalent(tc.integrand, "x", out, tc.expected) {
				t.Fatalf("answer %q is not an antiderivative of %q", out, tc.integrand)
			}
		})
	}
}

// The answer carries the locally constant unit: its derivative is the integrand at points on both sides of
// the unit's sign change (kappa = 1/2 at 0.61+0.23i and -1/2 at -0.8+0.5i for n = 1.37).
func TestRadicandRatioSubstitutionAnswerHoldsOnBothBranches(t *testing.T) {
	integrand := "1/((1+x^(2*n))*(-x^2+(1+x^(2*n))^(1/n))^(1/2))"
	o, err := IntegrateExpr(integrand, "x", &IntegrateOptions{Params: []string{"n"}, AllowSplit: true, AllowHeuristics: true, Verify: true})
	if err != nil || o == nil || o.Status != IntegrationStatusSuccess {
		t.Fatalf("integrate: %v %+v", err, o)
	}
	if o.Certificate == nil || o.Certificate.Method != "radicand-ratio-substitution" {
		t.Fatalf("unexpected route: %+v", o.Certificate)
	}
	plan := rrsMustParse(t, integrand)
	f, ans := mustParseOrNil(integrand), mustParseOrNil(o.Formatted)
	if plan == nil || f == nil || ans == nil {
		t.Fatal("parse")
	}
	var units []complex128
	for _, x := range []complex128{complex(0.61, 0.23), complex(-0.8, 0.5)} {
		env := map[string]complex128{"x": x, "n": 1.37}
		fv, err1 := cdEval(f, "x", env)
		av, err2 := cdEval(ans, "x", env)
		kv, err3 := cdEval(plan.kappa, "x", env)
		if err1 != nil || err2 != nil || err3 != nil {
			t.Fatalf("eval at %v: %v %v %v", x, err1, err2, err3)
		}
		if cmplx.Abs(av.d-fv.v) > 1e-9*(1+cmplx.Abs(fv.v)) {
			t.Errorf("at %v: D(answer) = %v, integrand = %v", x, av.d, fv.v)
		}
		units = append(units, kv.v)
	}
	if cmplx.Abs(units[0]+units[1]) > 1e-9 || cmplx.Abs(units[0]) < 0.1 {
		t.Errorf("the unit should change sign between the two samples, got %v", units)
	}
}

// An integrand the engine already answers keeps its answer: the route is the last of the post-failure chain.
func TestRadicandRatioSubstitutionDoesNotPreempt(t *testing.T) {
	out, err := IntegrateString("1/((1+x^4)*sqrt(sqrt(1+x^4)-x^2))", "x")
	if err != nil {
		t.Fatalf("integrate: %v", err)
	}
	if strings.TrimSpace(out) != "arctan(x/sqrt(sqrt(1 + x^4) - x^2))" {
		t.Errorf("answer changed: %q", out)
	}
}
