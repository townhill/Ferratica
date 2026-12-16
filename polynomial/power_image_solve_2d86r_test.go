package polynomial

import (
	"strings"
	"testing"
	"time"

	"ferratica/internal/loadbudget"
)

// RUBI 4.1.4.2 row 33 (Ferratica-2d86r): the proved verdict came back only after 40-85 s, because the
// term-by-term trig chart (trigChartSumSplitAnswer) sent the piece (c+d*sin)^n*(a+b*sin)^m through the exact core
// as a nested request, where the sine-chart certificate did not run. A nested request now gets the PROVED verdict
// and never the special-function answer.
func TestPowerImageSubstitutionNestedRequestGetsVerdictOnly(t *testing.T) {
	nested := func(o *IntegrateOptions) { o.nestedWork = true }
	for _, tc := range []struct {
		integrand string
		params    []string
		method    string
	}{
		// The piece of row 33, and its two siblings.
		{"(c+d*sin(e1+f*x))^n*(a+b*sin(e1+f*x))^m", []string{"a", "b", "c", "d", "e1", "f", "m", "n"}, "power-image-substitution-sine"},
		{"sin(e1+f*x)*(c+d*sin(e1+f*x))^n*(a+b*sin(e1+f*x))^m", []string{"a", "b", "c", "d", "e1", "f", "m", "n"}, "power-image-substitution-sine"},
		{"sin(e1+f*x)^2*(c+d*sin(e1+f*x))^n*(a+b*sin(e1+f*x))^m", []string{"a", "b", "c", "d", "e1", "f", "m", "n"}, "power-image-substitution-sine"},
		// Variations: numeric coefficients, a power of cos, and the root chart.
		{"(3+sin(2*x))^n*(5-2*sin(2*x))^m", []string{"m", "n"}, "power-image-substitution-sine"},
		{"cos(2*x)^p*(3+sin(2*x))^n", []string{"n", "p"}, "power-image-substitution-sine"},
		{"x^m*sqrt(a+c/x+b*sqrt(d/x))", []string{"a", "b", "c", "d", "m"}, "power-image-substitution-root"},
	} {
		start := time.Now()
		out, err := integrateInnerOutcomeWith(tc.integrand, "x", tc.params, nested)
		if err != nil || out == nil {
			t.Fatalf("%s: %v", tc.integrand, err)
		}
		if out.Certificate == nil || out.Certificate.Method != tc.method || out.Status != IntegrationStatusNonElementary ||
			out.Semantics != IntegrationSemanticProvedNonElementary {
			t.Errorf("%s: nested request must get the proved verdict of %s, got status %q, certificate %+v, answer %q",
				tc.integrand, tc.method, out.Status, out.Certificate, out.Formatted)
		}
		if strings.Contains(out.Formatted, "AppellF1") || strings.Contains(out.Formatted, "Hypergeometric") {
			t.Errorf("%s: a nested request must not be answered in special functions: %q", tc.integrand, out.Formatted)
		}
		// The exact core took 40-85 s on the first row; the certificate takes milliseconds.
		if elapsed := time.Since(start); elapsed > loadbudget.Scale(20*time.Second) {
			t.Errorf("%s: nested verdict took %v", tc.integrand, elapsed)
		}
	}
	// The outermost request is unchanged: answered in Appell F1 where the image has an F1 antiderivative.
	requireCertifiedSpecialAnswer(t, "cos(2*x)^p*(3+sin(2*x))^n", []string{"n", "p"}, "power-image-substitution-sine")
	// The bare-factor reading certifies no elementary member.
	for _, s := range []string{"cos(e1+f*x)*(a+b*sin(e1+f*x))^m", "cos(e1+f*x)*sin(e1+f*x)*(a+b*sin(e1+f*x))^m", "cos(e1+f*x)^3*sin(e1+f*x)*(a+b*sin(e1+f*x))^m"} {
		parsed := mustParseForTest(t, s)
		if chart, ok := pisSineChartWithBareCalls(parsed, "x"); !ok {
			t.Errorf("%s: not read by the sine chart", s)
		} else if powerImageCertifiedNonElementary(chart.image, chart.uVar, extractSymbolicParams(parsed, "x")) {
			t.Errorf("%s: an elementary integrand was certified non-elementary", s)
		}
	}
	// An elementary member is decided neither way by the chart, nested or not.
	out, err := integrateInnerOutcomeWith("cos(e1+f*x)*(a+b*sin(e1+f*x))^m", "x", []string{"a", "b", "e1", "f", "m"}, nested)
	if err != nil || out == nil || out.Status != IntegrationStatusSuccess {
		t.Fatalf("cos*(a+b*sin)^m is elementary, got %+v (%v)", out, err)
	}
}

// Row 33 itself through the public pipeline, with variations of the quadratic cofactor.
func TestSine4142Row33VerdictIsFast(t *testing.T) {
	for _, tc := range []struct {
		integrand string
		params    []string
	}{
		{"(a+b*sin(e1+f*x))^m*(c+d*sin(e1+f*x))^n*(A+B*sin(e1+f*x)+C*sin(e1+f*x)^2)", []string{"A", "B", "C", "a", "b", "c", "d", "e1", "f", "m", "n"}},
		{"(a+b*sin(e1+f*x))^m*(c+d*sin(e1+f*x))^n*(A+C*sin(e1+f*x)^2)", []string{"A", "C", "a", "b", "c", "d", "e1", "f", "m", "n"}},
		{"(a+b*sin(e1+f*x))^m*(c+d*sin(e1+f*x))^n*(A+B*sin(e1+f*x))", []string{"A", "B", "a", "b", "c", "d", "e1", "f", "m", "n"}},
	} {
		start := time.Now()
		out, err := IntegrateExpr(tc.integrand, "x", &IntegrateOptions{Params: tc.params, AllowSplit: true, AllowHeuristics: true, Verify: true})
		if err != nil || out == nil {
			t.Fatalf("%s: %v", tc.integrand, err)
		}
		if out.Status != IntegrationStatusNonElementary || out.Semantics != IntegrationSemanticProvedNonElementary {
			t.Errorf("%s: expected the proved verdict, got status %q, answer %q", tc.integrand, out.Status, out.Formatted)
		}
		if elapsed := time.Since(start); elapsed > loadbudget.Scale(30*time.Second) {
			t.Errorf("%s: verdict took %v", tc.integrand, elapsed)
		}
	}
}

// The solvable case of the polynomial-cofactor Risch differential equation
// (power_image_polynomial_cofactor_solve.go): integrands built as D(P*prod B_j^(m_j+1)) return that product as a
// verified elementary answer before the core. The first row hung the core.
func TestPowerImagePolynomialCofactorSolved(t *testing.T) {
	w3 := "((1+m)*b*(c+d*x)*(e1+f*x)+(1+n)*d*(a+b*x)*(e1+f*x)+(1+p)*f*(a+b*x)*(c+d*x))"
	pi3 := "(a+b*x)*(c+d*x)*(e1+f*x)"
	for _, tc := range []struct {
		name      string
		integrand string
		want      string
	}{
		{"three linear bases",
			"(a+b*x)^m*(c+d*x)^n*(e1+f*x)^p*" + w3,
			"(a+b*x)^(m+1)*(c+d*x)^(n+1)*(e1+f*x)^(p+1)"},
		{"two bases",
			"(a+b*x)^m*(c+d*x)^n*((1+m)*b*(c+d*x)+(1+n)*d*(a+b*x))",
			"(a+b*x)^(m+1)*(c+d*x)^(n+1)"},
		{"four bases",
			"(a+b*x)^m*(c+d*x)^n*(e1+f*x)^p*(g+h*x)^q*((1+m)*b*(c+d*x)*(e1+f*x)*(g+h*x)+(1+n)*d*(a+b*x)*(e1+f*x)*(g+h*x)+(1+p)*f*(a+b*x)*(c+d*x)*(g+h*x)+(1+q)*h*(a+b*x)*(c+d*x)*(e1+f*x))",
			"(a+b*x)^(m+1)*(c+d*x)^(n+1)*(e1+f*x)^(p+1)*(g+h*x)^(q+1)"},
		{"a quadratic base",
			"(a+b*x^2)^m*(c+d*x)^n*(e1+f*x)^p*((1+m)*2*b*x*(c+d*x)*(e1+f*x)+(1+n)*d*(a+b*x^2)*(e1+f*x)+(1+p)*f*(a+b*x^2)*(c+d*x))",
			"(a+b*x^2)^(m+1)*(c+d*x)^(n+1)*(e1+f*x)^(p+1)"},
		{"cubic, quadratic and linear bases",
			"(a+b*x^3)^m*(c+d*x^2)^n*(e1+f*x)^p*((1+m)*3*b*x^2*(c+d*x^2)*(e1+f*x)+(1+n)*2*d*x*(a+b*x^3)*(e1+f*x)+(1+p)*f*(a+b*x^3)*(c+d*x^2))",
			"(a+b*x^3)^(m+1)*(c+d*x^2)^(n+1)*(e1+f*x)^(p+1)"},
		{"P of degree one",
			"(a+b*x)^m*(c+d*x)^n*(e1+f*x)^p*(" + pi3 + "+x*" + w3 + ")",
			"x*(a+b*x)^(m+1)*(c+d*x)^(n+1)*(e1+f*x)^(p+1)"},
		{"P of degree two and a constant factor",
			"k*(a+b*x)^m*(c+d*x)^n*(e1+f*x)^p*(2*x*" + pi3 + "+(1+x^2)*" + w3 + ")",
			"k*(1+x^2)*(a+b*x)^(m+1)*(c+d*x)^(n+1)*(e1+f*x)^(p+1)"},
		{"exponents summing to an integer",
			"(a+b*x)^m*(c+d*x)^n*(e1+f*x)^(-m-n-1)*((1+m)*b*(c+d*x)*(e1+f*x)+(1+n)*d*(a+b*x)*(e1+f*x)-(m+n)*f*(a+b*x)*(c+d*x))",
			"(a+b*x)^(m+1)*(c+d*x)^(n+1)*(e1+f*x)^(-m-n)"},
		{"numeric coefficients",
			"(1+2*x)^m*(3-x)^n*(5+7*x)^p*((1+m)*2*(3-x)*(5+7*x)-(1+n)*(1+2*x)*(5+7*x)+(1+p)*7*(1+2*x)*(3-x))",
			"(1+2*x)^(m+1)*(3-x)^(n+1)*(5+7*x)^(p+1)"},
	} {
		t.Run(tc.name, func(t *testing.T) {
			parsed := mustParseForTest(t, tc.integrand)
			params := extractSymbolicParams(parsed, "x")
			start := time.Now()
			out, err := IntegrateExpr(tc.integrand, "x", &IntegrateOptions{Params: params, AllowSplit: true, AllowHeuristics: true, Verify: true})
			if err != nil || out == nil {
				t.Fatalf("%v", err)
			}
			if out.Status != IntegrationStatusSuccess || out.Certificate == nil || !out.Certificate.Verified ||
				out.Certificate.Method != powerImagePolynomialCofactorSolvedMethod {
				t.Fatalf("expected a verified answer of %s, got status %q, certificate %+v, answer %q",
					powerImagePolynomialCofactorSolvedMethod, out.Status, out.Certificate, out.Formatted)
			}
			if !RubiResultEquivalent(tc.integrand, "x", out.Formatted, tc.want) {
				t.Errorf("answer %q is not equivalent to %q", out.Formatted, tc.want)
			}
			if RubiResultEquivalent(tc.integrand, "x", "(11/10)*("+out.Formatted+")", tc.want) {
				t.Errorf("the tampered answer was accepted")
			}
			if elapsed := time.Since(start); elapsed > loadbudget.Scale(60*time.Second) {
				t.Errorf("took %v", elapsed)
			}
		})
	}
}

// A rational exponent mixed in: the reparametrization y^2 = c + d*x runs first, and its image, a nested request
// with the two power bases a + b*(y^2-c)/d and e1 + f*(y^2-c)/d, is solved (its Risch differential equation did not
// return in 90 s in the core).
func TestPowerImagePolynomialCofactorSolvedRationalExponentMixedIn(t *testing.T) {
	integrand := "(a+b*x)^m*(c+d*x)^(1/2)*(e1+f*x)^p*((1+m)*b*(c+d*x)*(e1+f*x)+(3/2)*d*(a+b*x)*(e1+f*x)+(1+p)*f*(a+b*x)*(c+d*x))"
	want := "(a+b*x)^(m+1)*(c+d*x)^(3/2)*(e1+f*x)^(p+1)"
	params := []string{"a", "b", "c", "d", "e1", "f", "m", "p"}
	start := time.Now()
	out, err := IntegrateExpr(integrand, "x", &IntegrateOptions{Params: params, AllowSplit: true, AllowHeuristics: true, Verify: true})
	if err != nil || out == nil || out.Status != IntegrationStatusSuccess {
		t.Fatalf("expected an answer, got %+v (%v)", out, err)
	}
	if !RubiResultEquivalent(integrand, "x", out.Formatted, want) || RubiResultEquivalent(integrand, "x", "(11/10)*("+out.Formatted+")", want) {
		t.Errorf("answer %q is not equivalent to %q, or its tampering was accepted", out.Formatted, want)
	}
	if elapsed := time.Since(start); elapsed > loadbudget.Scale(60*time.Second) {
		t.Errorf("took %v", elapsed)
	}
}

// The solve itself: exact answers, and declines where no polynomial P exists. A decline decides nothing.
func TestPowerImagePolynomialCofactorSolveDirect(t *testing.T) {
	solve := func(s string) (string, bool) {
		t.Helper()
		parsed := mustParseForTest(t, s)
		answer, ok := powerImagePolynomialCofactorSolved(parsed, "x", extractSymbolicParams(parsed, "x"))
		if !ok {
			return "", false
		}
		return formatExpr(answer), true
	}
	w := "((1+m)*b*(c+d*x)*(e1+f*x)+(1+n)*d*(a+b*x)*(e1+f*x)+(1+p)*f*(a+b*x)*(c+d*x))"
	if got, ok := solve("(a+b*x)^m*(c+d*x)^n*(e1+f*x)^p*" + w); !ok || got != "(a + b*x)^(m + 1)*(c + d*x)^(n + 1)*(e1 + f*x)^(p + 1)" {
		t.Errorf("three linear bases: got %q (ok=%v)", got, ok)
	}
	// y = Pi*x^2 with S = -5 = -deg(y): the diagonal entry of the top row vanishes identically, so the system is
	// solved by elimination; the solution is not unique there (a kernel element exists) and any one is an answer.
	pi := "(a+b*x)*(c+d*x)*(e1+f*x)"
	integerS := "(a+b*x)^m*(c+d*x)^n*(e1+f*x)^(-m-n-5)*(2*x*" + pi + "+x^2*((1+m)*b*(c+d*x)*(e1+f*x)+(1+n)*d*(a+b*x)*(e1+f*x)+(1+(-m-n-5))*f*(a+b*x)*(c+d*x)))"
	if got, ok := solve(integerS); !ok {
		t.Errorf("S = -deg(y): not solved")
	} else if !RubiResultEquivalent(integerS, "x", got, "x^2*(a+b*x)^(m+1)*(c+d*x)^(n+1)*(e1+f*x)^(-m-n-4)") {
		t.Errorf("S = -deg(y): %q is not an antiderivative", got)
	}
	for _, s := range []string{
		// The certificate's rows: no solution.
		"(a+b*x)^m*(c+d*x)^n*(e1+f*x)^p*(g+h*x)^2",
		"(a+b*x)^m*(c+d*x)^n*(e1+f*x)^p",
		// A near miss: one coefficient of W changed.
		"(a+b*x)^m*(c+d*x)^n*(e1+f*x)^p*((2+m)*b*(c+d*x)*(e1+f*x)+(1+n)*d*(a+b*x)*(e1+f*x)+(1+p)*f*(a+b*x)*(c+d*x))",
		// One base is left to the core, and a pole of the cofactor is not this route's shape.
		"x*(a+b*x)^m",
		"(a+b*x)^m*(c+d*x)^n/(e1+f*x)",
	} {
		if got, ok := solve(s); ok {
			t.Errorf("%s: must be declined, got %q", s, got)
		}
	}
}
