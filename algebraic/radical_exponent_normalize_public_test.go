package algebraic_test

// Public regression for Ferratica-0y53q.8 (review finding A5): a radical P^(k/n) with
// gcd(k, n) = 1 is modelled as y^n = P^k, and when that model exceeds the integral-basis guard the
// core declined although Q(x)(P^(k/n)) = Q(x)(P^(1/n)) has a small model (Trager App. A.2,
// printed p.290). The integrands are D(P^((n-k)/n)/x) = (-P/x^2 + ((n-k)/n) P'/x)/P^(k/n), written
// with the user's P^(k/n), plus rational parts. Every printed answer is differentiated by the
// chain rule at complex points OFF the real axis on both sides of Re x = 0 (principal powers, so
// a branch-wrong transport shows up as a factor e^(2 pi i j/n)), sharing no code with the
// integrator. Declines are allowed only where marked; a "Non-elementary" verdict never is.

import (
	"fmt"
	"math/cmplx"
	"strings"
	"testing"

	"ferratica/polynomial"
)

var radicalNormalizationSamples = []complex128{
	complex(0.45, 0.22), complex(0.85, -0.19), complex(1.8, 0.24), complex(-0.4, 0.28),
	complex(-1.6, 0.23), complex(-0.7, -0.35), complex(-2.3, -0.15), complex(0.3, -0.6),
}

func assertRadicalNormalizationAnswer(t *testing.T, integrand string, mustAnswer bool) string {
	t.Helper()
	// IntegrateExpr, not IntegrateString: the string API prints "Non-elementary integral" for an
	// UNSUPPORTED (undecided) outcome too, so only Status/Semantics can tell a verdict from a decline.
	out, err := polynomial.IntegrateExpr(integrand, "x", nil)
	if err != nil {
		t.Fatalf("integration failed: %v", err)
	}
	if out == nil {
		t.Fatalf("nil outcome")
	}
	reason := ""
	if out.ExactResult != nil {
		reason = out.ExactResult.NonElementaryReason
	}
	if out.Status == polynomial.IntegrationStatusNonElementary ||
		out.Semantics == polynomial.IntegrationSemanticProvedNonElementary ||
		out.Semantics == polynomial.IntegrationSemanticCertifiedAbelianIntegral ||
		strings.TrimSpace(reason) != "" {
		t.Fatalf("FALSE non-elementary verdict for an elementary integrand: status=%s semantics=%s reason=%q formatted=%s",
			out.Status, out.Semantics, reason, out.Formatted)
	}
	rendered := out.Formatted
	lower := strings.ToLower(rendered)
	if out.Status != polynomial.IntegrationStatusSuccess || strings.Contains(lower, "undecided") ||
		strings.Contains(lower, "non-elementary") || strings.TrimSpace(rendered) == "" {
		if mustAnswer {
			t.Fatalf("declined an integrand the normalized model answers: status=%s formatted=%s", out.Status, rendered)
		}
		t.Logf("declined (status=%s semantics=%s): %s", out.Status, out.Semantics, rendered)
		return rendered
	}
	checked := 0
	for _, x := range radicalNormalizationSamples {
		got, e1 := derivativeOfRendered(rendered, x)
		if e1 != nil {
			t.Fatalf("differentiating the printed answer at x=%v: %v\nrendered: %s", x, e1, rendered)
		}
		want, e2 := evalIntegrandComplex(integrand, x)
		if e2 != nil {
			t.Fatalf("evaluating the integrand at x=%v: %v", x, e2)
		}
		if cmplx.IsNaN(got) || cmplx.IsInf(got) || cmplx.IsNaN(want) || cmplx.IsInf(want) {
			continue
		}
		if d := cmplx.Abs(got - want); d > 1e-6*(1+cmplx.Abs(want)) {
			t.Fatalf("the printed answer does not differentiate to the integrand at x=%v: |d| = %.3e\nrendered: %s", x, d, rendered)
		}
		checked++
	}
	if checked < 6 {
		t.Fatalf("only %d usable samples\nrendered: %s", checked, rendered)
	}
	t.Logf("= %.200s", rendered)
	return rendered
}

// TestA5ReviewInputs are the three variations the re-verification found Undecided.
func TestA5ReviewInputs(t *testing.T) {
	for _, integrand := range []string{
		"(x^2+3)/(x*(x^3+x)^(3/4))",
		"(x^2+3)/(x*(x^3+x)^(3/4))+x/(x^2+1)",
		"2*(x^2+3)/(x*(x^3+x)^(3/4))+3*x^2",
		"(x^2+3)/(x*(x^3+x)^(3/4))+1/x",
	} {
		t.Run(integrand, func(t *testing.T) {
			assertRadicalNormalizationAnswer(t, integrand, true)
		})
	}
}

// TestCoprimePowerRadicalFamily sweeps (n, k) and P. mustAnswer marks the models y^n = P^k that
// exceed the guard (n*k*deg P > 32) and normalize below it (n*deg P <= 32): exactly the inputs
// this fix reaches. The others keep their established route and are held to "verified or
// declined".
func TestCoprimePowerRadicalFamily(t *testing.T) {
	type poly struct{ p, dp string }
	cases := []struct {
		n, k       int
		P          poly
		extra      string
		mustAnswer bool
	}{
		{4, 3, poly{"x^3+2", "3*x^2"}, "+x/(x^2+1)", true},
		{4, 3, poly{"x^3-x+1", "3*x^2-1"}, "+3*x^2", true},
		// Not (x^2+x+1, "+1/x"): that under-the-guard model takes ~260 s on the established
		// route, before and after this change (see the 0y53q.8 report).
		{4, 3, poly{"x^2+2", "2*x"}, "+3*x^2", false},
		{3, 2, poly{"x^3+x+1", "3*x^2+1"}, "+1/x", false},
		{3, 2, poly{"x^2+3", "2*x"}, "+x/(x^2+1)", false},
		{5, 2, poly{"x^3+x", "3*x^2+1"}, "+3*x^2", false},
		{5, 2, poly{"x^2+2", "2*x"}, "", false},
		{5, 3, poly{"x^3-x+1", "3*x^2-1"}, "", true},
		{5, 3, poly{"x^3+2", "3*x^2"}, "+x/(x^2+1)", true},
		{5, 3, poly{"x^2+x+1", "2*x+1"}, "+3*x^2", false},
		{6, 5, poly{"x^2+1", "2*x"}, "+x/(x^2+1)", true},
		{6, 5, poly{"x^2+x+1", "2*x+1"}, "+1/x", true},
		{6, 5, poly{"x^3+x", "3*x^2+1"}, "", true},
	}
	for _, tc := range cases {
		integrand := fmt.Sprintf("((-1/x^2)*(%s) + (%d/%d)*(1/x)*(%s))/(%s)^(%d/%d)%s",
			tc.P.p, tc.n-tc.k, tc.n, tc.P.dp, tc.P.p, tc.k, tc.n, tc.extra)
		t.Run(integrand, func(t *testing.T) {
			assertRadicalNormalizationAnswer(t, integrand, tc.mustAnswer)
		})
	}
}

// TestCoprimePowerRadicalStillTooLarge: y^5 = (x^7+x+1)^3 normalizes to w^5 = x^7+x+1, model
// size 35, which the guard still declines. The outcome must stay a decline (or a verified answer
// from another route), never a verdict.
func TestCoprimePowerRadicalStillTooLarge(t *testing.T) {
	integrand := "((-1/x^2)*(x^7+x+1) + (2/5)*(1/x)*(7*x^6+1))/(x^7+x+1)^(3/5)"
	assertRadicalNormalizationAnswer(t, integrand, false)
}
