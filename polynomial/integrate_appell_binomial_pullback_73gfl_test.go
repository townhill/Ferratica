package polynomial

import (
	"strings"
	"testing"
)

// RUBI 1.1.3.3 row 268, int (a+b/x)^p*(c+d/x)^q dx: s = (m+1)/n = -1, so Lemma A at x^n = 0 has the
// excluded ga = s+1 = 0 and the binomial Appell F1 candidate declined; the row was "undecided". The
// pullback w = x^n with the expansion around the base a+b/x answers it in RUBI's own form
// (Ferratica-73gfl).
func TestAppellF1BinomialPullbackRubiRow268(t *testing.T) {
	integrand := "(a+b/x)^p*(c+d/x)^q"
	rubi := "-b*(a+b/x)^(1+p)*(c+d/x)^q*AppellF1(1+p,-q,2,2+p,-d*(a+b/x)/(b*c-a*d),(a+b/x)/a)/(a^2*(1+p)*(b*(c+d/x)/(b*c-a*d))^q)"
	got := requireBinomialPullbackAppellAnswer(t, integrand, []string{"a", "b", "c", "d", "p", "q"}, true)
	if !RubiResultEquivalent(integrand, "x", got, rubi) {
		t.Fatalf("%s: harness comparison with RUBI failed: %s", integrand, got)
	}
	if !strings.Contains(got, "(a + b/x)^(1 + p)") || !strings.Contains(got, "(a + b/x)/a)") || strings.Contains(got, "(-a)") {
		t.Fatalf("%s: answer not in RUBI's form: %s", integrand, got)
	}
}

// The family: every C*x^m*(A1+B1*x^n)^p*(A2+B2*x^n)^q whose s = (m+1)/n is a nonpositive integer,
// for n of either sign, s = 0 and s < 0, symbolic and rational exponents, numeric coefficients.
func TestAppellF1BinomialPullbackVariations(t *testing.T) {
	abcdpq := []string{"a", "b", "c", "d", "p", "q"}
	for _, tc := range []struct {
		integrand string
		params    []string
	}{
		{"(a+b/x)^p*(c+d/x)^q/x", abcdpq},                          // n = -1, s = 0
		{"(a+b*x^2)^p*(c+d*x^2)^q/x", abcdpq},                      // n = 2, s = 0
		{"(a+b*x^2)^p*(c+d*x^2)^q/x^3", abcdpq},                    // n = 2, s = -1
		{"x*(a+b/x^2)^p*(c+d/x^2)^q", abcdpq},                      // n = -2, s = -1
		{"3*(a+b/x^2)^p*(c+d/x^2)^q*x^3", abcdpq},                  // n = -2, s = -2, a constant factor
		{"(a+b/x^3)^p*(c+d/x^3)^q*x^2", abcdpq},                    // n = -3, s = -1
		{"(2+3/x)^p*(5-7/x)^(1/3)", []string{"p"}},                 // numeric coefficients, one rational exponent
		{"(a+b/x)^p/(c+d/x)^2", []string{"a", "b", "c", "d", "p"}}, // an integer exponent on the other base
	} {
		requireBinomialPullbackAppellAnswer(t, tc.integrand, tc.params, false)
		// The candidate itself, whatever route the pipeline took: a certified answer the harness
		// accepts and whose 1% tampering it rejects.
		got, ok := appellF1BinomialPullbackCandidate(mustParseForTest(t, tc.integrand), "x")
		if !ok || !strings.Contains(got, "AppellF1(") {
			t.Fatalf("%s: candidate declined (%q)", tc.integrand, got)
		}
		if !RubiResultEquivalent(tc.integrand, "x", got, "0") || RubiResultEquivalent(tc.integrand, "x", "(101/100)*("+got+")", "0") {
			t.Fatalf("%s: candidate certificate or tamper check failed: %s", tc.integrand, got)
		}
	}
}

// The candidate declines (never a verdict) outside its scope: s not a nonpositive integer belongs to
// Lemma A at x^n = 0, a single base to the 2F1 routes, and two integer exponents to the rational
// integrator.
func TestAppellF1BinomialPullbackDeclines(t *testing.T) {
	for _, integrand := range []string{
		"(a+b*x^2)^p*(c+d*x^2)^q",
		"(a+b/x^2)^p*(c+d/x^2)^q",
		"(a+b/x)^p",
		"(a+b/x)^2*(c+d/x)^3",
	} {
		if got, ok := appellF1BinomialPullbackCandidate(mustParseForTest(t, integrand), "x"); ok {
			t.Fatalf("%s: expected a decline, got %q", integrand, got)
		}
	}
}

// requireBinomialPullbackAppellAnswer integrates through the public pipeline and requires the
// pullback Appell F1 certificate, a harness certificate, and a rejected 1% tampering.
func requireBinomialPullbackAppellAnswer(t *testing.T, integrand string, params []string, requireRoute bool) string {
	t.Helper()
	out, err := IntegrateExpr(integrand, "x", &IntegrateOptions{Params: params, AllowSplit: true, AllowHeuristics: true, Verify: true})
	if err != nil || out == nil {
		t.Fatalf("%s: %v", integrand, err)
	}
	if out.Certificate == nil || !out.Certificate.Verified {
		t.Fatalf("%s: no verified certificate for %q (%+v)", integrand, out.Formatted, out.Certificate)
	}
	// For n > 0 an earlier substitution route (u = x^n) may reach the same expansion first; the
	// route is required only where the caller asks for it.
	if requireRoute && (out.Certificate.Method != "appell-f1-binomial-pullback" || out.Semantics != IntegrationSemanticCertifiedSpecialFunction) {
		t.Fatalf("%s: expected the binomial pullback Appell F1 route, got %q (%+v)", integrand, out.Formatted, out.Certificate)
	}
	t.Logf("%s: method %s", integrand, out.Certificate.Method)
	got := out.Formatted
	if !strings.Contains(got, "AppellF1(") {
		t.Fatalf("%s: no AppellF1 term: %s", integrand, got)
	}
	if !RubiResultEquivalent(integrand, "x", got, "0") {
		t.Fatalf("%s: answer not certified by the harness: %s", integrand, got)
	}
	if RubiResultEquivalent(integrand, "x", "(101/100)*("+got+")", "0") {
		t.Fatalf("%s: harness accepted a 1%% tampering of %s", integrand, got)
	}
	return got
}
