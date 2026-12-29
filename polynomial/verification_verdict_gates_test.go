package polynomial

import (
	"strings"
	"testing"
)

// Tests of the structured pre-exact candidate gates (Ferratica-m3xp8, round 2).
//
// trySpecial (behind preExactCandidateVerify) and tryStructuredStringFallbackOutcome accept a candidate on
// AcceptsUnskipped, which includes a route recomputation and a pending-review record, but used to
// hard-code Certificate.Verified = true. Verified now follows the record (Certifies) and the
// Semantics label is classified from the record, so a recomputation-only answer ships exactly as
// before, labelled elementary_pending_review with Verified=false.

func stubStructuredCandidate(rec *VerificationResult) (restore func()) {
	prev := verifyStructuredCandidate
	verifyStructuredCandidate = func(string, string, string) *VerificationResult { return rec }
	return func() { verifyStructuredCandidate = prev }
}

func newStructuredCore() *integrationExactCore {
	return &integrationExactCore{Result: &IntegrationResult{}, Builder: NewFieldBuilder("x")}
}

func TestStructuredStringFallbackLabelFollowsTheRecord(t *testing.T) {
	cases := []struct {
		name         string
		rec          *VerificationResult
		wantShip     bool
		wantVerified bool
		wantSem      IntegrationSemanticStatus
	}{
		{"verified", newVerified("ok"), true, true, IntegrationSemanticProvedElementary},
		{"route recomputation only", newRouteRecomputation("route recomputation: x"), true, false, IntegrationSemanticElementaryPendingReview},
		{"pending review", pendingReviewRecord("pending"), true, false, IntegrationSemanticElementaryPendingReview},
		{"skipped declines", newSkipped("skipped: why"), false, false, ""},
		{"inconclusive declines", newInconclusive(nil, "?"), false, false, ""},
		{"refuted declines", newRefuted(nil, "no"), false, false, ""},
		{"nil declines", nil, false, false, ""},
	}
	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			restore := stubStructuredCandidate(tc.rec)
			defer restore()
			outcome, ok := tryStructuredStringFallbackOutcome("2*x", "x", newStructuredCore(), nil, nil, "", "m3xp8-test", "test candidate",
				func() (string, bool) { return "x^2", true })
			if ok != tc.wantShip {
				t.Fatalf("shipped = %v, want %v (outcome %+v)", ok, tc.wantShip, outcome)
			}
			if !ok {
				return
			}
			if outcome.Status != IntegrationStatusSuccess {
				t.Errorf("Status = %v, want success: coverage is unchanged", outcome.Status)
			}
			if outcome.Certificate == nil || outcome.Certificate.Verified != tc.wantVerified {
				t.Errorf("Certificate.Verified = %v, want %v", outcome.Certificate != nil && outcome.Certificate.Verified, tc.wantVerified)
			}
			if outcome.Semantics != tc.wantSem {
				t.Errorf("Semantics = %v, want %v", outcome.Semantics, tc.wantSem)
			}
			if outcome.Certificate.Verification != tc.rec {
				t.Errorf("the certificate must carry the record that accepted the candidate")
			}
		})
	}
}

// trySpecial end to end: the slater-1f1-quadratic-exp route accepts exp(x^2) through
// preExactCandidateVerify. The real verifier now CERTIFIES exp(x^2) and x*exp(x^3) exactly (their answers
// are M(a,a+1,w), verifyKummerMByDerivativeRule, Ferratica-x6img) and still ships
// 2*exp(3*x^2+2*x+5) labelled pending review (its answer carries a constant exp factor the exact check
// declines, so its only evidence is a finite-difference sample, Ferratica-x3lna); a
// recomputation-only record ships the same text with the pending-review label; a refutation or a skip
// declines the route.
func TestTrySpecialLabelFollowsTheRecord(t *testing.T) {
	integrands := []struct {
		expr, method string
		certified    bool // the real verifier decides it exactly (x6img)
	}{
		{"exp(x^2)", "slater-1f1-quadratic-exp", true},
		{"x*exp(x^3)", "slater-1f1-monomial-exp-power", true},
		{"2*exp(3*x^2+2*x+5)", "slater-1f1-quadratic-exp", false},
	}
	run := func(t *testing.T, expr string) *IntegrationOutcome {
		t.Helper()
		o, err := IntegrateExpr(expr, "x", &IntegrateOptions{Verify: true, AllowSplit: true, AllowHeuristics: true})
		if err != nil || o == nil || o.Certificate == nil {
			t.Fatalf("%s: outcome %v err %v", expr, o, err)
		}
		return o
	}
	for _, in := range integrands {
		t.Run(in.expr, func(t *testing.T) {
			// Control: the real verifier ships the answer, and the label is the honest one. The field
			// comparison cannot build a 1F1, so what "real differentiation" has here is a real-axis
			// finite-difference agreement, a sample (Ferratica-x3lna), and the route-recomputation
			// hook labels the rest (Ferratica-m3xp8): the answer ships, the record is not refuted
			// and does not certify, and the outcome is pending review, not certified_special_function
			// (Ferratica-b6rkh: label a numeric-only agreement inconclusive). A wrong route text
			// would be refuted by the same finite difference and the route would decline, failing the
			// method and Status checks below.
			real := run(t, in.expr)
			if real.Certificate.Method != in.method || real.Status != IntegrationStatusSuccess {
				t.Fatalf("control: the route must ship %s, got %s status %v", in.method, real.Certificate.Method, real.Status)
			}
			if in.certified {
				// Ferratica-x6img: the exact Kummer M derivative rule decides it.
				if v := real.Certificate.Verification; v == nil || !v.Certifies() || !real.Certificate.Verified ||
					real.Semantics != IntegrationSemanticCertifiedSpecialFunction ||
					!strings.HasPrefix(v.Details, "✓ verified exactly: D(M(a,a+1,w))") {
					t.Fatalf("control: want %s certified by the Kummer M rule; got verified=%v sem=%v record=%+v",
						in.method, real.Certificate.Verified, real.Semantics, v)
				}
			} else if v := real.Certificate.Verification; !certifiedByFinalComplexADKsb37(real) && (v == nil || v.Refuted() ||
				!v.AcceptsUnskipped() || v.Certifies() || real.Certificate.Verified ||
				real.Semantics != IntegrationSemanticSpecialFunctionPendingReview) {
				// The route's own record never certifies; the final complex-AD check of the printed special-function
				// answer may (Ferratica-ksb37), and the label then says so.
				t.Fatalf("control: want %s shipped pending review, not refuted, not certified; got verified=%v sem=%v record=%+v",
					in.method, real.Certificate.Verified, real.Semantics, v)
			}
			for _, rec := range []*VerificationResult{
				newRouteRecomputation("route recomputation: stub"),
				pendingReviewRecord("pending review: stub"),
			} {
				restore := stubStructuredCandidate(rec)
				o := run(t, in.expr)
				restore()
				if o.Certificate.Method != in.method {
					t.Fatalf("%v record: the route must still ship the answer (coverage unchanged), got method %s", rec.Kind(), o.Certificate.Method)
				}
				if o.Formatted != real.Formatted {
					t.Errorf("%v record: the printed answer must not change: %q vs %q", rec.Kind(), o.Formatted, real.Formatted)
				}
				if o.Status != IntegrationStatusSuccess {
					t.Errorf("%v record: Status = %v, want success", rec.Kind(), o.Status)
				}
				if certifiedByFinalComplexADKsb37(o) {
					continue // certified by the final complex-AD check of the printed answer, not by the stub
				}
				if o.Certificate.Verified {
					t.Errorf("%v record: an answer carried only by a %v record must not be labelled verified", rec.Kind(), rec.Kind())
				}
				if o.Semantics != IntegrationSemanticSpecialFunctionPendingReview {
					t.Errorf("%v record: Semantics = %v, want %v", rec.Kind(), o.Semantics, IntegrationSemanticSpecialFunctionPendingReview)
				}
			}
			for _, rec := range []*VerificationResult{newRefuted(nil, "no"), newSkipped("skipped: why")} {
				restore := stubStructuredCandidate(rec)
				o := run(t, in.expr)
				restore()
				if o.Certificate.Method == in.method && o.Certificate.Engine == "service-preexact-candidate" {
					t.Errorf("%v record: the route must decline, got %s", rec.Kind(), o.Certificate.Method)
				}
			}
		})
	}
}

// The hypergeometric complex-AD gates accept only a certificate, so the Verified literal they used to
// carry was already sound; pin that a skipped or refuted complex-AD record is not accepted.
func TestHypergeometricGatesAcceptOnlyACertificate(t *testing.T) {
	for _, rec := range []*VerificationResult{newSkipped("skipped: why"), newRefuted(nil, "no"), newInconclusive(nil, "?"), newRouteRecomputation("r"), pendingReviewRecord("p")} {
		if rec.Certifies() {
			t.Errorf("%v must not certify", rec.Kind())
		}
	}
	if !newVerified("ok").Certifies() {
		t.Fatal("a verified record certifies")
	}
	// Two binomials with a symbolic parameter: the AppellF1 fallback certifies by complex AD.
	o, err := IntegrateExpr("1/((1+x^3)^(1/3)*(2+x^3))", "x", &IntegrateOptions{Verify: true, AllowSplit: true, AllowHeuristics: true})
	if err != nil || o == nil || o.Certificate == nil {
		t.Skipf("no outcome for the AppellF1 control: %v", err)
	}
	if strings.Contains(o.Formatted, "AppellF1") && !o.Certificate.Verification.Certifies() {
		t.Errorf("an AppellF1 answer must carry a certifying record, got %+v", o.Certificate.Verification)
	}
}

// The Slater monomial exp-power route printed x^(m+1)/(m+1) with a bare fractional divisor:
// x^(1/2)/1/2 reads (x^(1/2)/1)/2, a factor 4 off 2*x^(1/2). The route shipped that for exp(x)/sqrt(x),
// labelled verified, because its derivative-theorem verifier only compared the candidate with the
// route's own text. Real differentiation refutes the old text; the route now prints the divisor in
// parentheses and real differentiation accepts its answers (Ferratica-m3xp8). Those answers were
// a numeric agreement, not a certificate, because the field comparison cannot build a 1F1
// (Ferratica-x3lna); Ferratica-x6img added the exact Kummer M verifier (DLMF
// 13.2.2/13.3.17/13.6.1), so they are now ACCEPTED and CERTIFIED.
func TestSlaterMonomialExpPowerRouteTextIsCorrect(t *testing.T) {
	// The old, wrong text is refuted by real differentiation, not "verified" by the route comparison.
	old := VerifyByDifferentiation("exp(x)/sqrt(x)", "(x^(1/2)/1/2)*Hypergeometric1F1(1/2,3/2,x)", "x")
	if old.Kind() != VerdictRefuted {
		t.Fatalf("the unparenthesised text is wrong by a factor 4 and must be refuted, got %+v", old)
	}
	// The family: fractional and negative m+1, several exponents n and rates.
	integrands := []string{
		"exp(x)/sqrt(x)",
		"x^(-1/3)*exp(2*x)",
		"x^(-1/2)*exp(x^2)",
		"x^(1/2)*exp(x^2)",
		"x^(1/3)*exp(3*x)",
		"x^(-2/3)*exp(x)",
		"x^(1/4)*exp(x^3)",
		"x^(3/2)*exp(5*x)",
		"x^(-3/2)*exp(x)",
	}
	checked := 0
	for _, in := range integrands {
		t.Run(in, func(t *testing.T) {
			text, ok := tryIntegrateMonomialExpPowerHypergeometric1F1(normalizeIntegrationServiceAST(mustParseExpr(t, in), "x"), "x")
			if !ok {
				t.Skipf("route declines %s", in)
			}
			checked++
			if strings.Contains(text, "/1/") || strings.Contains(text, "/-") {
				t.Errorf("%s: the divisor of the route text must be parenthesised, got %q", in, text)
			}
			// Real differentiation cannot build a 1F1 in the field, but the Kummer M exact verifier
			// (Ferratica-x6img) checks C*x^(m+1)/(m+1)*M(a,a+1,w) in closed form via
			// z*M'(a,a+1,z) = a*(e^z - M(a,a+1,z)): accepted, not refuted, and CERTIFIED. (Before x6img
			// this was only a sampled agreement: Ferratica-x3lna, -b6rkh.) The refutation of the
			// old text above keeps this check strong: a wrong route text would be Refuted here.
			got := VerifyByDifferentiation(in, text, "x")
			if got.Refuted() || !got.AcceptsUnskipped() {
				t.Errorf("%s: route text %q must be accepted and not refuted, got %+v", in, text, got)
			}
			if !got.Certifies() || !strings.HasPrefix(got.Details, "✓ verified exactly: D(M(a,a+1,w))") {
				t.Errorf("%s: route text %q must be certified by the Kummer M rule, got %+v", in, text, got)
			}
			if !verifyAntiderivativeNumeric(in, text, "x", nil) {
				t.Errorf("%s: route text %q fails the numeric derivative check", in, text)
			}
		})
	}
	if checked < 6 {
		t.Fatalf("only %d of %d family members reached the route", checked, len(integrands))
	}
	// End to end: the shipped answer for the reported integrand is the correct 2*sqrt(x)*1F1.
	out, err := IntegrateString("exp(x)/sqrt(x)", "x")
	if err != nil {
		t.Fatal(err)
	}
	if got := VerifyByDifferentiation("exp(x)/sqrt(x)", out, "x"); got.Refuted() || !got.AcceptsUnskipped() || !got.Certifies() ||
		!strings.HasPrefix(got.Details, "✓ verified exactly: D(M(a,a+1,w))") {
		t.Errorf("IntegrateString(exp(x)/sqrt(x)) = %q must be accepted and certified by the Kummer M rule (Ferratica-x6img): %+v", out, got)
	}
}
