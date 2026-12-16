package polynomial

import (
	"strings"
	"testing"
	"time"
)

// Phase 8A (plan `0n1p.9`): string-level routing/arbitration regressions for the
// algebraic-function-field core, pinning the plan's explicit acceptance criteria:
//
//   - "existing certified special-function routes such as hypergeometric 2F1 are not downgraded
//     by AFF routing" — the AFF core PROVES ∫1/√(x³+1)dx non-elementary, but the ₂F₁ route must
//     keep answering it (the cascade continues after a non-elementary core result);
//   - Trager's elementary quartic example keeps its string-level logarithm;
//   - Davenport's variant reports non-elementary AND carries the core's CERTIFIED reason in the
//     outcome certificate (threaded via IntegrationResult.NonElementaryReason), so the outcome
//     classifier can distinguish the proved verdict from an unsupported miss.

func affArbitrationIntegrate(t *testing.T, expr string) string {
	t.Helper()
	done := make(chan string, 1)
	go func() {
		r, _ := IntegrateString(expr, "x", NoOpTracer{})
		done <- r
	}()
	select {
	case r := <-done:
		return r
	case <-time.After(parallelLoadTimeout(60 * time.Second)):
		t.Fatalf("%s: hung (>60s)", expr)
		return ""
	}
}

// TestAffArbitration_Hypergeometric2F1NotDowngraded: the ₂F₁ answers survive the AFF core's
// proved non-elementary verdicts.
func TestAffArbitration_Hypergeometric2F1NotDowngraded(t *testing.T) {
	for _, expr := range []string{
		"1/sqrt(x^3+1)",
		"1/sqrt(x^3+x)",
	} {
		res := affArbitrationIntegrate(t, expr)
		if !strings.Contains(res, "Hypergeometric2F1") {
			t.Fatalf("%s: the certified 2F1 route must not be downgraded by AFF routing, got %q", expr, res)
		}
	}
}

// TestAffArbitration_Hypergeometric2F1OutcomeCertificate pins the same routing contract at
// the structured IntegrateExpr layer: downstream callers should see a certified
// special-function result, not an unsupported AFF miss or a downgraded non-elementary label.
func TestAffArbitration_Hypergeometric2F1OutcomeCertificate(t *testing.T) {
	outcome, err := IntegrateExpr("1/sqrt(x^3+1)", "x", nil)
	if err != nil {
		t.Fatalf("IntegrateExpr: %v", err)
	}
	if outcome == nil {
		t.Fatal("IntegrateExpr returned nil outcome")
	}
	if outcome.Status != IntegrationStatusSuccess {
		t.Fatalf("status = %q, want %q; outcome=%+v", outcome.Status, IntegrationStatusSuccess, outcome)
	}
	if outcome.Semantics != IntegrationSemanticCertifiedSpecialFunction {
		t.Fatalf("semantics = %q, want %q; outcome=%+v",
			outcome.Semantics, IntegrationSemanticCertifiedSpecialFunction, outcome)
	}
	if !strings.Contains(outcome.Formatted, "Hypergeometric2F1(") {
		t.Fatalf("expected Hypergeometric2F1 output, got %q", outcome.Formatted)
	}
	if outcome.Certificate == nil || outcome.Certificate.Method != "chebyshev-differential-binomial" || !outcome.Certificate.Verified {
		t.Fatalf("expected verified Chebyshev/2F1 certificate, got %#v", outcome.Certificate)
	}
}

// TestAffArbitration_TragerElementaryString: the famous elementary quartic keeps its logarithm
// at the string level (pseudo-elliptic Pell route / AFF infinity-divisor construction).
func TestAffArbitration_TragerElementaryString(t *testing.T) {
	res := affArbitrationIntegrate(t, "x/sqrt(x^4+10*x^2-96*x-71)")
	if !strings.Contains(res, "log(") || !strings.Contains(res, "sqrt(") {
		t.Fatalf("expected the elementary log(...+...sqrt(...)) form, got %q", res)
	}
	if v := VerifyByDifferentiation("x/sqrt(x^4+10*x^2-96*x-71)", res, "x"); v == nil || !v.Valid {
		t.Fatalf("Trager string-level answer failed verification: %q", res)
	}
}

// TestAffArbitration_DavenportCertifiedReason: the non-elementary verdict carries the certified
// reason in the outcome certificate.
func TestAffArbitration_DavenportCertifiedReason(t *testing.T) {
	outcome, err := IntegrateExpr("x/sqrt(x^4+10*x^2-96*x-72)", "x", nil)
	if err != nil {
		t.Fatalf("IntegrateExpr: %v", err)
	}
	if outcome == nil || outcome.Formatted != "Non-elementary integral" {
		t.Fatalf("Davenport's variant must report non-elementary, got %+v", outcome)
	}
	if outcome.Certificate == nil {
		t.Fatalf("missing outcome certificate")
	}
	reason := outcome.Certificate.Reason
	if !strings.Contains(reason, "non-torsion") && !strings.Contains(reason, "certified non-elementary") {
		t.Fatalf("expected the certified infinity-divisor non-torsion reason on the outcome, got %q", reason)
	}
	if outcome.Status != IntegrationStatusNonElementary {
		t.Fatalf("status = %q, want %q (proved, not unsupported)", outcome.Status, IntegrationStatusNonElementary)
	}
}

// TestAffTrace_CertifiedVerdictSections (Phase 8C): the structured trace must carry the AFF
// sections — curve model, integral basis, and the certified verdict with its good-reduction
// witness — for a proved non-elementary outcome.
func TestAffTrace_CertifiedVerdictSections(t *testing.T) {
	outcome, err := IntegrateExpr("x/sqrt(x^4+10*x^2-96*x-72)", "x", nil)
	if err != nil {
		t.Fatalf("IntegrateExpr: %v", err)
	}
	var haveCurve, haveBasis, haveVerdict, haveWitness bool
	for _, e := range outcome.Trace {
		switch e.Title {
		case "Curve model":
			haveCurve = true
		case "Integral basis":
			haveBasis = true
		case "Certified verdict":
			haveVerdict = strings.Contains(e.Description, "non-torsion")
		case "Good-reduction witness":
			haveWitness = strings.Contains(e.Description, "Jac(F_")
		}
	}
	if !haveCurve || !haveBasis || !haveVerdict || !haveWitness {
		t.Fatalf("missing AFF trace sections: curve=%v basis=%v verdict=%v witness=%v",
			haveCurve, haveBasis, haveVerdict, haveWitness)
	}
}

// TestAffTrace_ElementaryCertifiedVerdictSections (Phase 8): elementary AFF outcomes should
// also expose a final certified verdict, not only the intermediate Trager evidence.
func TestAffTrace_ElementaryCertifiedVerdictSections(t *testing.T) {
	outcome, err := IntegrateExpr("sqrt(1+exp(-x))/sinh(x)", "x", nil)
	if err != nil {
		t.Fatalf("IntegrateExpr: %v", err)
	}
	if outcome == nil || outcome.ExactResult == nil || strings.Contains(outcome.Formatted, "Non-elementary") {
		t.Fatalf("expected exact-core elementary output, got %+v", outcome)
	}
	var haveCurve, haveBasis, haveElementary, haveVerdict bool
	for _, e := range outcome.Trace {
		switch e.Title {
		case "Curve model":
			haveCurve = true
		case "Integral basis":
			haveBasis = true
		case "Elementary":
			haveElementary = strings.Contains(e.Description, "exact in the function field")
		case "Certified verdict":
			haveVerdict = strings.Contains(e.Description, "verified elementary primitive")
		}
	}
	if !haveCurve || !haveBasis || !haveElementary || !haveVerdict {
		t.Fatalf("missing elementary AFF trace sections: curve=%v basis=%v elementary=%v verdict=%v",
			haveCurve, haveBasis, haveElementary, haveVerdict)
	}
}
