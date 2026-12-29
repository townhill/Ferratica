package polynomial

// A partial outcome whose remainder carries the core's certified non-elementarity reason is a proof
// about the whole integrand (f = D(g) + w, w proved non-elementary), and its Semantics says so:
// proved_non_elementary, not partial_residual. It was already printed "Non-elementary integral"
// (publicIntegrationText), so the label and the text now agree. A partial outcome WITHOUT a certified
// reason stays partial_residual and prints the undecided text: declining is not a proof.

import (
	"strings"
	"testing"
)

func TestCertifiedPartialOutcomeIsProvedNonElementary(t *testing.T) {
	partial := func(reason string) *IntegrationOutcome {
		return &IntegrationOutcome{
			Formatted: nonElementaryIntegralSentinel,
			ExactResult: &IntegrationResult{
				RationalPartNum:     NewPolyOverFieldConst(rationalOne),
				RationalPartDen:     NewPolyOverFieldConst(rationalOne),
				NonElementaryPart:   NewRationalFunc(polyOne, polyOne),
				NonElementaryReason: reason,
			},
		}
	}
	for _, tc := range []struct {
		name, reason string
		want         IntegrationSemanticStatus
		text         string
	}{
		{"certified", "certified non-elementary (first/second-kind obstruction)", IntegrationSemanticProvedNonElementary, nonElementaryIntegralSentinel},
		{"no reason", "", IntegrationSemanticPartialResidual, UndecidedIntegralText},
		{"blank reason", "  ", IntegrationSemanticPartialResidual, UndecidedIntegralText},
	} {
		o := partial(tc.reason)
		if got := classifyIntegrationOutcome(o); got != IntegrationStatusPartial {
			t.Fatalf("%s: status %q, want partial", tc.name, got)
		}
		o.Semantics = classifyIntegrationOutcomeSemantics(o)
		if o.Semantics != tc.want {
			t.Errorf("%s: semantics %q, want %q", tc.name, o.Semantics, tc.want)
		}
		if got := publicIntegrationText(o); got != tc.text {
			t.Errorf("%s: public text %q, want %q", tc.name, got, tc.text)
		}
		if got := partialOutcomeCarriesCertifiedReason(o); got != (tc.want == IntegrationSemanticProvedNonElementary) {
			t.Errorf("%s: partialOutcomeCarriesCertifiedReason = %v", tc.name, got)
		}
		// Routing is unchanged: the route-level predicate still requires status non_elementary.
		if outcomeProvesNonElementary(o) {
			t.Errorf("%s: outcomeProvesNonElementary is true for a partial outcome", tc.name)
		}
	}
}

// End to end: the reported integrand and variations. Each has an elementary part and a remainder the
// algebraic core certifies, so Status is partial and Semantics is the proof; the uncertified control
// keeps partial_residual and the undecided text. log(x^2)/2 is log(x) for x > 0 only, and (x^x)' =
// x^x*(log(x) + 1), so the control has no verdict that holds for every x.
func TestCertifiedPartialOutcomeEndToEnd(t *testing.T) {
	for _, tc := range []struct {
		integrand string
		semantics IntegrationSemanticStatus
		text      string
	}{
		{"RootOf(y^2-x^3-1,y)", IntegrationSemanticProvedNonElementary, nonElementaryIntegralSentinel},
		{"x*RootOf(y^2-x^3-1,y)", IntegrationSemanticProvedNonElementary, nonElementaryIntegralSentinel},
		{"(1+x+x^4)^(1/3)", IntegrationSemanticProvedNonElementary, nonElementaryIntegralSentinel},
		{"x^x*(log(x^2)/2+1)+log(x)", IntegrationSemanticPartialResidual, UndecidedIntegralText},
	} {
		text, _, outcome, err := IntegrateStringWithRenderModeOutcome(tc.integrand, "x", AlgebraicLogDisplayMode(""), OutputSyntaxText)
		if err != nil || outcome == nil {
			t.Fatalf("%s: %v", tc.integrand, err)
		}
		if outcome.Status != IntegrationStatusPartial {
			t.Errorf("%s: status %q, want partial", tc.integrand, outcome.Status)
		}
		if outcome.Semantics != tc.semantics || text != tc.text {
			t.Errorf("%s: semantics %q, text %q; want %q, %q", tc.integrand, outcome.Semantics, text, tc.semantics, tc.text)
		}
		if tc.semantics == IntegrationSemanticProvedNonElementary &&
			(outcome.ExactResult == nil || !strings.Contains(outcome.ExactResult.NonElementaryReason, "certified non-elementary")) {
			t.Errorf("%s: proved_non_elementary without a certified reason", tc.integrand)
		}
	}
}

// --steps: the derivation run does not make the algebraic core's proof, so its own verdict is "not
// decided"; the report says that the printed verdict is a proof and quotes the certificate, instead
// of "this is not a proof" above "Non-elementary integral".
func TestStepsReportNamesTheShippedProof(t *testing.T) {
	rep, err := IntegrateSteps("RootOf(y^2-x^3-1,y)", "x", AlgebraicLogDisplayMode(""))
	if err != nil || rep == nil {
		t.Fatalf("IntegrateSteps: %v", err)
	}
	text := RenderStepsText(rep)
	if !strings.Contains(text, "RECONCILE") || !strings.Contains(text, "the printed verdict is a proof") ||
		!strings.Contains(text, "Certificate: certified non-elementary") {
		t.Errorf("the report does not name the shipped proof:\n%s", tail(text, 1200))
	}
	if !strings.Contains(text, "VERDICT    Proved not elementary, by the certificate under RECONCILE") {
		t.Errorf("VERDICT does not point at the certificate:\n%s", tail(text, 600))
	}
	// Control: an undecided integral keeps the plain "Not decided" verdict.
	rep, err = IntegrateSteps("x^x*(log(x^2)/2+1)+log(x)", "x", AlgebraicLogDisplayMode(""))
	if err != nil || rep == nil {
		t.Fatalf("IntegrateSteps control: %v", err)
	}
	text = RenderStepsText(rep)
	if strings.Contains(text, "the printed verdict is a proof") || strings.Contains(text, "by the certificate under RECONCILE") {
		t.Errorf("an undecided integral is reported as proved:\n%s", tail(text, 600))
	}
}

func tail(s string, n int) string {
	if len(s) <= n {
		return s
	}
	return s[len(s)-n:]
}
