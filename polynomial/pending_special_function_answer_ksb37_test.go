package polynomial

import (
	"strings"
	"testing"
)

// Ferratica-ksb37: an answer written with a special function that no check confirmed was labelled
// elementary_pending_review, which claims an elementary antiderivative. sqrt(x)+sqrt(x^3+1) has none
// (sqrt(x^3+1) is on a curve of genus 1), and it was answered x*Hypergeometric2F1(-1/2, 1/3, 4/3, -x^3) +
// (2/3)*x*sqrt(x) with that label.

// certifiedByFinalComplexADKsb37 reports an outcome whose route shipped it pending review and whose printed
// answer the final branch-aware complex-AD check then certified: it carries THAT record, never the route's.
func certifiedByFinalComplexADKsb37(o *IntegrationOutcome) bool {
	if o == nil || o.Certificate == nil || !o.Certificate.Verified {
		return false
	}
	v := o.Certificate.Verification
	return v != nil && v.Certifies() && strings.HasPrefix(v.Details, "✓ verified by branch-aware complex AD") &&
		strings.Contains(o.Certificate.Reason, "the route's own record was pending review") &&
		o.Semantics == IntegrationSemanticCertifiedSpecialFunction
}

func pendingOutcomeForKsb37(formatted string) *IntegrationOutcome {
	return &IntegrationOutcome{
		Formatted: formatted,
		Status:    IntegrationStatusSuccess,
		Semantics: IntegrationSemanticElementaryPendingReview,
		Certificate: &IntegrationCertificate{
			Engine:       "test",
			Method:       "test-route",
			Verification: pendingReviewRecord("route theorem text, unchecked"),
		},
	}
}

// TestPendingSpecialFunctionAnswersAreCheckedByComplexAD: a right answer is certified, a wrong one withheld,
// and an elementary or nested one left alone.
func TestPendingSpecialFunctionAnswersAreCheckedByComplexAD(t *testing.T) {
	top := DefaultIntegrateOptions()
	right := []struct{ integrand, answer string }{
		{"exp(-x^2)", "sqrt(pi)/2*erf(x)"},
		{"exp(-4*x^2)", "sqrt(pi)/4*erf(2*x)"},
		{"(1+x^3)^(1/2)", "x*Hypergeometric2F1(-1/2, 1/3, 4/3, -x^3)"},
		{"sqrt(x)+sqrt(x^3+1)", "x*Hypergeometric2F1(-1/2, 1/3, 4/3, -(x^3)) + (2/3)*x*sqrt(x)"},
	}
	for _, tc := range right {
		got := certifyPendingSpecialFunctionAnswer(tc.integrand, "x", top, pendingOutcomeForKsb37(tc.answer))
		if got.Semantics != IntegrationSemanticCertifiedSpecialFunction || !got.Certificate.Verified ||
			got.Status != IntegrationStatusSuccess || got.Formatted != tc.answer {
			t.Errorf("%s -> %s: %s/%s verified=%v %q", tc.integrand, tc.answer, got.Status, got.Semantics,
				got.Certificate.Verified, got.Formatted)
		}
	}
	wrong := []struct{ integrand, answer string }{
		{"exp(-x^2)", "erf(x)"},
		{"(1+x^3)^(1/2)", "x*Hypergeometric2F1(-1/2, 1/3, 4/3, x^3)"},
	}
	for _, tc := range wrong {
		got := certifyPendingSpecialFunctionAnswer(tc.integrand, "x", top, pendingOutcomeForKsb37(tc.answer))
		if got.Status == IntegrationStatusSuccess {
			t.Errorf("%s -> %s is wrong and still shipped: %s/%s %q", tc.integrand, tc.answer, got.Status,
				got.Semantics, got.Formatted)
		}
	}
	// An elementary answer keeps its label, and so does an answer of an inner request.
	if got := certifyPendingSpecialFunctionAnswer("x", "x", top, pendingOutcomeForKsb37("x^2/2")); got.Semantics != IntegrationSemanticElementaryPendingReview {
		t.Errorf("elementary pending answer relabelled %s", got.Semantics)
	}
	nested := *top
	nested.nestedWork = true
	if got := certifyPendingSpecialFunctionAnswer("exp(-x^2)", "x", &nested, pendingOutcomeForKsb37("erf(x)")); got.Status != IntegrationStatusSuccess {
		t.Errorf("an inner request's answer was checked: %s", got.Status)
	}
	if top.routeWork != nil {
		t.Errorf("the check attached a route work to the caller's options")
	}
}

// TestPendingSpecialFunctionLabelClaimsNoElementarity: without a decisive check the label is
// special_function_pending_review, never elementary_pending_review.
func TestPendingSpecialFunctionLabelClaimsNoElementarity(t *testing.T) {
	if got := pendingReviewSemanticsFor("x*Hypergeometric2F1(-1/2, 1/3, 4/3, -x^3)"); got != IntegrationSemanticSpecialFunctionPendingReview {
		t.Errorf("2F1 answer: %s", got)
	}
	if got := pendingReviewSemanticsFor("x*log(x) - x"); got != IntegrationSemanticElementaryPendingReview {
		t.Errorf("elementary answer: %s", got)
	}
	o := &IntegrationOutcome{Semantics: IntegrationSemanticSpecialFunctionPendingReview}
	if !outcomeIsPendingReview(o) || outcomeVerifiedOrPendingReview(&IntegrationOutcome{Semantics: o.Semantics}) {
		t.Errorf("the new label must read as pending review, and accept nothing without a certificate")
	}
	if semanticElementaryRank(IntegrationSemanticSpecialFunctionPendingReview) != semanticElementaryRank(IntegrationSemanticElementaryPendingReview) {
		t.Errorf("both pending labels must combine the same way with component labels")
	}
}

// TestSeparableRadicalSumWithSpecialFunctionIsNotLabelledElementary is the reported row, end to end.
func TestSeparableRadicalSumWithSpecialFunctionIsNotLabelledElementary(t *testing.T) {
	for _, expr := range []string{"sqrt(x)+sqrt(x^3+1)", "x+sqrt(x^3+1)", "1/x+sqrt(x^3+1)"} {
		o, err := IntegrateExpr(expr, "x", nil)
		if err != nil {
			t.Fatalf("%s: %v", expr, err)
		}
		if o.Status != IntegrationStatusSuccess {
			continue // no answer is no label to check
		}
		if !containsNamedSpecialFunction(strings.TrimSpace(o.Formatted)) {
			continue
		}
		switch o.Semantics {
		case IntegrationSemanticCertifiedSpecialFunction:
			if o.Certificate == nil || !o.Certificate.Verified {
				t.Errorf("%s: certified_special_function without a verified certificate", expr)
			}
		case IntegrationSemanticSpecialFunctionPendingReview:
		default:
			t.Errorf("%s: %s for a special-function answer %q", expr, o.Semantics, o.Formatted)
		}
		t.Logf("%s: %s %q", expr, o.Semantics, o.Formatted)
	}
}
