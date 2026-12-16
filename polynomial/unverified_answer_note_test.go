package polynomial

import "testing"

func TestUnverifiedAnswerNoteSyntheticOutcomes(t *testing.T) {
	cases := []struct {
		name    string
		outcome *IntegrationOutcome
		want    string
	}{
		{"nil", nil, ""},
		{"proved elementary", &IntegrationOutcome{Status: IntegrationStatusSuccess, Semantics: IntegrationSemanticProvedElementary, Formatted: "x"}, ""},
		{"certified special function", &IntegrationOutcome{Status: IntegrationStatusSuccess, Semantics: IntegrationSemanticCertifiedSpecialFunction, Formatted: "Si(x)"}, ""},
		{"pending review", &IntegrationOutcome{Status: IntegrationStatusSuccess, Semantics: IntegrationSemanticElementaryPendingReview, Formatted: "F(x)"}, unverifiedPendingReviewNote},
		{"unsupported with formula", &IntegrationOutcome{Status: IntegrationStatusUnsupported, Semantics: IntegrationSemanticUnsupported, Formatted: "arcsin(x)"}, unverifiedGenericNote},
		{"unsupported undecided text", &IntegrationOutcome{Status: IntegrationStatusUnsupported, Semantics: IntegrationSemanticUnsupported, Formatted: UndecidedIntegralText}, ""},
		{"unsupported sentinel", &IntegrationOutcome{Status: IntegrationStatusUnsupported, Semantics: IntegrationSemanticUnsupported, Formatted: "Non-elementary integral"}, ""},
		{"proved non-elementary", &IntegrationOutcome{Status: IntegrationStatusNonElementary, Semantics: IntegrationSemanticProvedNonElementary, Formatted: "Non-elementary integral"}, ""},
		{"partial sentinel", &IntegrationOutcome{Status: IntegrationStatusPartial, Semantics: IntegrationSemanticPartialResidual, Formatted: "Non-elementary integral"}, ""},
		{"timeout with formula", &IntegrationOutcome{Status: IntegrationStatusTimeout, Semantics: IntegrationSemanticUnsupported, Formatted: "x^2"}, unverifiedGenericNote},
	}
	for _, tc := range cases {
		if got := UnverifiedAnswerNote(tc.outcome); got != tc.want {
			t.Errorf("%s: note = %q, want %q", tc.name, got, tc.want)
		}
	}
}

func TestUnverifiedAnswerNoteEndToEnd(t *testing.T) {
	cases := []struct {
		expr string
		want string
	}{
		{"x*exp(x)", ""},
		// Ferratica-x6img: sqrt(x)*sqrt(x+1), 1/(sqrt(1+x)*sqrt(1-x)) and exp(x^2) are now certified
		// (the exact field certificate and the exact Kummer M rule), so they carry
		// no note. The exemplars below are still uncertified: a fourth root with a separate square root, a WhittakerM answer, and
		// an arcsin answer the verifier cannot certify.
		{"sqrt(x)*sqrt(x+1)", ""},
		{"1/(sqrt(1+x)*sqrt(1-x))", ""},
		{"exp(x^2)", ""},
		{"1/(1+4*x^4)^(1/4)", unverifiedPendingReviewNote},
		{"exp(x^3)", unverifiedPendingReviewNote}, // observed: WhittakerM answer, pending review
		{"1/(sqrt(1+x)*sqrt(3-x))", unverifiedGenericNote},
	}
	for _, tc := range cases {
		text, note, err := IntegrateStringWithRenderModeNote(tc.expr, "x", AlgebraicLogDisplayExplicit, OutputSyntaxText)
		if err != nil {
			t.Fatalf("%s: %v", tc.expr, err)
		}
		plain, err := IntegrateStringWithRenderMode(tc.expr, "x", AlgebraicLogDisplayExplicit, OutputSyntaxText)
		if err != nil {
			t.Fatalf("%s: %v", tc.expr, err)
		}
		if text != plain {
			t.Errorf("%s: note variant text %q differs from plain %q", tc.expr, text, plain)
		}
		if note != tc.want {
			t.Errorf("%s (%q): note = %q, want %q", tc.expr, text, note, tc.want)
		}
	}
}
