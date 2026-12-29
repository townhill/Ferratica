package polynomial

import (
	"strings"
	"testing"

	"ferratica/ast"
)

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
		// no note, and so is the Chebyshev answer of 1/(1+4*x^4)^(1/4) (the kernel-substitution certificate,
		// Ferratica-l006o). The exemplars below are still uncertified: a root sum with parameters, a
		// WhittakerM answer, and an arcsin answer the verifier cannot certify.
		{"sqrt(x)*sqrt(x+1)", ""},
		{"1/(sqrt(1+x)*sqrt(1-x))", ""},
		{"exp(x^2)", ""},
		{"1/(1+4*x^4)^(1/4)", ""},
		{"1/(x*(a+b*x^4)^(1/4))", unverifiedPendingReviewNote},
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

// TestAnswerVerifiedAgreesWithNote: AnswerVerified and UnverifiedAnswerNote come from one predicate
// (classifyAnswerCheck), so an answer is verified exactly when a formula is printed and the note is
// empty. Records that let an answer ship unchecked (a sample, a route recomputation, a pending-review
// acceptance) make it pending review whatever its label says.
func TestAnswerVerifiedAgreesWithNote(t *testing.T) {
	success := func(sem IntegrationSemanticStatus, formatted string, ver *VerificationResult) *IntegrationOutcome {
		return &IntegrationOutcome{Status: IntegrationStatusSuccess, Semantics: sem, Formatted: formatted,
			Certificate: &IntegrationCertificate{Verified: ver.Certifies(), Verification: ver}}
	}
	cases := []struct {
		name         string
		outcome      *IntegrationOutcome
		wantVerified bool
		wantNote     string
	}{
		{"nil", nil, false, ""},
		{"proved elementary, verified record", success(IntegrationSemanticProvedElementary, "x^2/2", newVerified("exact")), true, ""},
		{"certified special function", success(IntegrationSemanticCertifiedSpecialFunction, "Si(x)", newVerified("exact")), true, ""},
		{"numeric sample under a proved label", success(IntegrationSemanticProvedElementary, "x^2/2", newNumericallyConsistent("sample")), false, unverifiedPendingReviewNote},
		{"instantiated sample", success(IntegrationSemanticProvedElementary, "x^2/2", newInstantiated("two tuples")), false, unverifiedPendingReviewNote},
		{"route recomputation", success(IntegrationSemanticProvedElementary, "x^2/2", newRouteRecomputation("own route")), false, unverifiedPendingReviewNote},
		{"pending-review record", success(IntegrationSemanticProvedElementary, "x^2/2", pendingReviewRecord("step 4b")), false, unverifiedPendingReviewNote},
		{"pending-review label", &IntegrationOutcome{Status: IntegrationStatusSuccess, Semantics: IntegrationSemanticElementaryPendingReview, Formatted: "F(x)"}, false, unverifiedPendingReviewNote},
		{"unsupported with formula", &IntegrationOutcome{Status: IntegrationStatusUnsupported, Semantics: IntegrationSemanticUnsupported, Formatted: "arcsin(x)"}, false, unverifiedGenericNote},
		{"abelian label on a formula", &IntegrationOutcome{Status: IntegrationStatusSuccess, Semantics: IntegrationSemanticCertifiedAbelianIntegral, Formatted: "x"}, false, unverifiedGenericNote},
		{"undecided", &IntegrationOutcome{Status: IntegrationStatusUnsupported, Semantics: IntegrationSemanticUnsupported, Formatted: UndecidedIntegralText}, false, ""},
		{"proved non-elementary", &IntegrationOutcome{Status: IntegrationStatusNonElementary, Semantics: IntegrationSemanticProvedNonElementary, Formatted: "Non-elementary integral"}, false, ""},
		{"certified abelian verdict", &IntegrationOutcome{Status: IntegrationStatusNonElementary, Semantics: IntegrationSemanticCertifiedAbelianIntegral, Formatted: "Non-elementary integral"}, false, ""},
		{"empty text", &IntegrationOutcome{Status: IntegrationStatusSuccess, Semantics: IntegrationSemanticProvedElementary}, false, ""},
	}
	for _, tc := range cases {
		verified, note := AnswerVerified(tc.outcome), UnverifiedAnswerNote(tc.outcome)
		if verified != tc.wantVerified || note != tc.wantNote {
			t.Errorf("%s: verified = %v, note = %q; want %v, %q", tc.name, verified, note, tc.wantVerified, tc.wantNote)
		}
		formula := false
		if tc.outcome != nil {
			text := publicIntegrationText(tc.outcome)
			formula = strings.TrimSpace(text) != "" && !IsNoElementaryAnswerOutput(text)
		}
		if verified != (formula && note == "") {
			t.Errorf("%s: verified = %v disagrees with a printed formula (%v) and the note %q", tc.name, verified, formula, note)
		}
	}
}

func TestOutcomeVerificationVerdict(t *testing.T) {
	cases := []struct {
		name    string
		outcome *IntegrationOutcome
		want    string
		wantOK  bool
	}{
		{"nil outcome", nil, "", false},
		{"no certificate", &IntegrationOutcome{}, "", false},
		{"no record", &IntegrationOutcome{Certificate: &IntegrationCertificate{Verified: true}}, "", false},
		{"verified", &IntegrationOutcome{Certificate: &IntegrationCertificate{Verification: newVerified("exact")}}, "verified", true},
		{"skipped", &IntegrationOutcome{Certificate: &IntegrationCertificate{Verification: newSkipped("not attempted")}}, "skipped", true},
		{"numeric sample", &IntegrationOutcome{Certificate: &IntegrationCertificate{Verification: newNumericallyConsistent("sample")}}, "numerically-consistent", true},
		{"route recomputation", &IntegrationOutcome{Certificate: &IntegrationCertificate{Verification: newRouteRecomputation("own route")}}, "route-recomputation", true},
		{"legacy literal record", &IntegrationOutcome{Certificate: &IntegrationCertificate{Verification: &VerificationResult{Valid: true}}}, "verified", true},
	}
	for _, tc := range cases {
		got, ok := OutcomeVerificationVerdict(tc.outcome)
		if got != tc.want || ok != tc.wantOK {
			t.Errorf("%s: OutcomeVerificationVerdict = (%q, %v), want (%q, %v)", tc.name, got, ok, tc.want, tc.wantOK)
		}
	}
}

// TestIntegrateStringWithRenderModeOutcome: the outcome API returns the text and note of the note API,
// byte for byte, and the outcome they were computed from.
func TestIntegrateStringWithRenderModeOutcome(t *testing.T) {
	cases := []struct {
		expr          string
		wantSemantics IntegrationSemanticStatus
		wantVerified  bool
	}{
		{"x*exp(x)", IntegrationSemanticProvedElementary, true},
		{"x^x", IntegrationSemanticProvedNonElementary, false},
		{"1/(1+4*x^4)^(1/4)", IntegrationSemanticProvedElementary, true},
		{"1/(x*(a+b*x^4)^(1/4))", IntegrationSemanticElementaryPendingReview, false},
	}
	for _, tc := range cases {
		text, note, outcome, err := IntegrateStringWithRenderModeOutcome(tc.expr, "x", AlgebraicLogDisplayExplicit, OutputSyntaxText)
		if err != nil || outcome == nil {
			t.Fatalf("%s: outcome %v, err %v", tc.expr, outcome, err)
		}
		wantText, wantNote, err := IntegrateStringWithRenderModeNote(tc.expr, "x", AlgebraicLogDisplayExplicit, OutputSyntaxText)
		if err != nil {
			t.Fatalf("%s: %v", tc.expr, err)
		}
		if text != wantText || note != wantNote {
			t.Errorf("%s: (%q, %q), want the note API's (%q, %q)", tc.expr, text, note, wantText, wantNote)
		}
		if outcome.Semantics != tc.wantSemantics || AnswerVerified(outcome) != tc.wantVerified {
			t.Errorf("%s: semantics %q, verified %v; want %q, %v", tc.expr, outcome.Semantics, AnswerVerified(outcome), tc.wantSemantics, tc.wantVerified)
		}
	}
	if _, _, outcome, err := IntegrateStringWithRenderModeOutcome("x+", "x", AlgebraicLogDisplayExplicit, OutputSyntaxText); err == nil || outcome != nil {
		t.Errorf("unparsable input: outcome %v, err %v; want no outcome and an error", outcome, err)
	}
}

// TestBuiltinConstantNamesMatchBuildSymbol pins IsBuiltinConstantName to FieldBuilder.buildSymbol:
// every listed name builds as a constant (buildSymbol registers a "const" in VarToExpr: a symbolic
// constant for pi and e, the algebraic constant i^2 = -1 for i), and names that are constants
// elsewhere (the answer evaluator reads Pi, E and EulerGamma case-insensitively) build as ordinary
// symbols.
func TestBuiltinConstantNamesMatchBuildSymbol(t *testing.T) {
	readsAsConstant := func(name string) bool {
		fb := NewFieldBuilder("x")
		if _, err := fb.Build(&ast.Symbol{Name: name}); err != nil {
			t.Fatalf("build %q: %v", name, err)
		}
		for _, info := range fb.VarToExpr {
			if info.FuncName == "const" {
				return true
			}
		}
		return false
	}
	for name := range builtinConstantNames {
		if _, ok := IsBuiltinConstantName(name); !ok {
			t.Errorf("IsBuiltinConstantName(%q) = false", name)
		}
		if !readsAsConstant(name) {
			t.Errorf("buildSymbol reads %q as an ordinary symbol, but IsBuiltinConstantName lists it", name)
		}
	}
	for _, name := range []string{"E", "Pi", "PI", "EulerGamma", "eulergamma", "x1", "sin", "t"} {
		if _, ok := IsBuiltinConstantName(name); ok {
			t.Errorf("IsBuiltinConstantName(%q) = true", name)
		}
		if readsAsConstant(name) {
			t.Errorf("buildSymbol reads %q as a constant; list it in builtinConstantNames", name)
		}
	}
}
