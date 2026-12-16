package polynomial

import "testing"

func TestAFFCompletion_PublicOutcomePreservesCertifiedAbelianSemantics(t *testing.T) {
	outcome := &IntegrationOutcome{
		Status: IntegrationStatusNonElementary,
		ExactResult: &IntegrationResult{
			IsElementary:           false,
			NonElementaryReason:    "verified first-kind obstruction",
			NonElementarySemantics: IntegrationSemanticCertifiedAbelianIntegral,
		},
	}
	if got := classifyIntegrationOutcomeSemantics(outcome); got != IntegrationSemanticCertifiedAbelianIntegral {
		t.Fatalf("semantics = %q, want %q", got, IntegrationSemanticCertifiedAbelianIntegral)
	}
}

func TestAFFCompletion_AdditiveCombinationPreservesAbelianWithElementaryPart(t *testing.T) {
	elementary := &IntegrationResult{IsElementary: true}
	abelian := &IntegrationResult{
		IsElementary:           false,
		NonElementaryReason:    "verified first-kind obstruction",
		NonElementarySemantics: IntegrationSemanticCertifiedAbelianIntegral,
	}
	combined := combineIntegrationResults(elementary, abelian)
	if combined == nil || combined.NonElementarySemantics != IntegrationSemanticCertifiedAbelianIntegral {
		t.Fatalf("combined semantics = %q, want %q", combined.NonElementarySemantics, IntegrationSemanticCertifiedAbelianIntegral)
	}
}

func TestAFFCompletion_MixedCertificateClassesDoNotOverstateClassification(t *testing.T) {
	proved := &IntegrationResult{
		IsElementary:           false,
		NonElementaryReason:    "verified non-torsion divisor",
		NonElementarySemantics: IntegrationSemanticProvedNonElementary,
	}
	abelian := &IntegrationResult{
		IsElementary:           false,
		NonElementaryReason:    "verified first-kind obstruction",
		NonElementarySemantics: IntegrationSemanticCertifiedAbelianIntegral,
	}
	combined := combineIntegrationResults(proved, abelian)
	if combined == nil || combined.NonElementarySemantics != IntegrationSemanticProvedNonElementary {
		t.Fatalf("combined semantics = %q, want conservative %q", combined.NonElementarySemantics, IntegrationSemanticProvedNonElementary)
	}
}
