package algebraic

import (
	"testing"

	"ferratica/polynomial"
)

// The AFF core distinguishes a proved non-elementary differential from the
// stronger certified Abelian-integral outcome. That distinction must survive
// conversion to the public polynomial integration result.
func TestAFFCompletion_PreservesCertifiedAbelianSemantics(t *testing.T) {
	yInv, _, _, basis, D := pureKindFixture(t)
	result, err := IntegrateWithField(yInv, basis, D, nil)
	if err != nil {
		t.Fatalf("IntegrateWithField: %v", err)
	}
	if result == nil || result.Certificate == nil || result.Certificate.AbelianClassification == nil {
		t.Fatalf("missing certified Abelian classification: %+v", result)
	}
	if !result.Certificate.AbelianClassification.ReconstructionVerified {
		t.Fatal("Abelian classification was not exactly reconstructed")
	}

	converted, err := algebraicResultToPolynomial(result, "y")
	if err != nil {
		t.Fatalf("algebraicResultToPolynomial: %v", err)
	}
	if converted.NonElementarySemantics != polynomial.IntegrationSemanticCertifiedAbelianIntegral {
		t.Fatalf("semantics = %q, want %q",
			converted.NonElementarySemantics,
			polynomial.IntegrationSemanticCertifiedAbelianIntegral)
	}
}

func TestAFFCompletion_UnverifiedAbelianMetadataCannotUpgradeOutcome(t *testing.T) {
	yInv, _, _, basis, D := pureKindFixture(t)
	result, err := IntegrateWithField(yInv, basis, D, nil)
	if err != nil {
		t.Fatalf("IntegrateWithField: %v", err)
	}
	if result == nil || result.Certificate == nil || result.Certificate.AbelianClassification == nil {
		t.Fatalf("missing classification fixture: %+v", result)
	}

	result.Certificate.AbelianClassification.ReconstructionVerified = false
	converted, err := algebraicResultToPolynomial(result, "y")
	if err != nil {
		t.Fatalf("algebraicResultToPolynomial: %v", err)
	}
	if converted.NonElementarySemantics != polynomial.IntegrationSemanticProvedNonElementary {
		t.Fatalf("unverified classification upgraded semantics to %q", converted.NonElementarySemantics)
	}
}
