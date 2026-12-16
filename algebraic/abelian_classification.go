package algebraic

import (
	"fmt"
	"math/big"
)

// Phase 6C: certified Abelian-integral classification.
//
// When the first/second-kind obstruction PROVES a reduced differential non-elementary, the same
// exact decomposition identifies WHAT the integral is: with a certified residue-correct log part
// T and ω = h − Σ dlog(T) = c·ω₁ + Σᵢ bᵢ·w2ᵢ + D(E),
//
//	∫ f = RationalPart + Σ c_T·log(v_T) + E + c·∫ω₁ + Σᵢ bᵢ·∫w2ᵢ,
//
// i.e. an elementary part plus an exact constant combination of the curve's first- and
// second-kind Abelian integrals (for genus 1: elliptic integrals of the first and second kind
// on E: Y² = X³ + curveB). This artifact is the plan's `certified_abelian_integral` outcome: a
// structural identification, not a decline — every coefficient is exact and the underlying
// obstruction identity is coefficient-wise verified.
type AbelianIntegralClassification struct {
	Kind                    string // "elliptic_genus_1"
	Genus                   int
	CurveModel              string // the Weierstrass model the classes live on
	FirstKindCoefficient    *big.Rat
	SecondKindCoefficients  []*big.Rat
	FirstKindDifferential   *AlgebraicFunction   // ω₁ (differential coefficient function)
	SecondKindDifferentials []*AlgebraicFunction // the selected class representatives w2ᵢ
	ExactPart               *AlgebraicFunction   // E: the elementary algebraic part of ∫ω
	Obstruction             *FirstSecondKindObstructionCertificate
	ReconstructionVerified  bool // inherited from the obstruction's exact identity check
	Description             string
}

// buildAbelianIntegralClassification packages a verified obstruction certificate into the typed
// Abelian-integral classification. ok=false when the certificate is missing data (older or
// partial certificates), never a guess.
func buildAbelianIntegralClassification(
	obstruction *FirstSecondKindObstructionCertificate,
	basis *IntegralBasis,
) (*AbelianIntegralClassification, bool) {
	if obstruction == nil || !obstruction.IdentityVerified || !obstruction.IndependenceVerified ||
		basis == nil || basis.Extension == nil {
		return nil, false
	}
	if (obstruction.Genus != 1 && obstruction.Genus != 2) || obstruction.FirstKindDifferential == nil ||
		len(obstruction.ClassRepresentatives) != len(obstruction.SecondKindCoefficients) {
		return nil, false
	}
	M, okM := extensionRadicand(basis.Extension)
	if !okM {
		return nil, false
	}
	kind := "elliptic_genus_1"
	if obstruction.Genus == 2 {
		kind = "hyperelliptic_genus_2"
		if basis.Extension.MinimalPoly.Degree() != 2 {
			return nil, false
		}
	}
	var curve string
	switch basis.Extension.MinimalPoly.Degree() {
	case 2:
		// Already a hyperelliptic Weierstrass-form curve.
		curve = fmt.Sprintf("%s^2 = %s", basis.Extension.ExtVar, M.String())
	case 3:
		model, okModel := buildGenus1WeierstrassModel(M, basis.Extension.BaseVar)
		if !okModel || model.kind != g1ModelDirect || model.curveB == nil {
			return nil, false
		}
		curve = fmt.Sprintf("Y^2 = X^3 + (%s)  [X=%s, Y=%s+(%s)]",
			model.curveB.RatString(), basis.Extension.ExtVar, basis.Extension.BaseVar, model.shift.RatString())
	default:
		return nil, false
	}
	return &AbelianIntegralClassification{
		Kind:                    kind,
		Genus:                   obstruction.Genus,
		CurveModel:              curve,
		FirstKindCoefficient:    obstruction.FirstKindCoefficient,
		SecondKindCoefficients:  obstruction.SecondKindCoefficients,
		FirstKindDifferential:   obstruction.FirstKindDifferential,
		SecondKindDifferentials: obstruction.ClassRepresentatives,
		ExactPart:               obstruction.ExactWitness,
		Obstruction:             obstruction,
		ReconstructionVerified:  true,
		Description: fmt.Sprintf(
			"certified_abelian_integral: the non-elementary remainder is exactly %s·∫ω₁ + Σ bᵢ·∫w2ᵢ + E on %s — elliptic integrals of the first/second kind with exact rational coefficients (obstruction identity verified coefficient-wise)",
			ratDisplay(obstruction.FirstKindCoefficient), curve),
	}, true
}

func ratDisplay(r *big.Rat) string {
	if r == nil {
		return "0"
	}
	return r.RatString()
}
