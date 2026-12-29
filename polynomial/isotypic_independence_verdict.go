package polynomial

import "strings"

// Verdicts of the isotypic splits over K(x) (Ferratica-5rze).
//
// integrate_sqrt_compositum_isotypic.go and integrate_radical_compositum_isotypic.go split an integrand
// in G = K(x)(y_1, ..., y_k), y_i^{n_i} = R_i, into terms g_e*y^e and integrate each in its own simple
// radical field (Trager App. A.1, printed p.289). An answer for every term is an answer for the sum. A
// proof for one term is a proof for the sum once [G*C' : F'] = prod n_i, F = K(x) and C' the algebraic
// closure of the constants. That is the Kummer test of integrate_radical_tower_components.go (Lang,
// Algebra, Ch. VI, Thm 8.1, pp.294-295) with no transcendental generator below the radicals. Its
// soundness argument does not use one: G*C'/F' is Galois with group prod mu_{n_i}, the group commutes
// with D, and the projector of the character e takes an elementary integral of f (Liouville) to one of
// g_e*y^e; by a trace from G to the term's field the term is elementary over G iff it is over that field.
//
// A failed test is a decline, never a claim that the radicals depend on each other: the radicands must
// factor over K(x) into a coprime base by exact squarefree decompositions, with no algebraic constants
// in the field and constants covered by the generic proof rule (genericProofCoversBuilderConstants),
// since the multiplicities are those of indeterminate parameters.

// isotypicVerdictByIndependence transfers the certified non-elementary verdict of one term to the whole
// integrand fNum/fDen in field = K(x)(y_1, ..., y_k). where names the term's field for the reason. ok is
// false, a decline, unless the term is certified, the radicals are proved independent over K(x) and the
// generic proof covers the constants of the builder.
func isotypicVerdictByIndependence(fNum, fDen *PolyOverField, field *DifferentialField, term *IntegrationResult, where string) (*IntegrationResult, bool) {
	if term == nil || term.IsElementary || strings.TrimSpace(term.NonElementaryReason) == "" {
		return nil, false
	}
	s := readRadicalSplit(field)
	if s == nil || len(s.lower) != 0 {
		return nil, false
	}
	inIntegrand, inDerivation, ok := residueCriterionBuilderConstants(fNum, fDen, field.DerivOp, field)
	if !ok || !genericProofCoversBuilderConstants(inIntegrand, inDerivation, field) {
		return nil, false
	}
	f, err := polyOverFieldFracToRationalFuncMultivariate(fNum, fDen)
	if err != nil || f == nil || f.IsZero() {
		return nil, false
	}
	return &IntegrationResult{
		RationalPartNum:   NewPolyOverFieldZero(),
		RationalPartDen:   NewPolyOverFieldConst(rationalOne),
		IsElementary:      false,
		NonElementaryPart: f,
		NonElementaryReason: "Trager App. A.1: the radicals are independent over K(x) (Lang, Ch. VI, Thm 8.1), " +
			"so the integral is elementary only if the integral of each term is; the term in " + where +
			" has none: " + term.NonElementaryReason,
	}, true
}
