package algebraic

import (
	"math/big"
	"testing"

	"ferratica/polynomial"
)

// buildUnivariatePOF builds a PolyOverField in z from integer coeffs (index = degree).
func buildUnivariatePOF(c []int64) *polynomial.PolyOverField {
	fmv := polynomial.NewPolyZero()
	for i, ci := range c {
		if ci != 0 {
			fmv = fmv.Add(polynomial.NewPolyConst(big.NewRat(ci, 1)).Mul(polynomial.NewPolyMVTerm("z", i)))
		}
	}
	pof, err := polynomial.PolyMVToPolyOverFieldByVar(fmv, "z")
	if err != nil {
		panic(err)
	}
	return pof
}

// TestResidueOrbitsTracelessFieldDisjoint validates the sound discriminant-coprimality gate.
func TestResidueOrbitsTracelessFieldDisjoint(t *testing.T) {
	// Coprime ramification ⇒ provably disjoint: z^2+1 (ramifies at 2) vs z^2-z+1 (at 3).
	fa := buildUnivariatePOF([]int64{1, 0, 1})  // z^2+1
	fb := buildUnivariatePOF([]int64{1, -1, 1}) // z^2-z+1
	if r, ok := ramifiedPrimeSupersetInt(fa); !ok || r.Cmp(big.NewInt(4)) != 0 {
		t.Errorf("ramSuperset(z^2+1) = %v (want 4)", r)
	}
	if r, ok := ramifiedPrimeSupersetInt(fb); !ok || r.Cmp(big.NewInt(3)) != 0 {
		t.Errorf("ramSuperset(z^2-z+1) = %v (want 3)", r)
	}
	if !residueOrbitsTracelessFieldDisjoint(fa, []*polynomial.PolyOverField{fa, fb}) {
		t.Errorf("z^2+1 should be field-disjoint from z^2-z+1 (coprime ramification 2 vs 3)")
	}
	// Shared ramification ⇒ cannot certify disjoint: z^2+z+1 vs z^2-z+1 (both ramify at 3).
	fc := buildUnivariatePOF([]int64{1, 1, 1}) // z^2+z+1
	if residueOrbitsTracelessFieldDisjoint(fc, []*polynomial.PolyOverField{fc, fb}) {
		t.Errorf("z^2+z+1 and z^2-z+1 both ramify at 3 — must NOT be certified disjoint")
	}
}

// TestMixedPiece01_FieldDisjointDeclined records that the mixed 2x3 [0 1] deg-3 orbit is
// SOUNDLY DECLINED by the ramification gate: its discriminant radical {2,19,29} coincides with
// the deg-6 orbit's, so disjointness is not establishable by ramification and the deeper
// compositum/maximal-order computation is required (no false non-elementary verdict).
func TestMixedPiece01_FieldDisjointDeclined(t *testing.T) {
	_, _, _, _, _, Rz, _ := mixedPieceSetup(t, "independent mixed 2x3 sum [0 1]")
	factors, _ := factorResiduePolynomial(Rz)
	var deg3 *polynomial.PolyOverField
	for _, f := range factors {
		if f.Degree() == 3 {
			deg3 = f
		}
	}
	if deg3 == nil {
		t.Fatal("no deg-3 factor")
	}
	if residueOrbitsTracelessFieldDisjoint(deg3, factors) {
		t.Fatalf("deg-3 orbit must NOT be certified field-disjoint (shared ramification with deg-6); a verdict here would be unjustified")
	}
}
