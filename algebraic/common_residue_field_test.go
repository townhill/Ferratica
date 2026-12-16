package algebraic

import (
	"math/big"
	"testing"
	"time"

	"ferratica/polynomial"

	"ferratica/internal/loadbudget"
)

func crfZSqMinus(c int64) *polynomial.PolyOverField {
	one := polynomial.NewRationalConst(big.NewRat(1, 1))
	return polynomial.NewPolyOverFieldMonomial("z", one, 2).
		Sub(polynomial.NewPolyOverFieldConst(polynomial.NewRationalConst(big.NewRat(c, 1))))
}

// TestCommonResidueField_DisjointOrbits: two orbits in independent quadratic fields share no
// ℚ-relation beyond their individual traces. The common field is the compositum Q(√2,√3).
func TestCommonResidueField_DisjointOrbits(t *testing.T) {
	R := crfZSqMinus(2).Mul(crfZSqMinus(3))
	crf, ok, err := BuildCommonResidueField(R, 200, 0)
	if !ok || err != nil {
		t.Fatalf("ok=%v err=%v", ok, err)
	}
	if crf.SF.Dim != 4 || len(crf.Roots) != 4 || len(crf.Factors) != 2 {
		t.Fatalf("dim=%d roots=%d factors=%d, want 4,4,2", crf.SF.Dim, len(crf.Roots), len(crf.Factors))
	}
	// Every residue satisfies its assigned orbit factor exactly in K.
	for k, r := range crf.Roots {
		val, vok := crf.SF.EvalRationalPolyAtRoot(r.OrbitFactor, r.Coords)
		if !vok || !crf.SF.IsZeroVec(val) {
			t.Errorf("residue %d does not satisfy its orbit factor in K", k)
		}
	}
	// No cross-orbit relation r_i = q·r_j between the two orbits (q ∈ {±1,±2,±3}).
	for a := range crf.Roots {
		for b := range crf.Roots {
			if crf.Roots[a].OrbitIndex == crf.Roots[b].OrbitIndex {
				continue
			}
			for _, q := range []int64{1, -1, 2, -2, 3, -3} {
				coeffs := zeroCoeffs(len(crf.Roots))
				coeffs[a] = big.NewRat(1, 1)
				coeffs[b] = big.NewRat(-q, 1)
				if crf.IsZeroResidueForm(coeffs) {
					t.Errorf("unexpected cross-orbit relation r%d = %d·r%d in disjoint fields", a, q, b)
				}
			}
		}
	}
}

// TestCommonResidueField_DependentOrbits is the Schultz phenomenon: residues ℚ-DEPENDENT across
// distinct orbits. (z²−2)(z²−8) has roots ±√2 and ±2√2 with 2√2 = 2·√2, so the common field is
// just Q(√2) (dim 2) and the cross-orbit relation is detected exactly.
func TestCommonResidueField_DependentOrbits(t *testing.T) {
	R := crfZSqMinus(2).Mul(crfZSqMinus(8))
	crf, ok, err := BuildCommonResidueField(R, 200, 0)
	if !ok || err != nil {
		t.Fatalf("ok=%v err=%v", ok, err)
	}
	if crf.SF.Dim != 2 {
		t.Fatalf("common field dim=%d, want 2 (Q(√2))", crf.SF.Dim)
	}
	found := false
	for a := range crf.Roots {
		for b := range crf.Roots {
			if a == b || crf.Roots[a].OrbitIndex == crf.Roots[b].OrbitIndex {
				continue
			}
			coeffs := zeroCoeffs(len(crf.Roots))
			coeffs[a] = big.NewRat(1, 1)
			coeffs[b] = big.NewRat(-2, 1)
			if crf.IsZeroResidueForm(coeffs) {
				found = true
			}
		}
	}
	if !found {
		t.Errorf("expected the cross-orbit dependency 2√2 = 2·√2 to be detected exactly")
	}
}

// TestCommonResidueField_BudgetDecline: a residue polynomial whose splitting field exceeds the
// budget yields a clean typed decline (ok=false, no error), never a guess.
func TestCommonResidueField_BudgetDecline(t *testing.T) {
	one := polynomial.NewRationalConst(big.NewRat(1, 1))
	R := polynomial.NewPolyOverFieldMonomial("z", one, 5).
		Sub(polynomial.NewPolyOverFieldConst(polynomial.NewRationalConst(big.NewRat(7, 1)))) // z^5-7, split deg 20
	crf, ok, err := BuildCommonResidueField(R, 8, 0)
	if err != nil {
		t.Fatalf("budget decline must not error: %v", err)
	}
	if ok || crf != nil {
		t.Fatalf("expected typed budget decline, got ok=%v", ok)
	}
}

// TestCommonResidueField_MixedCorpusBudget documents the feasibility wall: the full common field
// of the mixed 2x3 corpus pieces has ℚ-dimension ~144 (the deg-3 × deg-6 compositum), which the
// tower-factorization construction cannot build in practical time. The wrapper must therefore
// return a fast, typed budget decline (never hang, never guess). Closing these pieces needs a
// faster field construction (primitive-element/resultant) or an alternative — tracked under ymj7.
// mixedCorpusBudgetCases is shared by the subprocess registration below and the test itself so
// parent and child resolve the same case from the same list.
var mixedCorpusBudgetCases = []string{
	"independent mixed 2x3 sum [0 1]",
	"independent mixed 2x3 sum [0 2]",
}

func init() {
	for _, caseName := range mixedCorpusBudgetCases {
		name := caseName
		BLRegisterSubprocCase("common-residue-field/mixed-corpus-budget/"+name, func(t *testing.T) {
			_, _, _, _, _, Rz, _ := mixedPieceSetup(t, name)
			start := time.Now()
			_, ok, err := BuildCommonResidueField(Rz, 100000, 12*time.Second)
			if err != nil {
				t.Fatalf("%s: must not error, got %v", name, err)
			}
			if ok {
				t.Logf("%s: common field BUILT within budget — mixed piece now representable, update plan", name)
			} else {
				t.Logf("%s: typed budget decline in %.1fs (full field ~dim 144 infeasible by tower factoring)", name, time.Since(start).Seconds())
			}
		})
	}
}

func TestCommonResidueField_MixedCorpusBudget(t *testing.T) {
	// Ferratica-2hdo: the previous shape raced the build against time.After in a
	// goroutine that was neither cancelled nor joined, so an expiry left the work running
	// beside every later subtest. BuildCommonResidueField is not interruptible, so the only
	// mechanism that bounds the test AND releases the CPU is process isolation.
	for _, caseName := range mixedCorpusBudgetCases {
		t.Run(caseName, func(t *testing.T) {
			BLRunBounded(t, "common-residue-field/mixed-corpus-budget/"+caseName,
				loadbudget.Scale(40*time.Second))
		})
	}
}

// TestCommonResidueField_MixedCorpusClosed locks in the Phase B′ closure: the mixed 2x3 corpus
// pieces — whose common field has ℚ-dimension 12 — build via the tower-relative construction,
// with all 12 residues (degrees 1+2+3+6) carried as exact coordinate vectors and assigned to their
// orbits. This is the field Phase C's residue lattice consumes.
func TestCommonResidueField_MixedCorpusClosed(t *testing.T) {
	for _, caseName := range []string{
		"independent mixed 2x3 sum [0 1]",
		"independent mixed 2x3 sum [0 2]",
	} {
		t.Run(caseName, func(t *testing.T) {
			_, _, _, _, _, Rz, _ := mixedPieceSetup(t, caseName)
			crf, ok, err := BuildCommonResidueField(Rz, 100000, 120*time.Second)
			if err != nil || !ok || crf == nil {
				t.Fatalf("mixed corpus must now build: ok=%v err=%v", ok, err)
			}
			// 12, not the 288 this test pinned until 2026-10-21. R(z) is a polynomial in z^3, so
			// the sextic orbit's splitting field already holds ω and the quadratic orbit's roots
			// −ω/3, −ω²/3; the unshifted tower adjoined them again (levels 6·2·2·3·2·2) and the
			// "field" of dimension 288 was a product of fields, which the tower field certificate
			// now refutes (polynomial/tower_field_certificate.go). The shifted rebuild gives the
			// true common residue field, Q(ω, ∛ρ_2, ∛ρ_3, ∛ρ_4) of degree 12, over which the
			// combination-divisor tests keep their rank and cross-orbit counts.
			if crf.SF.Dim != 12 {
				t.Errorf("common field dim = %d, want 12", crf.SF.Dim)
			}
			if len(crf.Roots) != 12 {
				t.Errorf("residues = %d, want 12 (deg 1+2+3+6)", len(crf.Roots))
			}
			// Orbit factor degrees must be exactly {1,2,3,6}.
			degCount := map[int]int{}
			for _, f := range crf.Factors {
				degCount[f.Degree()]++
			}
			for _, d := range []int{1, 2, 3, 6} {
				if degCount[d] != 1 {
					t.Errorf("expected exactly one orbit of degree %d, got %d", d, degCount[d])
				}
			}
			// Every residue satisfies its orbit factor exactly in K.
			for k, r := range crf.Roots {
				val, vok := crf.SF.EvalRationalPolyAtRoot(r.OrbitFactor, r.Coords)
				if !vok || !crf.SF.IsZeroVec(val) {
					t.Errorf("residue %d does not satisfy its orbit factor in K", k)
				}
			}
			// Exact relation test is live: a single nonzero residue is not the zero form.
			single := zeroCoeffs(len(crf.Roots))
			single[0] = big.NewRat(1, 1)
			if crf.IsZeroResidueForm(single) {
				t.Errorf("a single residue must be nonzero in K")
			}
		})
	}
}

func zeroCoeffs(n int) []*big.Rat {
	c := make([]*big.Rat, n)
	for i := range c {
		c[i] = new(big.Rat)
	}
	return c
}
