package algebraic

import (
	"math/big"
	"testing"
	"time"
)

// TestResidueLattice_Disjoint: residues ±√2, ±√3 span a 2-dimensional ℚ-space.
func TestResidueLattice_Disjoint(t *testing.T) {
	R := crfZSqMinus(2).Mul(crfZSqMinus(3))
	crf, ok, err := BuildCommonResidueField(R, 200, 0)
	if !ok || err != nil {
		t.Fatalf("build: ok=%v err=%v", ok, err)
	}
	lat, err := crf.ResidueLattice()
	if err != nil {
		t.Fatalf("lattice: %v", err)
	}
	if lat.Rank != 2 {
		t.Errorf("rank = %d, want 2", lat.Rank)
	}
	if len(lat.Coords) != 4 {
		t.Errorf("coords rows = %d, want 4", len(lat.Coords))
	}
}

// TestResidueLattice_Dependent is the Schultz dependent-residue phenomenon: residues ±√2, ±2√2
// span a ONE-dimensional ℚ-space, and after scaling the coordinates are exactly the integers
// {±1, ±2} (the relation 2√2 = 2·√2).
func TestResidueLattice_Dependent(t *testing.T) {
	R := crfZSqMinus(2).Mul(crfZSqMinus(8)) // roots ±√2, ±2√2
	crf, ok, err := BuildCommonResidueField(R, 200, 0)
	if !ok || err != nil {
		t.Fatalf("build: ok=%v err=%v", ok, err)
	}
	lat, err := crf.ResidueLattice()
	if err != nil {
		t.Fatalf("lattice: %v", err)
	}
	if lat.Rank != 1 {
		t.Fatalf("rank = %d, want 1 (Q·√2)", lat.Rank)
	}
	// Regardless of which residue is chosen as the basis, the dependency 2√2 = 2·√2 means the
	// nonzero integer coordinates come in a 1:2 ratio — two distinct absolute values v and 2v.
	absVals := map[int64]bool{}
	for k := range lat.IntCoords {
		a := lat.IntCoords[k][0].Int64()
		if a < 0 {
			a = -a
		}
		if a != 0 {
			absVals[a] = true
		}
	}
	var distinct []int64
	for v := range absVals {
		distinct = append(distinct, v)
	}
	if len(distinct) != 2 {
		t.Fatalf("expected exactly two distinct |coords| (a 1:2 ratio), got %v", distinct)
	}
	hi, lo := distinct[0], distinct[1]
	if hi < lo {
		hi, lo = lo, hi
	}
	if hi != 2*lo {
		t.Errorf("expected a 1:2 dependency among residue coordinates, got |coords| {%d,%d}", lo, hi)
	}
}

// TestResidueLattice_RationalResidues is Schultz's +18/−18 example: two rational residues over
// the field K=ℚ span a single basis direction with opposite signs.
func TestResidueLattice_RationalResidues(t *testing.T) {
	R := crfZSqMinus(324) // (z-18)(z+18): residues 18, -18 (rational)
	crf, ok, err := BuildCommonResidueField(R, 200, 0)
	if !ok || err != nil {
		t.Fatalf("build: ok=%v err=%v", ok, err)
	}
	lat, err := crf.ResidueLattice()
	if err != nil {
		t.Fatalf("lattice: %v", err)
	}
	if lat.Rank != 1 {
		t.Fatalf("rank = %d, want 1", lat.Rank)
	}
	if len(lat.Coords) != 2 {
		t.Fatalf("coords rows = %d, want 2", len(lat.Coords))
	}
	// The two residues are negatives of each other in the chosen basis.
	sum := new(big.Rat).Add(lat.Coords[0][0], lat.Coords[1][0])
	if sum.Sign() != 0 {
		t.Errorf("expected opposite-sign coordinates for +18/-18, got %s and %s", lat.Coords[0][0], lat.Coords[1][0])
	}
}

// TestResidueLattice_MixedCorpus exercises Phase C on the mixed 2x3 corpus: the lattice builds
// (the per-residue reconstruction check passes) and reports a deterministic basis dimension and
// integer coordinate matrix, ready for the Phase D divisor combinations.
func TestResidueLattice_MixedCorpus(t *testing.T) {
	for _, caseName := range []string{
		"independent mixed 2x3 sum [0 1]",
		"independent mixed 2x3 sum [0 2]",
	} {
		t.Run(caseName, func(t *testing.T) {
			_, _, _, _, _, Rz, _ := mixedPieceSetup(t, caseName)
			crf, ok, err := BuildCommonResidueField(Rz, 100000, 120*time.Second)
			if !ok || err != nil {
				t.Fatalf("build: ok=%v err=%v", ok, err)
			}
			lat, err := crf.ResidueLattice()
			if err != nil {
				t.Fatalf("lattice: %v", err)
			}
			if lat.Rank < 1 || lat.Rank > len(crf.Roots) {
				t.Fatalf("rank %d out of range (residues=%d)", lat.Rank, len(crf.Roots))
			}
			if len(lat.Coords) != len(crf.Roots) {
				t.Errorf("coords rows = %d, want %d", len(lat.Coords), len(crf.Roots))
			}
			// IntCoords/Scale shape is consistent.
			for k := range lat.IntCoords {
				if len(lat.IntCoords[k]) != lat.Rank {
					t.Fatalf("IntCoords row %d width %d != rank %d", k, len(lat.IntCoords[k]), lat.Rank)
				}
			}
			t.Logf("%s: residues=%d residue-span rank=%d basis=%v", caseName, len(crf.Roots), lat.Rank, lat.BasisResidue)
		})
	}
}
