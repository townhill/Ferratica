package algebraic

import (
	"testing"
	"time"
)

// TestCombinationDivisors_MixedCorpus exercises Phase D on the mixed 2x3 corpus: build the
// residue lattice's combination divisors C_j = Σ_k m_kj D_k, verify the structural invariants
// (degree zero, conjugate counts, on-curve places), and confirm the cross-orbit coupling that the
// per-orbit certificate cannot see.
func TestCombinationDivisors_MixedCorpus(t *testing.T) {
	for _, caseName := range []string{
		"independent mixed 2x3 sum [0 1]",
		"independent mixed 2x3 sum [0 2]",
	} {
		t.Run(caseName, func(t *testing.T) {
			basis, _, A, DPrime, den, Rz, D := mixedPieceSetup(t, caseName)
			crf, ok, err := BuildCommonResidueField(Rz, 100000, 120*time.Second)
			if !ok || err != nil {
				t.Fatalf("common field: ok=%v err=%v", ok, err)
			}
			lat, err := crf.ResidueLattice()
			if err != nil {
				t.Fatalf("lattice: %v", err)
			}
			sys, ok, err := BuildCombinationDivisors(crf, lat, A, DPrime, den, nil, basis, D)
			if !ok || err != nil {
				t.Fatalf("combination divisors: ok=%v err=%v", ok, err)
			}
			if !sys.DegreeZero {
				t.Errorf("combination divisors must all be degree zero")
			}
			if !sys.ConjugateCountsOK {
				t.Errorf("conjugate counts must match orbit factor degrees")
			}
			if len(sys.Combinations) != lat.Rank {
				t.Errorf("got %d combinations, want rank %d", len(sys.Combinations), lat.Rank)
			}
			if !sys.HasCrossOrbitCombination() {
				t.Errorf("mixed corpus must produce at least one cross-orbit C_j")
			}
			// Every constructed place (deg ≥ 2 orbits) must lie exactly on the curve.
			built, onCurve := 0, 0
			for _, pd := range sys.Places {
				if pd.Built {
					built++
					if pd.OnCurve {
						onCurve++
					} else {
						t.Errorf("orbit %d (deg %d) place is not on the curve", pd.OrbitIndex, pd.Factor.Degree())
					}
				}
			}
			if built == 0 {
				t.Errorf("expected at least one constructed residue place")
			}
			// Coefficient rows have the right width and each C_j carries its scale.
			for _, cd := range sys.Combinations {
				if len(cd.Coeffs) != len(crf.Roots) {
					t.Errorf("C_%d has %d coeffs, want %d", cd.Direction, len(cd.Coeffs), len(crf.Roots))
				}
				if cd.Scale == nil || cd.Scale.Sign() == 0 {
					t.Errorf("C_%d missing denominator-clearing scale", cd.Direction)
				}
			}
			cross := 0
			for _, cd := range sys.Combinations {
				if cd.CrossOrbit {
					cross++
				}
			}
			t.Logf("%s: rank=%d places built=%d on-curve=%d cross-orbit C_j=%d/%d",
				caseName, lat.Rank, built, onCurve, cross, len(sys.Combinations))
		})
	}
}
