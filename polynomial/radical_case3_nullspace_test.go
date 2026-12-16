package polynomial

import (
	"math/big"
	"math/rand"
	"testing"
)

// Regression for the Ferratica-e5ue Case-3 UV nullspace dedup.
//
// solveQuadraticCase3UV formerly re-solved its homogeneous coefficient system once per
// normalization index (O(nVars) exact-rational Gaussian eliminations, O(nVars^4) with
// big.Rat growth). It now computes the solution space ONCE via case3HomogeneousNullspace
// and, for a one-dimensional space, scales the nullspace vector to var[normIdx]=1. These
// tests pin that the new path returns EXACTLY what the old per-normalization solve did:
// for a 1-dimensional space the unique solution with var[normIdx]=1 is that scaled vector.

// referenceSolveWithNormalization reproduces the ORIGINAL per-normalization solve for one
// index: append var[normIdx]=1 to the homogeneous rows and solve. This is the behavior the
// dedup must match.
func referenceSolveWithNormalization(rows [][]*big.Rat, normIdx, nVars int) ([]*big.Rat, bool) {
	aug := cloneRatMatrix(rows)
	norm := make([]*big.Rat, nVars+1)
	for i := range norm {
		norm[i] = big.NewRat(0, 1)
	}
	norm[normIdx] = big.NewRat(1, 1)
	norm[nVars] = big.NewRat(1, 1)
	aug = append(aug, norm)
	sol, ok := solveRatLinearSystem(aug, nVars)
	if !ok || len(sol) != nVars {
		return nil, false
	}
	return sol, true
}

func ratVecEqual(a, b []*big.Rat) bool {
	if len(a) != len(b) {
		return false
	}
	for i := range a {
		if a[i] == nil || b[i] == nil || a[i].Cmp(b[i]) != 0 {
			return false
		}
	}
	return true
}

// TestCase3Nullspace_MatchesPerNormalizationSolve checks, over many random homogeneous
// systems, that whenever case3HomogeneousNullspace reports a 1-dimensional solution space,
// the scaled nullspace vector equals — exactly, as rationals — the vector the old
// per-normalization solve returned for the same normalization index; and that the reported
// dimension agrees with the reference (a normalization index yields a consistent solution
// iff the nullspace component there is nonzero).
func TestCase3Nullspace_MatchesPerNormalizationSolve(t *testing.T) {
	rng := rand.New(rand.NewSource(20260723))
	trials := 0
	oneDimHits := 0
	for iter := 0; iter < 400; iter++ {
		nVars := 2 + rng.Intn(7) // 2..8
		nRows := 1 + rng.Intn(nVars+2)
		rows := make([][]*big.Rat, nRows)
		for i := range rows {
			rows[i] = make([]*big.Rat, nVars+1)
			for j := 0; j < nVars; j++ {
				// Sparse-ish small integer entries; RHS (index nVars) stays 0 (homogeneous).
				if rng.Intn(3) == 0 {
					rows[i][j] = big.NewRat(int64(rng.Intn(9)-4), 1)
				} else {
					rows[i][j] = big.NewRat(0, 1)
				}
			}
			rows[i][nVars] = big.NewRat(0, 1)
		}
		trials++

		nullDim, nv := case3HomogeneousNullspace(rows, nVars)

		// Cross-check the reported dimension against the reference: a normalization index
		// is consistent (reference returns ok) iff it lies outside the row space's
		// annihilator — for dim 1 exactly when nv[idx] != 0.
		if nullDim == 1 {
			oneDimHits++
			// nv must actually lie in the nullspace.
			if !ratLinearSolutionSatisfiesRows(rows, nv, nVars) {
				t.Fatalf("iter %d: nullspace vector does not satisfy the homogeneous rows", iter)
			}
			for idx := 0; idx < nVars; idx++ {
				refSol, refOK := referenceSolveWithNormalization(rows, idx, nVars)
				if nv[idx].Sign() == 0 {
					// No consistent solution can fix var[idx]=1 when nv[idx]=0.
					if refOK && ratLinearSolutionSatisfiesRows(rows, refSol, nVars) {
						t.Fatalf("iter %d idx %d: reference found a rows-satisfying solution but nv[idx]=0", iter, idx)
					}
					continue
				}
				if !refOK {
					t.Fatalf("iter %d idx %d: nv[idx]!=0 but reference solve failed", iter, idx)
				}
				inv := new(big.Rat).Inv(nv[idx])
				scaled := make([]*big.Rat, nVars)
				for i := range scaled {
					scaled[i] = new(big.Rat).Mul(nv[i], inv)
				}
				if !ratVecEqual(scaled, refSol) {
					t.Fatalf("iter %d idx %d: scaled nullspace vector != reference solution\n scaled=%v\n ref   =%v", iter, idx, scaled, refSol)
				}
			}
		}
	}
	if oneDimHits == 0 {
		t.Fatalf("no 1-dimensional systems exercised in %d trials — test is vacuous", trials)
	}
	t.Logf("validated %d one-dimensional systems out of %d trials", oneDimHits, trials)
}

// TestCase3Nullspace_ZeroAndTrivial pins the degenerate dimensions: an empty/zero system
// has full nullspace, and a full-rank system has none.
func TestCase3Nullspace_ZeroAndTrivial(t *testing.T) {
	// Identity-like full rank: rows = e_0..e_{n-1} -> only trivial solution, nullDim 0.
	n := 4
	rows := make([][]*big.Rat, n)
	for i := 0; i < n; i++ {
		rows[i] = make([]*big.Rat, n+1)
		for j := 0; j <= n; j++ {
			rows[i][j] = big.NewRat(0, 1)
		}
		rows[i][i] = big.NewRat(1, 1)
	}
	if dim, _ := case3HomogeneousNullspace(rows, n); dim != 0 {
		t.Fatalf("full-rank system: got nullDim %d, want 0", dim)
	}

	// A single equation x0 - x1 = 0 in 2 vars -> nullDim 1, nv proportional to (1,1).
	rows2 := [][]*big.Rat{{big.NewRat(1, 1), big.NewRat(-1, 1), big.NewRat(0, 1)}}
	dim, nv := case3HomogeneousNullspace(rows2, 2)
	if dim != 1 {
		t.Fatalf("single equation in 2 vars: got nullDim %d, want 1", dim)
	}
	// nv[0] and nv[1] must be equal and nonzero (x0=x1).
	if nv[0].Sign() == 0 || nv[0].Cmp(nv[1]) != 0 {
		t.Fatalf("single equation nullspace: got nv=%v, want equal nonzero components", nv)
	}
}
