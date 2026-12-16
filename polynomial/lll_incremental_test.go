package polynomial

import (
	"math/big"
	"math/rand"
	"testing"
)

// referenceLLLFullGS is the previous textbook LLL (Modern Computer Algebra, Algorithm 16.10):
// it recomputes the full Gram-Schmidt at the top of each k-iteration and again after every single
// size reduction. It is kept here only as an independent reference for the differential test that
// pins the incremental implementation (lllReduceIntBasisWithDelta) to bit-identical output.
func referenceLLLFullGS(basis [][]*big.Int, delta *big.Rat, maxBits int) ([][]*big.Int, error) {
	rows := len(basis)
	B := lllCloneIntMatrix(basis)
	if rows == 1 {
		return B, nil
	}
	k := 1
	for k < rows {
		_, mu, normSq, err := lllGramSchmidt(B)
		if err != nil {
			return nil, err
		}
		if lllGSExceedsBits(mu, normSq, maxBits) {
			return nil, lllGuardError(maxBits)
		}
		for j := k - 1; j >= 0; j-- {
			if lllAbsRat(mu[k][j]).Cmp(lllHalf) == 1 {
				q := lllRoundNearestInt(mu[k][j])
				B[k] = lllSubIntVecMul(B[k], B[j], q)
				_, mu, normSq, err = lllGramSchmidt(B)
				if err != nil {
					return nil, err
				}
				if lllGSExceedsBits(mu, normSq, maxBits) {
					return nil, lllGuardError(maxBits)
				}
			}
		}
		muSq := new(big.Rat).Mul(mu[k][k-1], mu[k][k-1])
		rightFactor := new(big.Rat).Sub(new(big.Rat).Set(delta), muSq)
		right := new(big.Rat).Mul(rightFactor, normSq[k-1])
		if normSq[k].Cmp(right) >= 0 {
			k++
			continue
		}
		B[k], B[k-1] = B[k-1], B[k]
		if k > 1 {
			k--
		} else {
			k = 1
		}
	}
	return B, nil
}

func intMatricesEqual(a, b [][]*big.Int) bool {
	if len(a) != len(b) {
		return false
	}
	for i := range a {
		if len(a[i]) != len(b[i]) {
			return false
		}
		for j := range a[i] {
			if a[i][j].Cmp(b[i][j]) != 0 {
				return false
			}
		}
	}
	return true
}

// TestLLLIncrementalMatchesFullGS is the Phase B1 correctness gate: the incremental
// Gram-Schmidt LLL must produce bit-identical reduced bases to the previous full-recomputation
// implementation. It compares them on a deterministic batch of random integer bases across
// dimensions 3..8 (skipping the rare linearly dependent draws, where both error identically) and
// on a known well-conditioned example.
func TestLLLIncrementalMatchesFullGS(t *testing.T) {
	delta := lllThreeQuads
	rng := rand.New(rand.NewSource(20260610))

	var bases [][][]*big.Int
	bases = append(bases, [][]*big.Int{
		{big.NewInt(1), big.NewInt(1), big.NewInt(1)},
		{big.NewInt(-1), big.NewInt(0), big.NewInt(2)},
		{big.NewInt(3), big.NewInt(5), big.NewInt(6)},
	})
	for dim := 3; dim <= 8; dim++ {
		for s := 0; s < 25; s++ {
			b := make([][]*big.Int, dim)
			for i := range b {
				b[i] = make([]*big.Int, dim)
				for j := range b[i] {
					b[i][j] = big.NewInt(int64(rng.Intn(21) - 10))
				}
			}
			bases = append(bases, b)
		}
	}

	compared := 0
	for idx, b := range bases {
		want, errW := referenceLLLFullGS(lllCloneIntMatrix(b), delta, 0)
		got, errG := lllReduceIntBasisWithDelta(lllCloneIntMatrix(b), delta, 0)
		if (errW == nil) != (errG == nil) {
			t.Fatalf("basis %d: reference err=%v but incremental err=%v", idx, errW, errG)
		}
		if errW != nil {
			continue // linearly dependent draw; both decline identically
		}
		if !intMatricesEqual(want, got) {
			t.Fatalf("basis %d: incremental LLL output differs from full-GS reference\nwant %v\ngot  %v", idx, want, got)
		}
		// The output must actually be LLL-reduced (size-reduced + Lovász).
		if _, mu, normSq, err := lllGramSchmidt(got); err == nil {
			for i := 1; i < len(got); i++ {
				for j := 0; j < i; j++ {
					if lllAbsRat(mu[i][j]).Cmp(lllHalf) == 1 {
						t.Fatalf("basis %d: not size-reduced at mu[%d][%d]=%v", idx, i, j, mu[i][j])
					}
				}
				muSq := new(big.Rat).Mul(mu[i][i-1], mu[i][i-1])
				right := new(big.Rat).Mul(new(big.Rat).Sub(new(big.Rat).Set(delta), muSq), normSq[i-1])
				if normSq[i].Cmp(right) < 0 {
					t.Fatalf("basis %d: Lovász condition violated at row %d", idx, i)
				}
			}
		}
		compared++
	}
	if compared < 100 {
		t.Fatalf("expected to compare many bases, only compared %d", compared)
	}
	t.Logf("incremental LLL matched the full-GS reference on %d full-rank bases", compared)
}
