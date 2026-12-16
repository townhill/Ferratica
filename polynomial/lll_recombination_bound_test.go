package polynomial

import (
	"math/big"
	"testing"
)

// TestLLLReduceIntBasisBounded_GuardTrips checks the Ferratica-7nt5 safety bound: a basis
// whose Gram-Schmidt coefficients exceed maxBits makes the bounded reduction return an error, while
// the unbounded reduction succeeds — so callers (van Hoeij recombination) can degrade gracefully
// instead of running away in exact-rational arithmetic.
func TestLLLReduceIntBasisBounded_GuardTrips(t *testing.T) {
	big50 := new(big.Int).Lsh(big.NewInt(1), 50) // 2^50, bit-length 51
	basis := [][]*big.Int{
		{big.NewInt(1), big.NewInt(0)},
		{new(big.Int).Set(big50), big.NewInt(1)},
	}
	// Unbounded: succeeds (size-reduces the large coefficient away).
	if _, err := LLLReduceIntBasis(cloneIntBasisForTest(basis)); err != nil {
		t.Fatalf("unbounded LLL unexpectedly failed: %v", err)
	}
	// Bounded with a small cap: the first Gram-Schmidt has mu = 2^50 (51 bits) > 30 → error.
	if _, err := LLLReduceIntBasisBounded(cloneIntBasisForTest(basis), 30); err == nil {
		t.Fatalf("expected the bounded LLL to trip the 30-bit guard, but it succeeded")
	}
	// Bounded with a generous cap: a well-conditioned reduction is unaffected.
	if _, err := LLLReduceIntBasisBounded([][]*big.Int{{big.NewInt(2), big.NewInt(1)}, {big.NewInt(1), big.NewInt(3)}}, lllRecombinationMaxBits); err != nil {
		t.Fatalf("generous-bound LLL unexpectedly failed on a well-conditioned basis: %v", err)
	}
}

func cloneIntBasisForTest(b [][]*big.Int) [][]*big.Int {
	out := make([][]*big.Int, len(b))
	for i := range b {
		out[i] = make([]*big.Int, len(b[i]))
		for j := range b[i] {
			out[i][j] = new(big.Int).Set(b[i][j])
		}
	}
	return out
}

// TestFactorManyLinearFactorsThroughVanHoeij exercises the >12-modular-factor van Hoeij LLL path
// (now bounded) on a benign reducible polynomial (x-1)(x-2)...(x-13): it must factor completely and
// quickly, confirming the bound does not disturb correct recombination.
func TestFactorManyLinearFactorsThroughVanHoeij(t *testing.T) {
	f := NewPolyOverFieldConst(NewRationalOne())
	for i := int64(1); i <= 13; i++ {
		// (x - i)
		lin := NewPolyOverFieldMonomial("x", NewRationalOne(), 1).
			Add(NewPolyOverFieldConst(NewRationalConst(big.NewRat(-i, 1))))
		f = f.Mul(lin)
	}
	factors, err := FactorUnivariateQ(f)
	if err != nil {
		t.Fatalf("FactorUnivariateQ failed: %v", err)
	}
	if len(factors) != 13 {
		t.Fatalf("expected 13 linear factors of (x-1)...(x-13), got %d: %v", len(factors), factors)
	}
}
