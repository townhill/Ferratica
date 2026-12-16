package algebraic

import (
	"math/big"
	"testing"

	"ferratica/polynomial"
)

func TestMergeTragerBranchBlockUsesSquarefreeUnion(t *testing.T) {
	one := polynomial.NewRationalOne()
	residuePoly := polynomial.NewPolyOverFieldMonomial("z", one, 2).
		Sub(polynomial.NewPolyOverFieldConst(polynomial.NewRationalConst(big.NewRat(2, 1))))
	z := polynomial.NewRationalFunc(polynomial.NewPolyVar("z"), polynomial.NewPolyConst(big.NewRat(1, 1)))
	y := polynomial.NewPolyOverFieldMonomial("y", one, 1)
	yPlusZ := y.Add(polynomial.NewPolyOverFieldConst(z))
	yPlusOne := y.Add(polynomial.NewPolyOverFieldConst(one))
	yMinusOne := y.Sub(polynomial.NewPolyOverFieldConst(one))

	t.Run("duplicate block retains valuation one", func(t *testing.T) {
		merged, err := mergeTragerBranchBlock(yPlusZ, yPlusZ, residuePoly, "z", "y")
		if err != nil {
			t.Fatalf("merge duplicate branch block: %v", err)
		}
		if merged.Degree() != 1 {
			t.Fatalf("duplicate branch block has degree %d, want 1: %s", merged.Degree(), merged)
		}
		_, rem, err := polynomial.PolyDivideInKFull(merged, yPlusZ, residuePoly, "z", "y")
		if err != nil || rem == nil || !rem.IsZero() {
			t.Fatalf("merged block is not the original factor: remainder=%v err=%v", rem, err)
		}
	})

	t.Run("partially overlapping blocks form exact lcm", func(t *testing.T) {
		left := yPlusZ.Mul(yPlusOne)
		right := yPlusZ.Mul(yMinusOne)
		merged, err := mergeTragerBranchBlock(left, right, residuePoly, "z", "y")
		if err != nil {
			t.Fatalf("merge overlapping branch blocks: %v", err)
		}
		if merged.Degree() != 3 {
			t.Fatalf("overlapping branch LCM has degree %d, want 3: %s", merged.Degree(), merged)
		}
		for name, factor := range map[string]*polynomial.PolyOverField{"left": left, "right": right} {
			_, rem, err := polynomial.PolyDivideInKFull(merged, factor, residuePoly, "z", "y")
			if err != nil || rem == nil || !rem.IsZero() {
				t.Fatalf("LCM not divisible by %s block: remainder=%v err=%v", name, rem, err)
			}
		}
	})
}
