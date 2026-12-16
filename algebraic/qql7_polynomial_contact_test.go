package algebraic

import (
	"ferratica/polynomial"
	"math/big"
	"testing"
)

func TestQQL7PolynomialContactFamily(t *testing.T) {
	for _, offset := range []int64{-2, 0, 3} {
		for _, extraPole := range []bool{false, true} {
			field := polynomial.NewDifferentialField("x")
			one := polynomial.NewRationalOne()
			rf := func(n int64) *polynomial.RationalFunc { return polynomial.NewRationalConst(big.NewRat(n, 1)) }
			x := polynomial.NewRationalFunc(polynomial.NewPolyVar("x"), polynomial.NewPolyConst(big.NewRat(1, 1)))
			rho := rf(offset + 2)
			branch := rf(offset - 1)
			p := rf(3)
			line := x.Sub(branch).Mul(x.Sub(branch))
			if extraPole {
				line = line.Add(one)
			}
			delta := x.Sub(rho)
			norm := delta.Mul(delta).Mul(delta).Mul(x.Sub(branch))
			mRF := norm.Sub(p.Mul(line.Mul(line)))
			m := polynomial.PolyMVToPolyOverField(mRF.Num, "x")
			c0 := rf(9)
			if extraPole {
				c0 = rf(10)
			}
			affine := c0.Add(rf(6).Mul(delta))
			got, ok := polynomialContactBranchLine(m, p, c0, rho, affine, field)
			if extraPole {
				if ok {
					t.Fatalf("offset %d: accepted an extra unramified zero", offset)
				}
				continue
			}
			if !ok || got == nil || !polynomial.IsZeroInField(got.Sub(line), field) {
				t.Fatalf("offset %d: got %v, want %v", offset, got, line)
			}
			if !contactNormHasOnlySelectedPole(mRF, p, got, rho, m, field) {
				t.Fatal("full norm certificate failed")
			}
		}
	}
}
