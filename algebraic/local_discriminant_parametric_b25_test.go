package algebraic

import (
	"math/big"
	"testing"

	"ferratica/polynomial"
)

// localDiscriminantAtZero reads the order at 0 of a discriminant whose coefficients are rational in the
// parameters (it panicked in ToPolyMV on 1/(16*kap^2); RUBI 7.3.4, batch 25, Ferratica-rt2b0).
func TestLocalDiscriminantAtZeroParametricCoefficients(t *testing.T) {
	kap := polynomial.NewRationalFunc(polynomial.NewPolyVar("kap"), polynomial.NewPolyConst(big.NewRat(1, 1)))
	inv := polynomial.NewRationalOne().Div(kap.Mul(kap).Mul(polynomial.NewRationalConst(big.NewRat(16, 1))))
	cases := []struct {
		disc *polynomial.PolyOverField
		want int
	}{
		{polynomial.NewPolyOverFieldMonomial("v", inv, 3).Add(polynomial.NewPolyOverFieldMonomial("v", kap, 5)), 3},
		{polynomial.NewPolyOverFieldConst(inv).Add(polynomial.NewPolyOverFieldMonomial("v", kap, 2)), 0},
		{polynomial.NewPolyOverFieldMonomial("v", inv, 1), 1},
	}
	for i, c := range cases {
		got := localDiscriminantAtZero(c.disc, "v")
		if got.Degree() != c.want {
			t.Errorf("case %d: order %d, want %d (%v)", i, got.Degree(), c.want, got)
		}
	}
}
