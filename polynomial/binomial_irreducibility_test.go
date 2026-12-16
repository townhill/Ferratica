package polynomial

import (
	"math/big"
	"testing"
)

// TestBinomialIrreducibleOverQx (Ferratica-jzdf) verifies the Capelli
// criterion for y^n - f(x) over Q(x): irreducible iff f is not a p-th power in
// Q(x) for any prime p|n, and (if 4|n) f is not -4*g^4. This is the exact test
// the algebraic function-algebra detector uses to skip bivariate factorization.
func TestBinomialIrreducibleOverQx(t *testing.T) {
	x := func() *PolyOverField { return NewPolyOverFieldVar("x") }
	c := func(n int64) *PolyOverField { return NewPolyOverFieldConst(NewRationalConst(big.NewRat(n, 1))) }

	cases := []struct {
		name             string
		n                int
		f                *PolyOverField
		wantIrr, wantDec bool
	}{
		{"y^2-(x^2+1)", 2, x().Mul(x()).Add(c(1)), true, true},
		{"y^2-x^2", 2, x().Mul(x()), false, true},                                     // (y-x)(y+x)
		{"y^4-x^2", 4, x().Mul(x()), false, true},                                     // x^2 is a square
		{"y^4-(x^2+1)", 4, x().Mul(x()).Add(c(1)), true, true},                        // not a square, not -4g^4
		{"y^3-x^2", 3, x().Mul(x()), true, true},                                      // mult 2 not divisible by 3
		{"y^6-x^6", 6, x().Mul(x()).Mul(x()).Mul(x()).Mul(x()).Mul(x()), false, true}, // x^6=(x^3)^2
		{"y^2-2x^2", 2, x().Mul(x()).Mul(c(2)), true, true},                           // 2 not a square in Q
		{"y^2-4x^2", 2, x().Mul(x()).Mul(c(4)), false, true},                          // (2x)^2
		{"y^5-(x^3+1)", 5, x().Mul(x()).Mul(x()).Add(c(1)), true, true},               // irreducible
		{"y^2-(x+1)^2", 2, x().Add(c(1)).Mul(x().Add(c(1))), false, true},             // perfect square
	}
	for _, tc := range cases {
		irr, dec := BinomialIrreducibleOverQx(tc.n, tc.f)
		if irr != tc.wantIrr || dec != tc.wantDec {
			t.Errorf("%s: got (irr=%v, decided=%v), want (irr=%v, decided=%v)", tc.name, irr, dec, tc.wantIrr, tc.wantDec)
		}
	}
}
