package polynomial

import (
	"math/big"
	"testing"
)

// TestRootsOfPolynomialInFieldNonMonic pins that root-finding does not depend on the input
// being monic.
//
// Scaling by a nonzero constant does not change a polynomial's roots, but a non-monic input
// yields linear factors a*z+b with a non-unit leading coefficient over the extension, and root
// extraction only handles MONIC linear factors — so the call used to return ok=false with zero
// roots even though the factorization itself succeeded.
//
// This is not a corner case: a polynomial arriving from FactorUnivariateQ of a computed norm
// typically has a fractional leading coefficient. The Q-norm of the residue orbit for
// int(x/((10+x^3+6*sqrt(3))*sqrt(1+x^3))) factors as (1/76527504)*(z^4-(4/27)z^2-1/8748), and
// searching for its roots in its own splitting field failed for exactly this reason
// (Ferratica-k6eu).
func TestRootsOfPolynomialInFieldNonMonic(t *testing.T) {
	z := NewPolyOverFieldVar("z")
	monic := z.Mul(z).Mul(z).Mul(z).
		Add(NewPolyOverFieldMonomial("z", NewRationalConst(big.NewRat(-4, 27)), 2)).
		Add(NewPolyOverFieldConst(NewRationalConst(big.NewRat(-1, 8748))))

	sf, ok, err := BuildSplitField(monic, "z", 4096)
	if err != nil {
		t.Fatalf("BuildSplitField: %v", err)
	}
	if !ok || sf == nil {
		t.Skip("splitting field exceeded the budget on this platform")
	}

	baseline, ok, err := sf.RootsOfPolynomialInField(monic, "z")
	if err != nil || !ok || len(baseline) != 4 {
		t.Fatalf("monic baseline must find 4 roots: ok=%v n=%d err=%v", ok, len(baseline), err)
	}

	// The exact scaling produced by FactorUnivariateQ on the real norm, plus two others.
	for _, scale := range []*big.Rat{
		big.NewRat(1, 76527504),
		big.NewRat(8748, 1),
		big.NewRat(-3, 5),
	} {
		scaled := monic.Mul(NewPolyOverFieldConst(NewRationalConst(scale)))
		roots, rok, rerr := sf.RootsOfPolynomialInField(scaled, "z")
		if rerr != nil {
			t.Fatalf("scale %v: %v", scale, rerr)
		}
		if !rok || len(roots) != 4 {
			t.Fatalf("scale %v: expected the same 4 roots as the monic form, got ok=%v n=%d",
				scale, rok, len(roots))
		}
		// Every root must satisfy the original polynomial exactly.
		for i, r := range roots {
			val, vok := sf.EvalRationalPolyAtRoot(monic, r)
			if !vok || !sf.IsZeroVec(val) {
				t.Fatalf("scale %v root %d does not satisfy the monic polynomial", scale, i)
			}
		}
	}
}
