package polynomial

import (
	"math/big"
	"testing"
)

// TestFactorOverTowerSplitsCrossGeneratorElements is the regression for k6eu defect 2.
//
// In L = BuildSplitField((z^4-(4/27)z^2-1/8748)*(z^2-3)) the element i genuinely lies in L: the
// field's own arithmetic gives (r0*r2)^2 = -1/8748 exactly for two roots r0, r2 of the quartic,
// and sqrt(3) is in L, so i = (r0*r2)*54*sqrt(3). Hence zeta_3 = (-1+i*sqrt(3))/2 is in L too.
//
// Factoring modulo one tower level at a time cannot see such cross-generator elements, so
// z^2+1 and z^2+z+1 were reported IRREDUCIBLE — a wrong answer returned without an error.
func TestFactorOverTowerSplitsCrossGeneratorElements(t *testing.T) {
	z := NewPolyOverFieldVar("z")
	quartic := z.Mul(z).Mul(z).Mul(z).
		Add(NewPolyOverFieldMonomial("z", NewRationalConst(big.NewRat(-4, 27)), 2)).
		Add(NewPolyOverFieldConst(NewRationalConst(big.NewRat(-1, 8748))))
	input := quartic.Mul(z.Mul(z).Add(NewPolyOverFieldConst(NewRationalConst(big.NewRat(-3, 1)))))

	// Uses the COMPLETE builder: splitting z^2+1 here needs Trager's shifted norm, which is
	// opt-in precisely because it costs an extra tower norm per attempt.
	sf, ok, err := BuildSplitFieldComplete(input, "z", 4096)
	if err != nil {
		t.Fatalf("BuildSplitField: %v", err)
	}
	if !ok || sf == nil {
		t.Skip("splitting field exceeded the budget on this platform")
	}

	// First establish, using ONLY the field's own arithmetic, that i really is in L.
	roots, rok, rerr := sf.RootsOfPolynomialInField(quartic, "z")
	if rerr != nil || !rok || len(roots) != 4 {
		t.Fatalf("expected the quartic to split in its own splitting field: ok=%v n=%d err=%v", rok, len(roots), rerr)
	}
	foundImaginary := false
	target := sf.Scalar(big.NewRat(-1, 8748))
	for a := 0; a < 4 && !foundImaginary; a++ {
		for b := a + 1; b < 4; b++ {
			prod, pok := sf.Mul(roots[a], roots[b])
			if !pok {
				continue
			}
			sq, sok := sf.Mul(prod, prod)
			if !sok {
				continue
			}
			diff := make([]*big.Rat, sf.Dim)
			for i := range diff {
				diff[i] = new(big.Rat).Sub(sq[i], target[i])
			}
			if sf.IsZeroVec(diff) {
				foundImaginary = true
				break
			}
		}
	}
	if !foundImaginary {
		t.Fatal("precondition failed: expected a product of two quartic roots to square to -1/8748")
	}

	// Therefore z^2+1 MUST split in L.
	imag := z.Mul(z).Add(NewPolyOverFieldConst(NewRationalOne()))
	facs, ferr := FactorOverNestedExtension(imag, sf.Extension(), "z")
	if ferr != nil {
		t.Fatalf("FactorOverNestedExtension(z^2+1): %v", ferr)
	}
	if len(facs) != 2 {
		degs := make([]int, 0, len(facs))
		for _, q := range facs {
			degs = append(degs, q.Degree())
		}
		t.Fatalf("z^2+1 must split in L (i is in L), got degrees %v", degs)
	}
}

// TestPolyGCDOverTowerMatchesRationalGCD: with no tower the tower gcd must agree with the
// ordinary rational gcd, up to a nonzero constant factor.
func TestPolyGCDOverTowerMatchesRationalGCD(t *testing.T) {
	z := NewPolyOverFieldVar("z")
	common := z.Add(NewPolyOverFieldConst(NewRationalConst(big.NewRat(-2, 1))))
	a := common.Mul(z.Add(NewPolyOverFieldConst(NewRationalConst(big.NewRat(3, 1)))))
	b := common.Mul(z.Add(NewPolyOverFieldConst(NewRationalConst(big.NewRat(5, 1)))))

	got, err := PolyGCDOverTower(a, b, nil, "z")
	if err != nil {
		t.Fatalf("PolyGCDOverTower with nil tower: %v", err)
	}
	if got.Degree() != 1 {
		t.Fatalf("expected a degree-1 gcd, got %v", got)
	}
	if _, rem, derr := PolyDivide(got, common); derr != nil || rem == nil || !rem.IsZero() {
		t.Fatalf("gcd must be a constant multiple of z-2, got %v", got)
	}
}
