package algebraic

import (
	"math/big"
	"testing"

	"ferratica/polynomial"
)

// TestGenusSuperellipticBinomial is the regression for the R1.3 probe finding: Genus(basis)
// returned 0 for EVERY degree >= 3 extension ("conservative estimate"), which silently
// blinded the torsion machinery (ClassGroupBound = 1, no reduced-order evidence) and
// mis-sized Riemann-Roch spaces on cubic radical curves. Pure binomial minimal polynomials
// y^n = f(x) now use the multiplicity-aware Riemann-Hurwitz computation
// (polynomial.SuperellipticGenus, validated by the R1 corpus); quadratics keep the closed
// form; non-binomial shapes keep the 0 fallback.
func TestGenusSuperellipticBinomial(t *testing.T) {
	one := polynomial.NewRationalConst(big.NewRat(1, 1))
	x := polynomial.NewPolyVar("x")
	build := func(D int, M *polynomial.PolyMV) *IntegralBasis {
		mRF := polynomial.NewRationalFunc(M, polynomial.NewPolyConst(big.NewRat(1, 1)))
		minPoly := polynomial.NewPolyOverFieldMonomial("y", one, D).
			Add(polynomial.NewPolyOverFieldConst(mRF.Neg()))
		ext := NewAlgebraicExtension(minPoly, "x", "y")
		basis, err := ComputeIntegralBasis(ext)
		if err != nil {
			t.Fatalf("basis for D=%d M=%s: %v", D, M.String(), err)
		}
		return basis
	}

	onePlusX2 := x.Mul(x).Add(polynomial.NewPolyConst(big.NewRat(1, 1)))
	onePlusX := x.Add(polynomial.NewPolyConst(big.NewRat(1, 1)))
	deg5 := polynomial.NewPolyMVTerm("x", 5).Sub(polynomial.NewPolyConst(big.NewRat(1, 1)))

	cases := []struct {
		name  string
		D     int
		M     *polynomial.PolyMV
		genus int
	}{
		{"y^3 = x^2+1 (elliptic)", 3, onePlusX2, 1},
		{"y^3 = (x^2+1)^2 (non-squarefree, still genus 1)", 3, onePlusX2.Mul(onePlusX2), 1},
		{"y^3 = (x+1)^2 (genus 0)", 3, onePlusX.Mul(onePlusX), 0},
		{"y^3 = (x+1)(x^2+1) (genus 1)", 3, onePlusX.Mul(onePlusX2), 1},
		{"y^2 = x^5-1 (hyperelliptic g=2, old path)", 2, deg5, 2},
	}
	for _, tc := range cases {
		basis := build(tc.D, tc.M)
		if g := Genus(basis); g != tc.genus {
			t.Fatalf("%s: Genus=%d want %d", tc.name, g, tc.genus)
		}
	}
}
