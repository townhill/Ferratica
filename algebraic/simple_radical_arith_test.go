package algebraic

import (
	"ferratica/polynomial"
	"math/big"
	"testing"
)

func TestSimpleRadicalArithmetic_ReductionAndInverse(t *testing.T) {
	// Extension: Q(x)(y) with y^3 = x + 1.
	baseVar := "x"
	extVar := "y"

	xPlusOne := polynomial.NewPolyVar(baseVar).Add(polynomial.NewPolyConst(big.NewRat(1, 1)))
	u := polynomial.NewRationalFunc(xPlusOne, polynomial.NewPolyConst(big.NewRat(1, 1)))

	minPoly := polynomial.NewPolyOverFieldMonomial(extVar, polynomial.NewRationalOne(), 3).
		Add(polynomial.NewPolyOverFieldConst(u.Neg()))
	ext := NewAlgebraicExtension(minPoly, baseVar, extVar)

	y := polynomial.NewPolyOverFieldVar(extVar)

	// y^3 ≡ x + 1
	y3 := y.Mul(y).Mul(y)
	fy3 := NewAlgebraicFunction(y3, ext)
	if fy3.Rep.Degree() != 0 || fy3.Rep.Const == nil || fy3.Rep.Const.String() != u.String() {
		t.Fatalf("expected y^3 ≡ %v, got %v", u, fy3.Rep)
	}

	// y^4 ≡ (x + 1)·y
	y4 := y3.Mul(y)
	fy4 := NewAlgebraicFunction(y4, ext)
	if fy4.Rep.Degree() != 1 || fy4.Rep.Head == nil || fy4.Rep.Head.Exp != 1 || fy4.Rep.Head.Coeff == nil {
		t.Fatalf("expected y^4 to reduce to degree-1 in y, got %v", fy4.Rep)
	}
	if fy4.Rep.Head.Coeff.String() != u.String() {
		t.Fatalf("expected y^4 ≡ (%v)·y, got %v", u, fy4.Rep)
	}

	// (y + 1) * (y + 1)^(-1) ≡ 1
	yPlusOne := polynomial.NewPolyOverFieldMonomial(extVar, polynomial.NewRationalOne(), 1).
		Add(polynomial.NewPolyOverFieldConst(polynomial.NewRationalOne()))
	f := NewAlgebraicFunction(yPlusOne, ext)
	fInv, err := f.Inv()
	if err != nil {
		t.Fatalf("Inv(y+1) failed: %v", err)
	}
	prod := f.Mul(fInv)
	if prod == nil || prod.Rep == nil || !prod.Rep.IsOne() {
		t.Fatalf("expected (y+1)*(y+1)^-1 = 1, got %v", prod.Rep)
	}
}
