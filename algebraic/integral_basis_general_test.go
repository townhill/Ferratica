package algebraic

import (
	"ferratica/polynomial"
	"math/big"
	"testing"
)

func TestIntegralBasisCubicSimpleRadical(t *testing.T) {
	// y^3 = x (minimal poly y^3 - x)
	x := polynomial.NewPolyOverFieldVar("x")
	minConst := polynomial.NewRationalFunc(x.Neg().ToPolyMV(), polynomial.NewPolyConst(big.NewRat(1, 1)))
	minPoly := polynomial.NewPolyOverFieldMonomial("y", polynomial.NewRationalOne(), 3).
		Add(polynomial.NewPolyOverFieldConst(minConst))
	ext := NewAlgebraicExtension(minPoly, "x", "y")

	basis, err := ComputeIntegralBasisGeneral(ext)
	if err != nil {
		t.Fatalf("ComputeIntegralBasisGeneral failed: %v", err)
	}
	if basis == nil || len(basis.Elements) != 3 {
		t.Fatalf("expected basis degree 3, got %+v", basis)
	}
	if basis.Discriminant == nil {
		t.Fatalf("expected discriminant to be computed")
	}
}
