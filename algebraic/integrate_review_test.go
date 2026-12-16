package algebraic

import (
	"ferratica/polynomial"
	"math/big"
	"testing"
)

func TestReducePolynomialNumeratorQuadratic_RejectsNonProportionalSameDegreeDenominator(t *testing.T) {
	// Extension: y^2 = 1 - x^2  => minimal polynomial y^2 + x^2 - 1 = 0
	x := polynomial.NewPolyOverFieldVar("x")
	minConst := x.Mul(x).Add(polynomial.NewPolyOverFieldConst(polynomial.NewRationalConst(big.NewRat(-1, 1))))
	minPoly := polynomial.NewPolyOverFieldMonomial("y", polynomial.NewRationalOne(), 2).
		Add(polynomial.NewPolyOverFieldConst(polynomial.NewRationalFunc(minConst.ToPolyMV(), polynomial.NewPolyConst(big.NewRat(1, 1)))))
	ext := NewAlgebraicExtension(minPoly, "x", "y")

	// h = (x^2/(x^2+2)) * y
	// Denominator degree matches deg(f)=2, but it is NOT proportional to f=1-x^2.
	x2 := x.Mul(x)
	bNum := x2.ToPolyMV()
	bDen := x2.Add(polynomial.NewPolyOverFieldConst(polynomial.NewRationalConst(big.NewRat(2, 1)))).ToPolyMV()
	B := polynomial.NewRationalFunc(bNum, bDen)
	h := NewAlgebraicFunction(polynomial.NewPolyOverFieldMonomial("y", B, 1), ext)

	D := &polynomial.DiffOperator{
		VarDeriv: map[string]*polynomial.RationalFunc{
			"x": polynomial.NewRationalOne(),
		},
	}

	extra, rem, ok := reducePolynomialNumeratorQuadratic(h, ext, D, nil)
	if ok || extra != nil || rem != nil {
		t.Fatalf("expected reduction to reject non-proportional denominator, got ok=%v extra=%v rem=%v", ok, extra, rem)
	}
}
