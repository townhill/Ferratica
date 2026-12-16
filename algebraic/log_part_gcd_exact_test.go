package algebraic

import (
	"ferratica/polynomial"
	"math/big"
	"testing"
)

func testQuadraticExtY2MinusX() *AlgebraicExtension {
	one := polynomial.NewRationalOne()
	xRF := polynomial.NewRationalFunc(polynomial.NewPolyVar("x"), polynomial.NewPolyConst(big.NewRat(1, 1)))
	y2 := polynomial.NewPolyOverFieldMonomial("y", one, 2)
	minPoly := y2.Add(polynomial.NewPolyOverFieldConst(xRF.Neg()))
	return NewAlgebraicExtension(minPoly, "x", "y")
}

func polyYMinusConst(c *big.Rat) *polynomial.PolyOverField {
	one := polynomial.NewRationalOne()
	return polynomial.NewPolyOverFieldMonomial("y", one, 1).
		Add(polynomial.NewPolyOverFieldConst(polynomial.NewRationalConst(new(big.Rat).Neg(c))))
}

func TestGcdViaNorm_ExactGCDNotNormProjection(t *testing.T) {
	ext := testQuadraticExtY2MinusX()

	// a = y - 1, b = y + 1.
	// True gcd in k(x)[y] is 1.
	// Norm(a)=1-x and Norm(b)=1-x, so norm-projection would wrongly return 1-x.
	a := NewAlgebraicFunction(polyYMinusConst(big.NewRat(1, 1)), ext)
	b := NewAlgebraicFunction(polyYMinusConst(big.NewRat(-1, 1)), ext)

	g, err := gcdViaNorm(a, b, ext)
	if err != nil {
		t.Fatalf("gcdViaNorm failed: %v", err)
	}
	if g == nil || g.Rep == nil {
		t.Fatalf("gcdViaNorm returned nil gcd")
	}
	if g.Rep.Degree() != 0 {
		t.Fatalf("expected constant gcd, got degree %d (%v)", g.Rep.Degree(), g.Rep)
	}
	if g.Rep.Const == nil || !g.Rep.Const.IsOne() {
		t.Fatalf("expected unit gcd 1, got %v", g.Rep.Const)
	}
}

func TestGcdViaNorm_ExactNontrivialFactor(t *testing.T) {
	ext := testQuadraticExtY2MinusX()
	xRF := polynomial.NewRationalFunc(polynomial.NewPolyVar("x"), polynomial.NewPolyConst(big.NewRat(1, 1)))
	twoX := polynomial.NewRationalConst(big.NewRat(2, 1)).Mul(xRF)

	factor := polyYMinusConst(big.NewRat(1, 1)) // y - 1
	aRep := factor
	bRep := factor.Mul(polynomial.NewPolyOverFieldConst(twoX))

	a := NewAlgebraicFunction(aRep, ext)
	b := NewAlgebraicFunction(bRep, ext)
	g, err := gcdViaNorm(a, b, ext)
	if err != nil {
		t.Fatalf("gcdViaNorm failed: %v", err)
	}
	if g == nil || g.Rep == nil {
		t.Fatalf("gcdViaNorm returned nil gcd")
	}
	if g.Rep.Degree() != 1 {
		t.Fatalf("expected linear gcd, got degree %d (%v)", g.Rep.Degree(), g.Rep)
	}

	_, remA, err := polynomial.PolyDivide(a.Rep, g.Rep)
	if err != nil {
		t.Fatalf("division a/g failed: %v", err)
	}
	if remA != nil && !remA.IsZero() {
		t.Fatalf("g does not divide a exactly; remainder=%v", remA)
	}
	_, remB, err := polynomial.PolyDivide(b.Rep, g.Rep)
	if err != nil {
		t.Fatalf("division b/g failed: %v", err)
	}
	if remB != nil && !remB.IsZero() {
		t.Fatalf("g does not divide b exactly; remainder=%v", remB)
	}
}
