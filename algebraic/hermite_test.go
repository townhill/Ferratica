package algebraic

import (
	"ferratica/polynomial"
	"math/big"
	"testing"
)

func TestHermiteReduce_SqrtX3(t *testing.T) {
	// y^2 = x^3
	// Minimal poly: y^2 - x^3
	x := polynomial.NewPolyOverFieldVar("x")
	x3 := x.Mul(x).Mul(x)
	negX3 := x3.Neg()

	// y^2 - x^3
	minPoly := polynomial.NewPolyOverFieldMonomial("y", polynomial.NewRationalOne(), 2)
	minPoly = minPoly.Add(polynomial.NewPolyOverFieldConst(polynomial.NewRationalFunc(negX3.ToPolyMV(), polynomial.NewPolyConst(big.NewRat(1, 1)))))

	ext := NewAlgebraicExtension(minPoly, "x", "y")

	// Compute Basis
	basis, err := ComputeIntegralBasis(ext)
	if err != nil {
		t.Fatalf("ComputeIntegralBasis failed: %v", err)
	}

	// Test 1: Integrate 1/x^3
	// f = 1/x^3
	// Expected integral: -1/2 * 1/x^2

	x3Rat := polynomial.NewRationalFunc(x3.ToPolyMV(), polynomial.NewPolyConst(big.NewRat(1, 1)))
	invX3 := x3Rat.Inv()
	f := NewAlgebraicFunction(polynomial.NewPolyOverFieldConst(invX3), ext)

	v, h, err := HermiteReduce(f, basis, nil)
	if err != nil {
		t.Fatalf("HermiteReduce failed: %v", err)
	}

	// Check h should be 0 (or simple poles, but here it's elementary rational)
	if !h.Rep.IsZero() {
		t.Errorf("Expected h=0, got %v", h)
	}

	// Check v = -1/2 * 1/x^2
	x2 := x.Mul(x)
	x2Rat := polynomial.NewRationalFunc(x2.ToPolyMV(), polynomial.NewPolyConst(big.NewRat(1, 1)))
	expectedVRep := x2Rat.Inv().Mul(polynomial.NewRationalConst(big.NewRat(-1, 2)))

	// Compare v.Rep and expectedVRep
	// v.Rep is PolyOverField.
	if v.Rep.Degree() != 0 {
		t.Errorf("Expected v degree 0 in y, got %d", v.Rep.Degree())
	}

	diff := v.Rep.Const.Sub(expectedVRep)
	if !diff.IsZero() {
		t.Errorf("Expected v = %v, got %v", expectedVRep, v.Rep.Const)
	}
}

func TestHermiteReduce_SqrtX3_Case2(t *testing.T) {
	// y^2 = x^3
	x := polynomial.NewPolyOverFieldVar("x")
	x3 := x.Mul(x).Mul(x)
	negX3 := x3.Neg()

	minPoly := polynomial.NewPolyOverFieldMonomial("y", polynomial.NewRationalOne(), 2)
	minPoly = minPoly.Add(polynomial.NewPolyOverFieldConst(polynomial.NewRationalFunc(negX3.ToPolyMV(), polynomial.NewPolyConst(big.NewRat(1, 1)))))

	ext := NewAlgebraicExtension(minPoly, "x", "y")
	basis, err := ComputeIntegralBasis(ext)
	if err != nil {
		t.Fatalf("ComputeIntegralBasis failed: %v", err)
	}

	// Test 2: Integrate 1/y^3
	// f = 1/y^3 = y / y^4 = y / x^6
	// Expected integral: -2/7 * 1/x^3.5 = -2/7 * 1/(x^3 * y) = -2/7 * y / x^4.5 ?
	// Wait, 1/x^3.5 = x^-3.5.
	// x^-3.5 * x^0.5 / x^0.5 = x^-3 / x^0.5 = 1/x^3 * 1/y ? No y=x^1.5.
	// x^-3.5 = x^-3.5 * y/y = x^-3.5 * y / x^1.5 = x^-5 * y ? No.
	// x^-3.5 = x^-3.5 * x^4 / x^4 = x^0.5 / x^4 = y / x^5 ? No y=x^1.5.
	// x^-3.5 = x^-5 * x^1.5 = x^-5 * y.
	// So expected is -2/7 * y / x^5.

	// Let's check: d/dx (y/x^5) = (y' x^5 - y 5x^4) / x^10
	// y' = 3/2 x^0.5 = 3/2 y/x.
	// num = 3/2 y/x * x^5 - 5 y x^4 = 3/2 y x^4 - 5 y x^4 = (1.5 - 5) y x^4 = -3.5 y x^4.
	// res = -3.5 y x^4 / x^10 = -3.5 y / x^6.
	// We want 1/y^3 = 1/x^4.5.
	// y/x^6 = x^1.5 / x^6 = x^-4.5. Correct.
	// So integral of 1/y^3 is -1/3.5 * y/x^5 = -2/7 * y/x^5.

	// Construct f = 1/y^3
	// y^3 = y * y^2 = y * x^3.
	// f = 1/(y x^3) = y / (y^2 x^3) = y / (x^3 x^3) = y / x^6.

	x6 := x3.Mul(x3)
	x6Rat := polynomial.NewRationalFunc(x6.ToPolyMV(), polynomial.NewPolyConst(big.NewRat(1, 1)))
	invX6 := x6Rat.Inv()

	// f = y * invX6
	yPoly := polynomial.NewPolyOverFieldMonomial("y", polynomial.NewRationalOne(), 1)
	f := NewAlgebraicFunction(yPoly, ext).Scale(invX6)

	v, h, err := HermiteReduce(f, basis, nil)
	if err != nil {
		t.Fatalf("HermiteReduce failed: %v", err)
	}

	if !h.Rep.IsZero() {
		t.Errorf("Expected h=0, got %v", h)
	}

	// Expected v = -2/7 * y / x^5
	x5 := x3.Mul(x).Mul(x)
	x5Rat := polynomial.NewRationalFunc(x5.ToPolyMV(), polynomial.NewPolyConst(big.NewRat(1, 1)))
	invX5 := x5Rat.Inv()

	coeff := polynomial.NewRationalConst(big.NewRat(-2, 7))
	expectedVRep := polynomial.NewPolyOverFieldMonomial("y", coeff.Mul(invX5), 1)

	// Compare v.Rep and expectedVRep
	// v.Rep should be monomial in y degree 1.
	if v.Rep.Degree() != 1 {
		t.Errorf("Expected v degree 1 in y, got %d", v.Rep.Degree())
	}

	// Check coefficient of y
	// v.Rep = c1 * y + c0
	// c0 should be 0
	if v.Rep.Const != nil && !v.Rep.Const.IsZero() {
		t.Errorf("Expected constant term 0, got %v", v.Rep.Const)
	}

	c1 := v.Rep.LeadingCoeff()
	diff := c1.Sub(expectedVRep.LeadingCoeff())
	if !diff.IsZero() {
		t.Errorf("Expected coeff %v, got %v", expectedVRep.LeadingCoeff(), c1)
	}
}
