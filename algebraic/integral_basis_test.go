package algebraic

import (
	"ferratica/polynomial"
	"math/big"
	"testing"
)

func TestComputeIntegralBasis_SqrtX3(t *testing.T) {
	// Example: K = k(x, y) where y^2 = x^3.
	// Minimal polynomial f(y) = y^2 - x^3.
	// Discriminant is 4*x^3 (or similar, depending on definition).
	// Singularity at x=0.
	// Integral basis should be 1, y/x? Or 1, y?
	// Wait, y^2 = x^3. y = x * sqrt(x).
	// Element y/x has (y/x)^2 = x^3/x^2 = x. Integral!
	// So y/x is integral.
	// Basis should be 1, y/x.

	// Setup f(y) = y^2 - x^3
	// Coeffs: 1*y^2 + 0*y + (-x^3)

	xVar := "x"
	yVar := "y"

	// -x^3
	x3 := polynomial.NewPolyOverFieldMonomial(xVar, polynomial.NewRationalOne(), 3)
	negX3 := x3.Neg()
	negX3Rat := polynomial.NewRationalFunc(negX3.ToPolyMV(), polynomial.NewPolyConst(big.NewRat(1, 1)))

	// 1*y^2
	// We need to construct PolyOverField in y.
	// Coeffs are RationalFuncs.

	f := polynomial.NewPolyOverFieldMonomial(yVar, polynomial.NewRationalOne(), 2)
	f = f.Add(polynomial.NewPolyOverFieldConst(negX3Rat))

	ext := NewAlgebraicExtension(f, xVar, yVar)

	basis, err := ComputeIntegralBasis(ext)
	if err != nil {
		t.Fatalf("ComputeIntegralBasis failed: %v", err)
	}

	if len(basis.Elements) != 2 {
		t.Errorf("Expected basis size 2, got %d", len(basis.Elements))
	}

	if basis.Degree != 2 {
		t.Fatalf("expected degree metadata to be 2, got %d", basis.Degree)
	}
	if basis.Discriminant == nil {
		t.Fatalf("expected discriminant to be recorded")
	}
	if len(basis.InfinityOrders) != 2 {
		t.Fatalf("expected 2 infinity orders, got %d", len(basis.InfinityOrders))
	}

	// Check elements
	// w1 should be 1
	// w2 should be y/x (or equivalent)

	t.Logf("Basis elements:")
	for i, elem := range basis.Elements {
		t.Logf("w_%d: %v", i, elem)
	}

	// Verify w2 is y/x
	w2 := basis.Elements[1]
	var yCoeff *polynomial.RationalFunc
	for term := w2.Rep.Head; term != nil; term = term.Next {
		if term.Exp == 1 {
			yCoeff = term.Coeff
			break
		}
	}
	if yCoeff == nil {
		t.Fatalf("w2 has no y term")
	}
	// Infinity metadata: first element has order 0, second is -1/2.
	if basis.InfinityOrders[0].Cmp(big.NewRat(0, 1)) != 0 {
		t.Fatalf("expected infinity order 0 for w1, got %v", basis.InfinityOrders[0])
	}
	expected := big.NewRat(-1, 2)
	if basis.InfinityOrders[1].Cmp(expected) != 0 {
		t.Fatalf("expected infinity order -1/2 for w2, got %v", basis.InfinityOrders[1])
	}

	if len(basis.InfinityAdjustments) != 2 {
		t.Fatalf("expected adjustments for both basis elements")
	}
	if basis.InfinityAdjustments[0] != 0 {
		t.Fatalf("unexpected adjustment for w1: %d", basis.InfinityAdjustments[0])
	}
	if basis.InfinityAdjustments[1] != 0 {
		t.Fatalf("expected no adjustment for w2 with fractional order, got %d", basis.InfinityAdjustments[1])
	}

	// Integral detection: w2 is integral, w2/x is not.
	ok, err := IsIntegral(basis, w2)
	if err != nil {
		t.Fatalf("IsIntegral failed for w2: %v", err)
	}
	if !ok {
		t.Fatalf("w2 should be integral in the basis")
	}

	xPoly := polynomial.NewPolyVar("x")
	invX := polynomial.NewRationalFunc(polynomial.NewPolyConst(big.NewRat(1, 1)), xPoly)
	nonIntegral := w2.Scale(invX)
	ok, err = IsIntegral(basis, nonIntegral)
	if err != nil {
		t.Fatalf("IsIntegral failed for nonIntegral: %v", err)
	}
	if ok {
		t.Fatalf("y/x^2 should not be integral over k[x]")
	}
}

// TestComputeIntegralBasis_CubicCusp tests a degree-3 extension y^3 = x^2.
// This exercises the full Trager algorithm (not the quadratic fast path).
// Expected integral basis: {1, y, y^2/x}
// Verification: (y^2/x)^3 = y^6/x^3 = (y^3)^2/x^3 = (x^2)^2/x^3 = x, which is integral.
func TestComputeIntegralBasis_CubicCusp(t *testing.T) {
	xVar := "x"
	yVar := "y"

	// Construct f(y) = y^3 - x^2
	// Coefficients: 1*y^3 + 0*y^2 + 0*y + (-x^2)

	// -x^2
	x2 := polynomial.NewPolyOverFieldMonomial(xVar, polynomial.NewRationalOne(), 2)
	negX2 := x2.Neg()
	negX2Rat := polynomial.NewRationalFunc(negX2.ToPolyMV(), polynomial.NewPolyConst(big.NewRat(1, 1)))

	// y^3
	f := polynomial.NewPolyOverFieldMonomial(yVar, polynomial.NewRationalOne(), 3)
	// + (-x^2)
	f = f.Add(polynomial.NewPolyOverFieldConst(negX2Rat))

	ext := NewAlgebraicExtension(f, xVar, yVar)

	basis, err := ComputeIntegralBasis(ext)
	if err != nil {
		t.Fatalf("ComputeIntegralBasis failed: %v", err)
	}

	// Should have 3 basis elements
	if len(basis.Elements) != 3 {
		t.Fatalf("Expected basis size 3, got %d", len(basis.Elements))
	}

	t.Logf("Basis elements for y^3 = x^2:")
	for i, elem := range basis.Elements {
		t.Logf("w_%d: %v", i, elem)
	}

	// Verify the basis elements are correct
	// w_0 should be 1
	// w_1 should be y (or equivalent)
	// w_2 should be y^2/x (or equivalent)

	// Check that the basis covers the expected integral closure
	// The element y^2/x should be expressible in the basis with polynomial coefficients.

	// Construct y^2/x
	y2 := polynomial.NewPolyOverFieldMonomial(yVar, polynomial.NewRationalOne(), 2)
	y2Func := NewAlgebraicFunction(y2, ext)

	xPoly := polynomial.NewPolyVar("x")
	invX := polynomial.NewRationalFunc(polynomial.NewPolyConst(big.NewRat(1, 1)), xPoly)
	y2OverX := y2Func.Scale(invX)

	// y^2/x should be integral
	isInt, err := IsIntegral(basis, y2OverX)
	if err != nil {
		t.Fatalf("IsIntegral failed for y^2/x: %v", err)
	}
	if !isInt {
		t.Errorf("y^2/x should be integral in the basis for y^3 = x^2")
	}

	// y^2/x^2 should NOT be integral
	invX2 := polynomial.NewRationalFunc(polynomial.NewPolyConst(big.NewRat(1, 1)), xPoly.Mul(xPoly))
	y2OverX2 := y2Func.Scale(invX2)

	isInt, err = IsIntegral(basis, y2OverX2)
	if err != nil {
		t.Fatalf("IsIntegral failed for y^2/x^2: %v", err)
	}
	if isInt {
		t.Errorf("y^2/x^2 should NOT be integral in the basis for y^3 = x^2")
	}

	// Also check y/x is NOT integral (it's not in the integral closure)
	y1 := polynomial.NewPolyOverFieldMonomial(yVar, polynomial.NewRationalOne(), 1)
	y1Func := NewAlgebraicFunction(y1, ext)
	yOverX := y1Func.Scale(invX)

	isInt, err = IsIntegral(basis, yOverX)
	if err != nil {
		t.Fatalf("IsIntegral failed for y/x: %v", err)
	}
	if isInt {
		t.Errorf("y/x should NOT be integral in the basis for y^3 = x^2")
	}
}
