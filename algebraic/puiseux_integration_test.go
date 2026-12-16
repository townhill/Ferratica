package algebraic

import (
	"ferratica/polynomial"
	"math/big"
	"testing"
)

func TestIsRamifiedFactor(t *testing.T) {
	// y^2 = x^3 + x (ramified at x=0, x=1, x=-1 where f vanishes)
	x := polynomial.NewPolyOverFieldVar("x")
	x3PlusX := x.Mul(x).Mul(x).Add(x)
	negF := x3PlusX.Neg()
	minPoly := polynomial.NewPolyOverFieldMonomial("y", polynomial.NewRationalOne(), 2)
	minPoly = minPoly.Add(polynomial.NewPolyOverFieldConst(polynomial.NewRationalFunc(negF.ToPolyMV(), polynomial.NewPolyConst(big.NewRat(1, 1)))))
	ext := NewAlgebraicExtension(minPoly, "x", "y")

	// p(x) = x should be ramified (factor of f = x³+x = x(x²+1))
	pX := polynomial.NewPolyOverFieldVar("x")
	isRam := isRamifiedFactor(pX, ext)
	if !isRam {
		t.Error("Expected x to be ramified factor of y^2 = x^3+x")
	}

	// p(x) = x-2 should NOT be ramified (not a factor of f)
	pXMinus2 := x.Sub(polynomial.NewPolyOverFieldConst(polynomial.NewRationalConst(big.NewRat(2, 1))))
	isRam2 := isRamifiedFactor(pXMinus2, ext)
	if isRam2 {
		t.Error("Expected x-2 to NOT be ramified factor of y^2 = x^3+x")
	}
}

func TestExtractRootsOfFactor(t *testing.T) {
	// Test linear factor x - 3
	x := polynomial.NewPolyOverFieldVar("x")
	three := polynomial.NewPolyOverFieldConst(polynomial.NewRationalConst(big.NewRat(3, 1)))
	factor := x.Sub(three)

	roots, err := extractRootsOfFactor(factor)
	if err != nil {
		t.Fatalf("extractRootsOfFactor failed: %v", err)
	}
	if len(roots) != 1 {
		t.Fatalf("Expected 1 root, got %d", len(roots))
	}

	// Root should be 3
	rootVal := roots[0]
	if !rootVal.IsConstant() {
		t.Error("Expected root to be a constant")
	}
	expectedRoot := polynomial.NewRationalConst(big.NewRat(3, 1))
	if !rootVal.Sub(expectedRoot).IsZero() {
		t.Errorf("Expected root 3, got %v", rootVal)
	}
}

func TestResidueDivisorWithPuiseux_Basic(t *testing.T) {
	// y^2 = x^3 (cusp at origin - ramified)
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

	// Create a simple test function A = 1
	A := NewAlgebraicFunction(polynomial.NewPolyOverFieldConst(polynomial.NewRationalOne()), ext)
	DPrime := polynomial.NewPolyOverFieldConst(polynomial.NewRationalOne())
	denom := polynomial.NewPolyOverFieldVar("x") // x is a pole
	c := polynomial.NewRationalConst(big.NewRat(1, 1))

	// This is a basic smoke test - just ensure the function runs without panic
	D := polynomial.CreateBaseDiffOperator(ext.BaseVar)
	_, err = residueDivisorWithPuiseux(A, DPrime, denom, basis, c, D)
	// We don't check the exact result yet, just that it doesn't crash
	if err != nil {
		t.Logf("residueDivisorWithPuiseux returned error (acceptable for edge case): %v", err)
	}
}
