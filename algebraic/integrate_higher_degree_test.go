package algebraic

import (
	"ferratica/polynomial"
	"math/big"
	"testing"
)

// TestCubeRootSimple tests integration over y³ = x (cube root of x).
// ∫ y dx = (3/4) x·y where y = x^(1/3)
// Verification: D[(3/4)xy] = (3/4)[y + x·y'/3] = (3/4)[y + x·(1/(3y²))]
//
//	= (3/4)[y + x/(3y²)] = (3/4)y[1 + x/(3y³)] = (3/4)y[1 + x/(3x)] = (3/4)y·(4/3) = y ✓
func TestCubeRootSimple(t *testing.T) {
	// Create extension y³ = x
	// Minimal polynomial: y³ - x = 0
	baseVar := "x"
	extVar := "y"

	// y³ term
	one := polynomial.NewRationalOne()
	y3 := polynomial.NewPolyOverFieldMonomial(extVar, one, 3)

	// -x term (constant in y)
	xPoly := polynomial.NewPolyVar(baseVar)
	xRat := polynomial.NewRationalFunc(xPoly, polynomial.NewPolyConst(big.NewRat(1, 1)))
	negX := polynomial.NewPolyOverFieldConst(xRat.Neg())

	minPoly := y3.Add(negX)

	ext := &AlgebraicExtension{
		BaseVar:     baseVar,
		ExtVar:      extVar,
		MinimalPoly: minPoly,
	}

	// Integrand: f = y
	fRep := polynomial.NewPolyOverFieldMonomial(extVar, one, 1)
	f := NewAlgebraicFunction(fRep, ext)

	// Create derivation D where D(x) = 1
	D := &polynomial.DiffOperator{
		VarDeriv: map[string]*polynomial.RationalFunc{
			baseVar: polynomial.NewRationalOne(),
		},
	}

	// Integrate
	result, err := integratePolynomialInExtensionGeneral(f, D)
	if err != nil {
		t.Fatalf("integratePolynomialInExtensionGeneral failed: %v", err)
	}

	if result == nil || result.RationalPart.Rep == nil {
		t.Fatal("Expected non-nil result")
	}

	// Expected: (3/4) x·y
	// Result should have a y term with coefficient (3/4)x
	t.Logf("Result: %v", result.RationalPart.Rep)

	// Verify the result has a y¹ term
	if result.RationalPart.Rep.Head == nil || result.RationalPart.Rep.Head.Exp != 1 {
		t.Errorf("Expected y¹ term, got: %v", result.RationalPart.Rep)
	}

	// Check coefficient is (3/4)x
	coeff := result.RationalPart.Rep.Head.Coeff
	if coeff == nil {
		t.Fatal("Expected non-nil coefficient")
	}
	t.Logf("Coefficient of y: %v", coeff)

	// The coefficient should be (3/4)*x
	// Check numerator is proportional to x
	if coeff.Num.Degree() != 1 {
		t.Errorf("Expected coefficient numerator degree 1, got %d", coeff.Num.Degree())
	}
}

// TestFourthRootSimple tests integration over y⁴ = x (fourth root of x).
// ∫ y dx = (4/5) x·y where y = x^(1/4)
func TestFourthRootSimple(t *testing.T) {
	baseVar := "x"
	extVar := "y"

	one := polynomial.NewRationalOne()
	y4 := polynomial.NewPolyOverFieldMonomial(extVar, one, 4)

	xPoly := polynomial.NewPolyVar(baseVar)
	xRat := polynomial.NewRationalFunc(xPoly, polynomial.NewPolyConst(big.NewRat(1, 1)))
	negX := polynomial.NewPolyOverFieldConst(xRat.Neg())

	minPoly := y4.Add(negX)

	ext := &AlgebraicExtension{
		BaseVar:     baseVar,
		ExtVar:      extVar,
		MinimalPoly: minPoly,
	}

	fRep := polynomial.NewPolyOverFieldMonomial(extVar, one, 1)
	f := NewAlgebraicFunction(fRep, ext)

	D := &polynomial.DiffOperator{
		VarDeriv: map[string]*polynomial.RationalFunc{
			baseVar: polynomial.NewRationalOne(),
		},
	}

	result, err := integratePolynomialInExtensionGeneral(f, D)
	if err != nil {
		t.Fatalf("integratePolynomialInExtensionGeneral failed: %v", err)
	}

	if result == nil || result.RationalPart.Rep == nil {
		t.Fatal("Expected non-nil result")
	}

	t.Logf("Result for y⁴=x: %v", result.RationalPart.Rep)

	// Verify the result has a y¹ term
	if result.RationalPart.Rep.Head == nil || result.RationalPart.Rep.Head.Exp != 1 {
		t.Errorf("Expected y¹ term, got: %v", result.RationalPart.Rep)
	}

	// Coefficient should be (4/5)*x
	coeff := result.RationalPart.Rep.Head.Coeff
	if coeff == nil {
		t.Fatal("Expected non-nil coefficient")
	}
	t.Logf("Coefficient of y: %v", coeff)
}

// TestIsSimpleRadicalBaseX tests the helper function for detecting y^n = x patterns.
func TestIsSimpleRadicalBaseX(t *testing.T) {
	baseVar := "x"
	extVar := "y"
	one := polynomial.NewRationalOne()

	tests := []struct {
		name     string
		degree   int
		expected bool
	}{
		{"y³ = x", 3, true},
		{"y⁴ = x", 4, true},
		{"y⁵ = x", 5, true},
	}

	for _, tt := range tests {
		t.Run(tt.name, func(t *testing.T) {
			// Build y^n - x
			yn := polynomial.NewPolyOverFieldMonomial(extVar, one, tt.degree)
			xPoly := polynomial.NewPolyVar(baseVar)
			xRat := polynomial.NewRationalFunc(xPoly, polynomial.NewPolyConst(big.NewRat(1, 1)))
			negX := polynomial.NewPolyOverFieldConst(xRat.Neg())
			minPoly := yn.Add(negX)

			ext := &AlgebraicExtension{
				BaseVar:     baseVar,
				ExtVar:      extVar,
				MinimalPoly: minPoly,
			}

			got := isSimpleRadicalBaseX(minPoly, ext)
			if got != tt.expected {
				t.Errorf("isSimpleRadicalBaseX() = %v, want %v", got, tt.expected)
			}
		})
	}
}

// TestQuadraticDelegation verifies that degree ≤ 2 still uses the existing handler.
func TestQuadraticDelegation(t *testing.T) {
	baseVar := "x"
	extVar := "y"
	one := polynomial.NewRationalOne()

	// y² = x (square root)
	y2 := polynomial.NewPolyOverFieldMonomial(extVar, one, 2)
	xPoly := polynomial.NewPolyVar(baseVar)
	xRat := polynomial.NewRationalFunc(xPoly, polynomial.NewPolyConst(big.NewRat(1, 1)))
	negX := polynomial.NewPolyOverFieldConst(xRat.Neg())
	minPoly := y2.Add(negX)

	ext := &AlgebraicExtension{
		BaseVar:     baseVar,
		ExtVar:      extVar,
		MinimalPoly: minPoly,
	}

	fRep := polynomial.NewPolyOverFieldMonomial(extVar, one, 1)
	f := NewAlgebraicFunction(fRep, ext)

	D := &polynomial.DiffOperator{
		VarDeriv: map[string]*polynomial.RationalFunc{
			baseVar: polynomial.NewRationalOne(),
		},
	}

	// Should delegate to existing quadratic handler
	result, err := integratePolynomialInExtensionGeneral(f, D)
	if err != nil {
		t.Fatalf("integratePolynomialInExtensionGeneral for quadratic failed: %v", err)
	}

	t.Logf("Quadratic (y²=x) result: %v", result.RationalPart.Rep)
}
