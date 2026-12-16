package algebraic

import (
	"math/big"
	"testing"

	"ferratica/polynomial"
)

// TestIntegrateNonZeroA tests the case where f = A + B*y with A ≠ 0.
// For example, integrating (1 + y) where y^2 = x gives ∫(1 + sqrt(x)) dx = x + (2/3)*x^(3/2).
func TestIntegrateNonZeroA(t *testing.T) {
	// Build extension y^2 = x (simple sqrt(x))
	xPoly := polynomial.NewPolyVar("x")
	negX := xPoly.Neg()
	xRat := polynomial.NewRationalFunc(negX, polynomial.NewPolyConst(big.NewRat(1, 1)))

	// Minimal polynomial: y^2 - x = 0  (y^2 + (-x))
	minPoly := polynomial.NewPolyOverFieldMonomial("y", polynomial.NewRationalOne(), 2)
	minPoly = minPoly.Add(polynomial.NewPolyOverFieldConst(xRat))

	ext := NewAlgebraicExtension(minPoly, "x", "y")

	// Differential operator D = d/dx
	D := &polynomial.DiffOperator{
		VarDeriv: map[string]*polynomial.RationalFunc{
			"x": polynomial.NewRationalOne(), // D(x) = 1
		},
	}

	// Test 1: f = 1 (constant, A=1, B=0)
	// ∫ 1 dx = x
	t.Run("ConstantOnly", func(t *testing.T) {
		fRep := polynomial.NewPolyOverFieldConst(polynomial.NewRationalOne())
		f := NewAlgebraicFunction(fRep, ext)

		result, err := integrateQuadraticPolynomial(f, ext, D, nil)
		if err != nil {
			t.Fatalf("integrateQuadraticPolynomial failed: %v", err)
		}
		if result == nil {
			t.Fatal("Expected non-nil result for ∫1 dx")
		}

		// Check result
		algRes, err := convertPolynomialIntegrationResult(result, ext)
		if err != nil {
			t.Fatalf("convertPolynomialIntegrationResult failed: %v", err)
		}

		// Result should be x (constant term, no y)
		t.Logf("∫ 1 dx = %v", algRes.RationalPart.Rep)
		if algRes.RationalPart.Rep.Degree() != 0 {
			t.Errorf("Expected degree 0 in y, got %d", algRes.RationalPart.Rep.Degree())
		}
	})

	// Test 2: f = x (polynomial in base, A=x, B=0)
	// ∫ x dx = x^2/2
	t.Run("PolynomialInBase", func(t *testing.T) {
		xRatCoeff := polynomial.NewRationalFunc(polynomial.NewPolyVar("x"), polynomial.NewPolyConst(big.NewRat(1, 1)))
		fRep := polynomial.NewPolyOverFieldConst(xRatCoeff)
		f := NewAlgebraicFunction(fRep, ext)

		result, err := integrateQuadraticPolynomial(f, ext, D, nil)
		if err != nil {
			t.Fatalf("integrateQuadraticPolynomial failed: %v", err)
		}
		if result == nil {
			t.Fatal("Expected non-nil result for ∫x dx")
		}

		// Check result
		algRes, err := convertPolynomialIntegrationResult(result, ext)
		if err != nil {
			t.Fatalf("convertPolynomialIntegrationResult failed: %v", err)
		}

		// Result should be x^2/2 (no y term)
		t.Logf("∫ x dx = %v", algRes.RationalPart.Rep)
		if algRes.RationalPart.Rep.Degree() != 0 {
			t.Errorf("Expected degree 0 in y, got %d", algRes.RationalPart.Rep.Degree())
		}
	})
}
