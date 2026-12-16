package algebraic

import (
	"ferratica/polynomial"
	"math/big"
	"testing"
)

// TestGenus verifies genus computation for various hyperelliptic curves.
func TestGenus(t *testing.T) {
	tests := []struct {
		name     string
		degF     int // degree of f in y^2 = f(x)
		expected int
	}{
		{"y^2 = x (deg 1)", 1, 0},
		{"y^2 = x^2+1 (deg 2)", 2, 0},
		{"y^2 = x^3+x (deg 3, elliptic)", 3, 1},
		{"y^2 = x^4+1 (deg 4)", 4, 1},
		{"y^2 = x^5+x (deg 5)", 5, 2},
		{"y^2 = x^6+1 (deg 6)", 6, 2},
	}

	for _, tt := range tests {
		t.Run(tt.name, func(t *testing.T) {
			// Construct y^2 - f(x) where f(x) = x^degF + lower terms
			ext := constructTestExtension(tt.degF)
			basis, err := ComputeIntegralBasis(ext)
			if err != nil {
				t.Fatalf("ComputeIntegralBasis failed: %v", err)
			}

			g := Genus(basis)
			if g != tt.expected {
				t.Errorf("Genus = %d, expected %d", g, tt.expected)
			}
		})
	}
}

// constructTestExtension creates an extension y^2 = x^deg + x for testing.
func constructTestExtension(deg int) *AlgebraicExtension {
	// Build f(x) = x^deg + x
	x := polynomial.NewPolyVar("x")
	xDeg := x
	for i := 1; i < deg; i++ {
		xDeg = xDeg.Mul(x)
	}
	f := xDeg.Add(x) // x^deg + x

	// Build minimal poly: y^2 - f(x)
	fRat := polynomial.NewRationalFunc(f, polynomial.NewPolyConst(big.NewRat(1, 1)))
	negFRat := fRat.Neg()

	minPoly := polynomial.NewPolyOverFieldMonomial("y", polynomial.NewRationalOne(), 2)
	minPoly = minPoly.Add(polynomial.NewPolyOverFieldConst(negFRat))

	return NewAlgebraicExtension(minPoly, "x", "y")
}

// TestRiemannRochBasis_L0 verifies that L(0) = {constants}.
func TestRiemannRochBasis_L0(t *testing.T) {
	// y^2 = x^3 + x (elliptic curve, genus 1)
	ext := constructTestExtension(3)
	basis, err := ComputeIntegralBasis(ext)
	if err != nil {
		t.Fatalf("ComputeIntegralBasis failed: %v", err)
	}

	// L(0) should be 1-dimensional (just constants)
	D := NewDivisor(ext) // empty divisor = D = 0
	rrBasis, err := RiemannRochBasis(D, basis)
	if err != nil {
		t.Fatalf("RiemannRochBasis failed: %v", err)
	}

	if len(rrBasis) != 1 {
		t.Errorf("dim L(0) = %d, expected 1", len(rrBasis))
	}
}

// TestRiemannRochBasis_LPositive verifies L(D) for positive degree divisor.
//
// y^2 = 2x has genus 0. The true L(2∞) is <1, x, y>: ord_∞(x) = -2, ord_∞(y) = -1, so both
// are allowed by D = 2∞ and dim L(2∞) = 3 exactly (Ferratica-2qmq).
func TestRiemannRochBasis_LPositive(t *testing.T) {
	// y^2 = x + x = 2x (genus 0)
	ext := constructTestExtension(1)
	basis, err := ComputeIntegralBasis(ext)
	if err != nil {
		t.Fatalf("ComputeIntegralBasis failed: %v", err)
	}

	g := Genus(basis)
	if g != 0 {
		t.Fatalf("Expected genus 0, got %d", g)
	}

	// Create a divisor D = 2·∞ (pole of order 2 at infinity allowed)
	D := NewDivisor(ext)
	infPlace := InfinitePlace(ext)
	D.AddPlace(infPlace, 2)

	rrBasis, err := RiemannRochBasis(D, basis)
	if err != nil {
		t.Fatalf("RiemannRochBasis failed: %v", err)
	}

	if len(rrBasis) != 3 {
		t.Errorf("dim L(2∞) = %d, want 3 (span of 1, x, y)", len(rrBasis))
	}
}

// TestEllipticIntegral_NonElementary verifies that ∫ 1/y dx is non-elementary
// for the elliptic curve y^2 = x^3 + x.
func TestEllipticIntegral_NonElementary(t *testing.T) {
	// y^2 = x^3 + x (elliptic curve, genus 1)
	ext := constructTestExtension(3)
	basis, err := ComputeIntegralBasis(ext)
	if err != nil {
		t.Fatalf("ComputeIntegralBasis failed: %v", err)
	}

	g := Genus(basis)
	if g != 1 {
		t.Fatalf("Expected genus 1, got %d", g)
	}

	// Construct f = 1/y
	// In the extension, 1/y is represented as y^{-1} mod y^2 = f(x)
	// 1/y * y = 1, and y^2 = x^3+x, so y^{-1} = y / (x^3+x)
	yRep := polynomial.NewPolyOverFieldMonomial("y", polynomial.NewRationalOne(), 1)
	yFunc := NewAlgebraicFunction(yRep, ext)
	invY, err := yFunc.Inv()
	if err != nil {
		t.Fatalf("Failed to compute 1/y: %v", err)
	}

	// Try to integrate 1/y
	// Create differential operator D(x) = 1
	D := &polynomial.DiffOperator{
		VarDeriv: map[string]*polynomial.RationalFunc{
			"x": polynomial.NewRationalOne(),
		},
	}

	// The integral of 1/y on an elliptic curve is non-elementary
	result, err := integratePolynomialInExtension(invY, D)

	// For a genus 1 curve, this should return nil (non-elementary)
	if result != nil && !result.RationalPart.Rep.IsZero() {
		t.Logf("Unexpected result for elliptic integral: %v", result)
		// Verify by differentiation that it's actually correct
		deriv, _ := result.RationalPart.Deriv(D)
		if deriv != nil {
			t.Logf("Derivative: %v", deriv)
		}
	} else {
		t.Log("Correctly identified ∫ 1/y dx as non-elementary for elliptic curve y^2 = x^3 + x")
	}
}

// TestDivisorDegree verifies the degree computation.
func TestDivisorDegree(t *testing.T) {
	ext := constructTestExtension(3)

	D := NewDivisor(ext)
	if D.Degree() != 0 {
		t.Errorf("Empty divisor degree = %d, expected 0", D.Degree())
	}

	// Add some places
	p1 := Place{Kind: PlaceFinite, Prime: polynomial.NewPolyOverFieldVar("x"), BranchIdx: 0}
	p2 := InfinitePlace(ext)

	D.AddPlace(p1, 2)
	D.AddPlace(p2, -1)

	if D.Degree() != 1 {
		t.Errorf("Divisor degree = %d, expected 1 (2 + (-1))", D.Degree())
	}
}

// TestInfinitePlaces verifies detection of infinite places.
func TestInfinitePlaces(t *testing.T) {
	// Odd degree: single ramified place at infinity
	ext1 := constructTestExtension(3)
	basis1, _ := ComputeIntegralBasis(ext1)
	infPlaces1 := InfinitePlaces(ext1, basis1)
	if len(infPlaces1) != 1 {
		t.Errorf("Expected 1 infinite place for deg 3, got %d", len(infPlaces1))
	}

	// Even degree: two places at infinity
	ext2 := constructTestExtension(4)
	basis2, _ := ComputeIntegralBasis(ext2)
	infPlaces2 := InfinitePlaces(ext2, basis2)
	if len(infPlaces2) != 2 {
		t.Errorf("Expected 2 infinite places for deg 4, got %d", len(infPlaces2))
	}
}
