package polynomial

import (
	"math/big"
	"testing"
)

// ============================================================================
// Phase 1 Tests: Quadratic Norm-Based Residue Reduction
// ============================================================================

// TestQuadraticResultantFormula verifies the norm formula for quadratic extensions:
// R(z) = (n₀ - z·g₀)² - (n₁ - z·g₁)²·f
func TestQuadraticResultantFormula(t *testing.T) {
	// Test case: Simple coefficients
	// n0 = 1, n1 = 0, g0 = 1, g1 = 0, f = x
	// R(z) = (1 - z)² - 0 = 1 - 2z + z²
	n0 := NewRationalConst(big.NewRat(1, 1))
	n1 := NewRationalZero()
	g0 := NewRationalConst(big.NewRat(1, 1))
	g1 := NewRationalZero()
	f := NewRationalFunc(NewPolyVar("x"), polyOne)

	C0, C1, C2 := computeQuadraticResultant(n0, n1, g0, g1, f)

	// C0 = n0² - n1²f = 1 - 0 = 1
	if !C0.IsOne() {
		t.Errorf("C0: expected 1, got %s", C0)
	}

	// C1 = 2(n1·g1·f - n0·g0) = 2(0 - 1) = -2
	expected := big.NewRat(-2, 1)
	if rat, ok := rationalFuncAsRat(C1); !ok || rat.Cmp(expected) != 0 {
		t.Errorf("C1: expected -2, got %s", C1)
	}

	// C2 = g0² - g1²f = 1 - 0 = 1
	if !C2.IsOne() {
		t.Errorf("C2: expected 1, got %s", C2)
	}
}

// TestQuadraticResultantWithRadicand verifies the formula when f is non-trivial:
// For t² = x, Num = 1, Den = t (so n0=0, n1=0 from Num, d0=0, d1=1 from Den)
func TestQuadraticResultantWithRadicand(t *testing.T) {
	// n0 = 1, n1 = 1, g0 = 0, g1 = 1, f = 2
	// R(z) = (1 - 0)² - (1 - z)²·2 = 1 - 2(1 - 2z + z²) = 1 - 2 + 4z - 2z² = -1 + 4z - 2z²
	n0 := NewRationalConst(big.NewRat(1, 1))
	n1 := NewRationalConst(big.NewRat(1, 1))
	g0 := NewRationalZero()
	g1 := NewRationalConst(big.NewRat(1, 1))
	f := NewRationalConst(big.NewRat(2, 1))

	C0, C1, C2 := computeQuadraticResultant(n0, n1, g0, g1, f)

	// C0 = n0² - n1²f = 1 - 2 = -1
	expectedC0 := big.NewRat(-1, 1)
	if rat, ok := rationalFuncAsRat(C0); !ok || rat.Cmp(expectedC0) != 0 {
		t.Errorf("C0: expected -1, got %s", C0)
	}

	// C1 = 2(n1·g1·f - n0·g0) = 2(1·1·2 - 0) = 4
	expectedC1 := big.NewRat(4, 1)
	if rat, ok := rationalFuncAsRat(C1); !ok || rat.Cmp(expectedC1) != 0 {
		t.Errorf("C1: expected 4, got %s", C1)
	}

	// C2 = g0² - g1²f = 0 - 1·2 = -2
	expectedC2 := big.NewRat(-2, 1)
	if rat, ok := rationalFuncAsRat(C2); !ok || rat.Cmp(expectedC2) != 0 {
		t.Errorf("C2: expected -2, got %s", C2)
	}
}

// ============================================================================
// Phase 2 Tests: General Radical Extension (n > 2)
// ============================================================================

// TestComputeRadicalDerivative verifies the derivative computation in radical extensions:
// D(t) = D(f)/(n·t^(n-1)) = t·D(f)/(n·f) for t^n = f
func TestComputeRadicalDerivative(t *testing.T) {
	// For t² = x, D(t) = 1/(2t) = t/(2x)
	// D(t) = derivative factor is G = D(x)/(2x) = 1/(2x)
	// For P = t (degree 1), D(P) = D(1)·t + 1·1·t·G = 0 + t/(2x) = t/(2x)

	// Create P = t as PolyOverField
	tVar := "t"
	P := NewPolyOverFieldMonomial(tVar, NewRationalOne(), 1)

	// f = x
	f := NewRationalFunc(NewPolyVar("x"), polyOne)

	// D is standard d/dx
	D := CreateBaseDiffOperator("x")

	result, err := computeRadicalDerivative(P, D, f, 2)
	if err != nil {
		t.Fatalf("computeRadicalDerivative failed: %v", err)
	}

	// Result should be t/(2x), i.e., degree 1 in t with coefficient 1/(2x)
	if result.Degree() != 1 {
		t.Errorf("Expected degree 1, got %d", result.Degree())
	}

	// The coefficient of t^1 should be 1/(2x)
	lc := result.LeadingCoeff()
	if lc == nil {
		t.Fatal("Leading coefficient is nil")
	}

	// Check: lc should equal 1/(2x)
	expected := NewRationalFunc(polyOne, NewPolyVar("x").Mul(NewPolyConst(big.NewRat(2, 1))))
	diff := lc.Sub(expected)
	if !diff.IsZero() {
		t.Errorf("Expected coefficient 1/(2x), got %s", lc)
	}
}

// TestPolyMVToPolyOverFieldByVar verifies variable reinterpretation
func TestPolyMVToPolyOverFieldByVar(t *testing.T) {
	// Test: x*z + x² should become (x)*z + (x²) when viewed in z
	xVar := NewPolyVar("x")
	zVar := NewPolyVar("z")

	// Build x*z + x²
	xz := xVar.Mul(zVar)
	x2 := xVar.Mul(xVar)
	poly := xz.Add(x2)

	result, err := polyMVToPolyOverFieldByVar(poly, "z")
	if err != nil {
		t.Fatalf("polyMVToPolyOverFieldByVar failed: %v", err)
	}

	// Should be degree 1 in z
	if result.Degree() != 1 {
		t.Errorf("Expected degree 1 in z, got %d", result.Degree())
	}

	// Leading coefficient should be x
	lc := result.LeadingCoeff()
	if lc == nil || lc.Num.String() != "x" {
		t.Errorf("Expected leading coeff x, got %s", lc)
	}

	// Constant term should be x²
	constTerm := result.Const
	if constTerm == nil || constTerm.Num.String() != "x^2" {
		t.Errorf("Expected constant term x², got %s", constTerm)
	}
}

// TestPolyHasVariable checks variable detection
func TestPolyHasVariable(t *testing.T) {
	x := NewPolyVar("x")
	y := NewPolyVar("y")

	// x*y + x
	poly := x.Mul(y).Add(x)

	if !polyHasVariable(poly, "x") {
		t.Error("Expected poly to contain x")
	}
	if !polyHasVariable(poly, "y") {
		t.Error("Expected poly to contain y")
	}
	if polyHasVariable(poly, "z") {
		t.Error("Expected poly to NOT contain z")
	}

	// Constant
	c := NewPolyConst(big.NewRat(5, 1))
	if polyHasVariable(c, "x") {
		t.Error("Constant should not contain x")
	}
}

// ============================================================================
// Phase 3 Tests: Discriminant Computation
// ============================================================================

// TestDiscriminantQuadratic verifies discriminant of y² + by + c
// Disc(y² + by + c) = b² - 4c
func TestDiscriminantQuadratic(t *testing.T) {
	// P = y² - 2 (minimal poly for √2)
	// Disc = 0² - 4(-2) = 8
	yVar := "y"

	// Build y² - 2 as PolyOverField
	y2 := NewPolyOverFieldMonomial(yVar, NewRationalOne(), 2)
	minusTwo := NewPolyOverFieldConst(NewRationalConst(big.NewRat(-2, 1)))
	P := y2.Add(minusTwo)

	disc, err := ComputeDiscriminant(P)
	if err != nil {
		t.Fatalf("ComputeDiscriminant failed: %v", err)
	}

	// Expected: 8
	expected := big.NewRat(8, 1)
	if rat, ok := rationalFuncAsRat(disc); !ok || rat.Cmp(expected) != 0 {
		t.Errorf("Expected discriminant 8, got %s", disc)
	}
}

// TestDiscriminantCubic verifies discriminant computation for y³ + c
// Our formula: Disc = (-1)^(n(n-1)/2) * Res(P, P') / lc(P)
// For y³ - 2: Res(y³ - 2, 3y²) / 1 with sign correction gives 18
func TestDiscriminantCubic(t *testing.T) {
	yVar := "y"

	// Build y³ - 2
	y3 := NewPolyOverFieldMonomial(yVar, NewRationalOne(), 3)
	minusTwo := NewPolyOverFieldConst(NewRationalConst(big.NewRat(-2, 1)))
	P := y3.Add(minusTwo)

	disc, err := ComputeDiscriminant(P)
	if err != nil {
		t.Fatalf("ComputeDiscriminant failed: %v", err)
	}

	// Classical discriminant for y^3 - 2 is -27*2^2 = -108.
	expected := big.NewRat(-108, 1)
	if rat, ok := rationalFuncAsRat(disc); !ok || rat.Cmp(expected) != 0 {
		t.Errorf("Expected discriminant -108, got %s", disc)
	}
}

// TestDiscriminantWithVariable tests discriminant when coefficients contain x
// P = y² - x should have discriminant 4x
func TestDiscriminantWithVariable(t *testing.T) {
	yVar := "y"

	// Build y² - x
	y2 := NewPolyOverFieldMonomial(yVar, NewRationalOne(), 2)
	x := NewRationalFunc(NewPolyVar("x"), polyOne)
	minusX := NewPolyOverFieldConst(x.Neg())
	P := y2.Add(minusX)

	disc, err := ComputeDiscriminant(P)
	if err != nil {
		t.Fatalf("ComputeDiscriminant failed: %v", err)
	}

	// Expected: 4x (since b=0, c=-x, disc = 0² - 4(-x) = 4x)
	// Check that disc = 4*x
	expectedNum := NewPolyVar("x").Mul(NewPolyConst(big.NewRat(4, 1)))
	expected := NewRationalFunc(expectedNum, polyOne)

	diff := disc.Sub(expected)
	if !diff.IsZero() {
		t.Errorf("Expected discriminant 4x, got %s", disc)
	}
}
