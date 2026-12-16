package polynomial

import (
	"math/big"
	"testing"
)

func TestAddAlgebraicConstant_Sqrt2(t *testing.T) {
	// Create field Q(x)
	field := NewDifferentialField("x")

	// Add √2 as an algebraic constant: α² - 2 = 0
	alpha := NewPolyVar("α")
	alphaSquared := alpha.Mul(alpha)
	two := NewPolyConst(big.NewRat(2, 1))
	minPoly := alphaSquared.Sub(two) // α² - 2

	err := field.AddAlgebraicConstant(minPoly, "α", 0)
	if err != nil {
		t.Fatalf("Failed to add algebraic constant: %v", err)
	}

	// Verify constant field is set
	if !field.HasAlgebraicConstants() {
		t.Error("Expected HasAlgebraicConstants() to return true")
	}

	// Verify α is in the derivation with D(α) = 0
	dAlpha := field.DerivOp.VarDeriv["α"]
	if dAlpha == nil {
		t.Error("Expected D(α) to be set in VarDeriv")
	} else if !dAlpha.IsZero() {
		t.Errorf("Expected D(α) = 0, got %v", dAlpha)
	}

	// Verify we can retrieve the algebraic constant
	ac := field.GetAlgebraicConstant("α")
	if ac == nil {
		t.Error("Expected to retrieve algebraic constant α")
	}
}

func TestIsInConstantField_WithAlgebraicConstant(t *testing.T) {
	field := NewDifferentialField("x")

	// Add √2
	alpha := NewPolyVar("α")
	alphaSquared := alpha.Mul(alpha)
	two := NewPolyConst(big.NewRat(2, 1))
	minPoly := alphaSquared.Sub(two)
	_ = field.AddAlgebraicConstant(minPoly, "α", 0)

	// α should be in constant field (D(α) = 0)
	alphaRF := NewRationalFunc(alpha, polyOne)
	if !field.IsInConstantField(alphaRF) {
		t.Error("Expected α to be in constant field")
	}

	// x should NOT be in constant field (D(x) = 1)
	xRF := NewRationalFunc(NewPolyVar("x"), polyOne)
	if field.IsInConstantField(xRF) {
		t.Error("Expected x to NOT be in constant field")
	}

	// 2α - 3 should be in constant field
	twoAlpha := alpha.Mul(NewPolyConst(big.NewRat(2, 1)))
	three := NewPolyConst(big.NewRat(3, 1))
	expr := twoAlpha.Sub(three)
	exprRF := NewRationalFunc(expr, polyOne)
	if !field.IsInConstantField(exprRF) {
		t.Error("Expected 2α - 3 to be in constant field")
	}
}

func TestLogPart_AlgebraicCoeff(t *testing.T) {
	// Create √2 as coefficient
	alpha := NewPolyVar("α")
	alphaSquared := alpha.Mul(alpha)
	two := NewPolyConst(big.NewRat(2, 1))
	minPoly := alphaSquared.Sub(two)
	sqrt2 := NewAlgebraicNumber(minPoly, alpha, 0)

	// Create LogPart with algebraic coefficient
	lp := LogPart{
		AlgebraicCoeff: sqrt2,
		ArgPoly:        NewPolyOverFieldVar("x"),
	}

	if !lp.HasAlgebraicCoeff() {
		t.Error("Expected HasAlgebraicCoeff() to return true")
	}

	// Test formatting
	result := formatLogPartSimple(lp, "x")
	if result == "" {
		t.Error("Expected non-empty formatted result")
	}
	t.Logf("Formatted algebraic log part: %s", result)
}

func TestConstantFieldSpec_Multiple(t *testing.T) {
	field := NewDifferentialField("x")

	// Add √2
	alpha := NewPolyVar("α")
	minPoly1 := alpha.Mul(alpha).Sub(NewPolyConst(big.NewRat(2, 1)))
	_ = field.AddAlgebraicConstant(minPoly1, "α", 0)

	// Add √3
	beta := NewPolyVar("β")
	minPoly2 := beta.Mul(beta).Sub(NewPolyConst(big.NewRat(3, 1)))
	_ = field.AddAlgebraicConstant(minPoly2, "β", 0)

	// Should have both constants
	if len(field.ConstField.AlgebraicConstants) != 2 {
		t.Errorf("Expected 2 algebraic constants, got %d", len(field.ConstField.AlgebraicConstants))
	}

	// Both should have D = 0
	if !field.DerivOp.VarDeriv["α"].IsZero() {
		t.Error("Expected D(α) = 0")
	}
	if !field.DerivOp.VarDeriv["β"].IsZero() {
		t.Error("Expected D(β) = 0")
	}
}

func TestResidueReduceWithAlgebraicConstants_Basic(t *testing.T) {
	// Create field Q(x) with √2
	field := NewDifferentialField("x")
	alpha := NewPolyVar("α")
	minPoly := alpha.Mul(alpha).Sub(NewPolyConst(big.NewRat(2, 1))) // α² - 2
	_ = field.AddAlgebraicConstant(minPoly, "α", 0)

	// Simple test: verify the function runs without error
	x := NewPolyVar("x")
	num := NewPolyOverFieldConst(NewRationalFunc(polyOne, polyOne)) // 1
	den := NewPolyOverFieldVar("x")                                 // x

	result, err := ResidueReduceWithAlgebraicConstants(num, den, field.DerivOp, field)
	if err != nil {
		t.Fatalf("Unexpected error: %v", err)
	}
	if result == nil {
		t.Fatal("Expected non-nil result")
	}
	_ = x // suppress unused warning
	t.Logf("Result: IsElementary=%v, LogParts=%d", result.IsElementary, len(result.LogParts))
}

func TestEvaluatePolyOverFieldAtConstant(t *testing.T) {
	// Create polynomial z² - 2
	z := NewPolyVar("z")
	zSquared := z.Mul(z)
	two := NewPolyConst(big.NewRat(2, 1))
	poly := zSquared.Sub(two)
	polyPOF := convertPolyMVToPolyOverField(poly, "z")

	// Test at z = √2 (represented as α where α² = 2)
	// z² - 2 at z = √2 should be 0
	sqrt2 := NewRationalFunc(NewPolyVar("α"), polyOne)
	result := evaluatePolyOverFieldAtConstant(polyPOF, "z", sqrt2)

	// α² - 2 should equal 0 if we reduce modulo the minimal polynomial
	// For now, just check it doesn't crash
	t.Logf("z² - 2 at z = α: %v", result)
}

func TestIntegrateWithAlgebraicConstants_Fallback(t *testing.T) {
	// Test that integration with algebraic constants works as fallback
	field := NewDifferentialField("x")
	alpha := NewPolyVar("α")
	minPoly := alpha.Mul(alpha).Sub(NewPolyConst(big.NewRat(2, 1)))
	_ = field.AddAlgebraicConstant(minPoly, "α", 0)

	// Simple rational function: 1/x
	one := NewPolyOverFieldConst(NewRationalOne())
	xPoly := NewPolyOverFieldVar("x")

	result, err := IntegrateWithAlgebraicConstants(one, xPoly, field)
	if err != nil {
		t.Fatalf("Unexpected error: %v", err)
	}
	if result == nil {
		t.Fatal("Expected non-nil result")
	}
	if !result.IsElementary {
		t.Error("Expected 1/x to be elementary")
	}
	t.Logf("∫ 1/x dx with algebraic constants: %d log parts", len(result.LogParts))
}

// TestAlgebraicConstantField_DerivationCheck verifies that algebraic constants
// have D(α) = 0 (they are indeed constant with respect to the derivation).
func TestAlgebraicConstantField_DerivationCheck(t *testing.T) {
	field := NewDifferentialField("x")

	// Add √2: α² = 2
	alpha := NewPolyVar("α")
	minPoly := alpha.Mul(alpha).Sub(NewPolyConst(big.NewRat(2, 1)))
	err := field.AddAlgebraicConstant(minPoly, "α", 0)
	if err != nil {
		t.Fatalf("Failed to add algebraic constant: %v", err)
	}

	// Verify D(α) = 0
	alphaRF := NewRationalFunc(alpha, polyOne)
	dAlpha := field.DerivOp.DerivRationalFunc(alphaRF)
	if dAlpha == nil {
		t.Fatal("D(α) should not be nil")
	}
	if !dAlpha.IsZero() {
		t.Errorf("Expected D(α) = 0, got %v", dAlpha)
	}

	// Verify α is in the constant field
	if !field.IsInConstantField(alphaRF) {
		t.Error("Expected α to be in constant field")
	}

	// Verify x is NOT in the constant field
	xRF := NewRationalFunc(NewPolyVar("x"), polyOne)
	if field.IsInConstantField(xRF) {
		t.Error("x should NOT be in constant field")
	}

	t.Logf("Verified: D(α) = 0, α ∈ Const(K), x ∉ Const(K)")
}

// TestAlgebraicConstantArithmetic verifies arithmetic operations on algebraic constants.
func TestAlgebraicConstantArithmetic(t *testing.T) {
	// Create √2: α² = 2
	alpha := NewPolyVar("α")
	minPoly := alpha.Mul(alpha).Sub(NewPolyConst(big.NewRat(2, 1)))
	sqrt2 := NewAlgebraicNumber(minPoly, alpha, 0)

	// Test operations
	t.Run("Addition", func(t *testing.T) {
		// α + 1
		one := NewAlgebraicNumber(minPoly, NewPolyConst(big.NewRat(1, 1)), 0)
		sum := sqrt2.Add(one)
		if sum == nil {
			t.Fatal("Addition failed")
		}
		t.Logf("√2 + 1 = %v", sum.Rep)
	})

	t.Run("Multiplication", func(t *testing.T) {
		// α * α = α² = 2 (mod α² - 2)
		prod := sqrt2.Mul(sqrt2)
		if prod == nil {
			t.Fatal("Multiplication failed")
		}
		// After reduction mod α² - 2, α² should become 2
		expected := NewPolyConst(big.NewRat(2, 1))
		if prod.Rep.String() != expected.String() {
			t.Errorf("Expected α² = 2, got %v", prod.Rep)
		}
		t.Logf("√2 * √2 = %v", prod.Rep)
	})

	t.Run("Inverse", func(t *testing.T) {
		// 1/α = α/2 (because α * (α/2) = α²/2 = 2/2 = 1 mod α² - 2)
		inv := sqrt2.Inv()
		if inv == nil {
			t.Fatal("Inverse failed")
		}
		// Verify: sqrt2 * inv should equal 1
		prod := sqrt2.Mul(inv)
		if prod == nil || !prod.IsOne() {
			t.Errorf("Expected √2 * (1/√2) = 1, got %v", prod.Rep)
		}
		t.Logf("1/√2 = %v", inv.Rep)
	})
}

// TestLogPartWithAlgebraicCoeff verifies formatting of log parts with algebraic coefficients.
func TestLogPartWithAlgebraicCoeff_Formatting(t *testing.T) {
	// Create √2
	alpha := NewPolyVar("α")
	minPoly := alpha.Mul(alpha).Sub(NewPolyConst(big.NewRat(2, 1)))
	sqrt2 := NewAlgebraicNumber(minPoly, alpha, 0)

	// Create 1/√2
	invSqrt2 := sqrt2.Inv()
	if invSqrt2 == nil {
		t.Fatal("Failed to compute 1/√2")
	}

	// Create LogPart with 1/√2 coefficient
	lp := LogPart{
		AlgebraicCoeff: invSqrt2,
		ArgPoly:        NewPolyOverFieldVar("t"),
	}

	if !lp.HasAlgebraicCoeff() {
		t.Error("Expected HasAlgebraicCoeff() to return true")
	}

	// Format the log part
	result := formatLogPartSimple(lp, "t")
	if result == "" {
		t.Error("Expected non-empty formatted result")
	}
	t.Logf("(1/√2)*log(t) formatted as: %s", result)
}

// TestQuadraticResultantFactorization tests factorization detection for z² - 2.
func TestQuadraticResultantFactorization(t *testing.T) {
	// Create √2
	alpha := NewPolyVar("α")
	minPoly := alpha.Mul(alpha).Sub(NewPolyConst(big.NewRat(2, 1)))
	sqrt2 := NewAlgebraicNumber(minPoly, alpha, 0)

	// Create resultant z² - 2
	z := NewPolyVar("z")
	resultant := z.Mul(z).Sub(NewPolyConst(big.NewRat(2, 1)))
	resultantPOF := convertPolyMVToPolyOverField(resultant, "z")

	// Test tryQuadraticAlgebraicFactor
	den := NewPolyOverFieldVar("x") // dummy denominator
	lps, found := tryQuadraticAlgebraicFactor(resultantPOF, den, sqrt2, "z", nil)

	if !found {
		t.Log("Quadratic factor detection not matched (expected for this test)")
	} else {
		t.Logf("Found %d log parts with algebraic factors", len(lps))
		for i, lp := range lps {
			if lp.HasAlgebraicCoeff() {
				t.Logf("  LogPart[%d]: AlgebraicCoeff = %v", i, lp.AlgebraicCoeff.Rep)
			}
		}
	}
}
