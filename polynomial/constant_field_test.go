package polynomial

import (
	"math/big"
	"testing"
)

// TestIsInConstantField_RationalConstant tests that rational numbers are recognized as constants.
func TestIsInConstantField_RationalConstant(t *testing.T) {
	field := NewDifferentialField("x")

	// Test: 5/3 is constant
	const53 := NewRationalConst(big.NewRat(5, 3))

	if !IsInConstantField(const53, field.DerivOp, field) {
		t.Error("5/3 should be in the constant field")
	}

	// Test: 0 is constant
	if !IsInConstantField(rationalZero, field.DerivOp, field) {
		t.Error("0 should be in the constant field")
	}

	// Test: 1 is constant
	if !IsInConstantField(rationalOne, field.DerivOp, field) {
		t.Error("1 should be in the constant field")
	}
}

// TestIsInConstantField_TranscendentalVariable tests that variables are not constants.
func TestIsInConstantField_TranscendentalVariable(t *testing.T) {
	field := NewDifferentialField("x")

	// Test: x is NOT constant (D(x) = 1)
	xRat := NewRationalFunc(NewPolyVar("x"), polyOne)

	if IsInConstantField(xRat, field.DerivOp, field) {
		t.Error("x should NOT be in the constant field")
	}

	// Test: x + 1 is NOT constant
	xPlus1 := xRat.Add(rationalOne)
	if IsInConstantField(xPlus1, field.DerivOp, field) {
		t.Error("x + 1 should NOT be in the constant field")
	}

	// Test: 1/x is NOT constant
	invX := NewRationalFunc(polyOne, NewPolyVar("x"))
	if IsInConstantField(invX, field.DerivOp, field) {
		t.Error("1/x should NOT be in the constant field")
	}
}

// TestIsInConstantField_LogExtension tests constant membership with log extensions.
func TestIsInConstantField_LogExtension(t *testing.T) {
	field := NewDifferentialField("x")

	// Add ln(x)
	xRat := NewRationalFunc(NewPolyVar("x"), polyOne)
	if err := field.AddLogExtension(xRat, "t1"); err != nil {
		t.Fatalf("Failed to add ln(x): %v", err)
	}

	// Test: t1 = ln(x) is NOT constant (D(t1) = 1/x ≠ 0)
	t1Rat := NewRationalFunc(NewPolyVar("t1"), polyOne)
	if IsInConstantField(t1Rat, field.DerivOp, field) {
		t.Error("ln(x) should NOT be in the constant field")
	}

	// Test: 2 is still constant
	two := NewRationalConst(big.NewRat(2, 1))
	if !IsInConstantField(two, field.DerivOp, field) {
		t.Error("2 should be in the constant field even with log extension")
	}
}

// TestIsInConstantField_ExpExtension tests constant membership with exp extensions.
func TestIsInConstantField_ExpExtension(t *testing.T) {
	field := NewDifferentialField("x")

	// Add exp(x)
	xRat := NewRationalFunc(NewPolyVar("x"), polyOne)
	if err := field.AddExpExtension(xRat, "t1"); err != nil {
		t.Fatalf("Failed to add exp(x): %v", err)
	}

	// Test: t1 = exp(x) is NOT constant (D(t1) = t1 ≠ 0)
	t1Rat := NewRationalFunc(NewPolyVar("t1"), polyOne)
	if IsInConstantField(t1Rat, field.DerivOp, field) {
		t.Error("exp(x) should NOT be in the constant field")
	}

	// Test: 7/2 is still constant
	sevenHalves := NewRationalConst(big.NewRat(7, 2))
	if !IsInConstantField(sevenHalves, field.DerivOp, field) {
		t.Error("7/2 should be in the constant field even with exp extension")
	}
}

// TestIsInConstantField_MixedTower tests constant membership in a mixed tower.
func TestIsInConstantField_MixedTower(t *testing.T) {
	field := NewDifferentialField("x")

	// Add ln(x) then exp(x)
	xRat := NewRationalFunc(NewPolyVar("x"), polyOne)
	if err := field.AddLogExtension(xRat, "t1"); err != nil {
		t.Fatalf("Failed to add ln(x): %v", err)
	}
	if err := field.AddExpExtension(xRat, "t2"); err != nil {
		t.Fatalf("Failed to add exp(x): %v", err)
	}

	// Test: t1 + t2 is NOT constant
	t1Rat := NewRationalFunc(NewPolyVar("t1"), polyOne)
	t2Rat := NewRationalFunc(NewPolyVar("t2"), polyOne)
	sum := t1Rat.Add(t2Rat)
	if IsInConstantField(sum, field.DerivOp, field) {
		t.Error("ln(x) + exp(x) should NOT be in the constant field")
	}

	// Test: π ≈ 355/113 is still constant
	pi := NewRationalConst(big.NewRat(355, 113))
	if !IsInConstantField(pi, field.DerivOp, field) {
		t.Error("355/113 should be in the constant field")
	}
}

// TestIsInConstantField_AlgebraicConstant tests algebraic constants in the tower.
func TestIsInConstantField_AlgebraicConstant(t *testing.T) {
	field := NewDifferentialField("x")

	// Add algebraic constant a with a^2 - 2 = 0.
	aVar := "a"
	minPoly := NewPolyOverFieldMonomial(aVar, rationalOne, 2).
		Sub(NewPolyOverFieldConst(NewRationalConst(big.NewRat(2, 1))))
	if err := field.AddAlgebraicExtension(minPoly, aVar); err != nil {
		t.Fatalf("Failed to add algebraic extension: %v", err)
	}

	a := NewRationalFunc(NewPolyVar(aVar), polyOne)
	if !IsInConstantField(a, field.DerivOp, field) {
		t.Error("algebraic constant a should be in the constant field")
	}

	aPlusOne := a.Add(rationalOne)
	if !IsInConstantField(aPlusOne, field.DerivOp, field) {
		t.Error("a + 1 should be in the constant field")
	}

	x := NewRationalFunc(NewPolyVar("x"), polyOne)
	if IsInConstantField(a.Mul(x), field.DerivOp, field) {
		t.Error("a*x should NOT be in the constant field")
	}
}

// TestIsConstantRational tests the simpler IsConstantRational function.
func TestIsConstantRational(t *testing.T) {
	// Test pure constants
	if !IsConstantRational(rationalOne) {
		t.Error("1 should be constant")
	}

	half := NewRationalConst(big.NewRat(1, 2))
	if !IsConstantRational(half) {
		t.Error("1/2 should be constant")
	}

	// Test with variables
	x := NewRationalFunc(NewPolyVar("x"), polyOne)
	if IsConstantRational(x) {
		t.Error("x should NOT be constant")
	}

	xSquared := NewRationalFunc(NewPolyVar("x").Mul(NewPolyVar("x")), polyOne)
	if IsConstantRational(xSquared) {
		t.Error("x² should NOT be constant")
	}
}

// TestPolyMVIsConstant tests the polyMVIsConstant helper.
func TestPolyMVIsConstant(t *testing.T) {
	// Constants
	if !polyMVIsConstant(polyOne) {
		t.Error("1 should be constant")
	}

	if !polyMVIsConstant(polyZero) {
		t.Error("0 should be constant")
	}

	five := NewPolyConst(big.NewRat(5, 1))
	if !polyMVIsConstant(five) {
		t.Error("5 should be constant")
	}

	// Variables
	x := NewPolyVar("x")
	if polyMVIsConstant(x) {
		t.Error("x should NOT be constant")
	}

	// x + 1
	xPlus1 := x.Add(polyOne)
	if polyMVIsConstant(xPlus1) {
		t.Error("x + 1 should NOT be constant")
	}
}

// TestExtractPolyMVCoeffsInVar tests coefficient extraction.
func TestExtractPolyMVCoeffsInVar(t *testing.T) {
	// Test: 2x² + 3x + 5 in x
	x := NewPolyVar("x")
	two := NewPolyConst(big.NewRat(2, 1))
	three := NewPolyConst(big.NewRat(3, 1))
	five := NewPolyConst(big.NewRat(5, 1))

	p := x.Mul(x).Mul(two).Add(x.Mul(three)).Add(five)

	coeffs, deg := extractPolyMVCoeffsInVar(p, "x")

	if deg != 2 {
		t.Errorf("Expected degree 2, got %d", deg)
	}

	if len(coeffs) != 3 {
		t.Errorf("Expected 3 coefficients, got %d", len(coeffs))
	}

	t.Logf("Coefficients: %v", coeffs)
}

// TestStripTopExtension tests extension stripping.
func TestStripTopExtension(t *testing.T) {
	field := NewDifferentialField("x")

	// Add two extensions
	xRat := NewRationalFunc(NewPolyVar("x"), polyOne)
	field.AddLogExtension(xRat, "t1")
	field.AddExpExtension(xRat, "t2")

	if len(field.Extensions) != 2 {
		t.Fatalf("Expected 2 extensions, got %d", len(field.Extensions))
	}

	// Strip top
	stripped := stripTopExtension(field)

	if len(stripped.Extensions) != 1 {
		t.Errorf("Expected 1 extension after stripping, got %d", len(stripped.Extensions))
	}

	if stripped.Extensions[0].Var != "t1" {
		t.Errorf("Expected remaining extension to be t1, got %s", stripped.Extensions[0].Var)
	}

	// Original should be unchanged
	if len(field.Extensions) != 2 {
		t.Error("Original field should be unchanged")
	}
}

// TestIsPurelyRational tests the improved isPurelyRational function.
func TestIsPurelyRational(t *testing.T) {
	// Pure constant - should be purely rational
	if !isPurelyRational(rationalOne) {
		t.Error("1 should be purely rational")
	}

	half := NewRationalConst(big.NewRat(1, 2))
	if !isPurelyRational(half) {
		t.Error("1/2 should be purely rational")
	}

	// With variable - should NOT be purely rational
	x := NewRationalFunc(NewPolyVar("x"), polyOne)
	if isPurelyRational(x) {
		t.Error("x should NOT be purely rational (has variable)")
	}
}
