package polynomial

import (
	"math/big"
	"testing"
)

func TestRischDERational_Simple(t *testing.T) {
	// Test: Dy + (1/(t+1))*y = 1/(t+1)
	// Expected solution: y = 1 (constant)
	D := CreateBaseDiffOperator("t")

	// f = 1/(t+1), g = 1/(t+1)
	tVar := NewPolyVar("t")
	one := NewPolyConst(big.NewRat(1, 1))
	tPlusOne := tVar.Add(one)

	fNum := NewPolyOverFieldConst(rationalOne)
	fDen := convertPolyMVToPolyOverField(tPlusOne, "t")
	gNum := NewPolyOverFieldConst(rationalOne)
	gDen := convertPolyMVToPolyOverField(tPlusOne, "t")

	result, err := RischDERational(fNum, fDen, gNum, gDen, D, "t")
	if err != nil {
		t.Fatalf("RischDERational failed: %v", err)
	}

	if !result.HasSolution {
		t.Error("Expected solution to exist")
	}

	// Verify the solution: D(y) + (1/(t+1))*y = 1/(t+1). The solutions are y = 1 + C/(t+1); the
	// Chapter 6 driver (Ferratica-rjcsr.3) weak-normalizes f (residue 1 at t = -1, p.183)
	// and may return a member with a pole at t+1, which YRational carries (Y is set only for a
	// polynomial solution).
	if result.YRational == nil {
		t.Fatal("Solution should not be nil")
	}
	f := NewRationalFunc(polyOne, tPlusOne)
	if r := D.DerivRationalFunc(result.YRational).Add(f.Mul(result.YRational)).Sub(f).Simplify(); !r.IsZero() {
		t.Errorf("y = %v does not solve the equation: residual %v", result.YRational, r)
	}
}

func TestRischDERational_RationalFPolynomialG(t *testing.T) {
	// Test: Dy + (1/t)*y = t
	// This is the case where f is rational but g is polynomial
	D := CreateBaseDiffOperator("t")

	tVar := NewPolyVar("t")

	fNum := NewPolyOverFieldConst(rationalOne)
	fDen := convertPolyMVToPolyOverField(tVar, "t")
	gNum := convertPolyMVToPolyOverField(tVar, "t")
	gDen := NewPolyOverFieldConst(rationalOne)

	result, err := RischDERational(fNum, fDen, gNum, gDen, D, "t")
	if err != nil {
		t.Fatalf("RischDERational failed: %v", err)
	}

	if !result.HasSolution {
		t.Error("Expected solution to exist")
	}

	if result.Y == nil {
		t.Error("Solution should not be nil")
	}
}

func TestRischDERational_BothRational(t *testing.T) {
	// Test: Dy + (1/(t^2+1))*y = t/(t^2+1)
	// Note: This equation may or may not have a polynomial solution
	// The test verifies that the function handles the case without crashing
	D := CreateBaseDiffOperator("t")

	tVar := NewPolyVar("t")
	one := NewPolyConst(big.NewRat(1, 1))
	tSquared := tVar.Mul(tVar)
	tSquaredPlusOne := tSquared.Add(one)

	fNum := NewPolyOverFieldConst(rationalOne)
	fDen := convertPolyMVToPolyOverField(tSquaredPlusOne, "t")
	gNum := convertPolyMVToPolyOverField(tVar, "t")
	gDen := convertPolyMVToPolyOverField(tSquaredPlusOne, "t")

	result, err := RischDERational(fNum, fDen, gNum, gDen, D, "t")
	if err != nil {
		t.Fatalf("RischDERational failed: %v", err)
	}

	// The equation may or may not have a solution - just verify it doesn't crash
	if result == nil {
		t.Error("Result should not be nil")
	}
}

func TestRischDERational_WithPoles(t *testing.T) {
	// Test: Dy + (1/(t-1))*y = 1/(t-1)^2
	// This tests handling of poles
	D := CreateBaseDiffOperator("t")

	tVar := NewPolyVar("t")
	one := NewPolyConst(big.NewRat(1, 1))
	tMinusOne := tVar.Sub(one)
	tMinusOneSquared := tMinusOne.Mul(tMinusOne)

	fNum := NewPolyOverFieldConst(rationalOne)
	fDen := convertPolyMVToPolyOverField(tMinusOne, "t")
	gNum := NewPolyOverFieldConst(rationalOne)
	gDen := convertPolyMVToPolyOverField(tMinusOneSquared, "t")

	result, err := RischDERational(fNum, fDen, gNum, gDen, D, "t")
	if err != nil {
		t.Fatalf("RischDERational failed: %v", err)
	}

	// This may or may not have a solution depending on the specific case
	// Just check that it doesn't crash
	if result == nil {
		t.Error("Result should not be nil")
	}
}

func TestRischDERational_ComplexCase(t *testing.T) {
	// Test: Dy + (t/(t^2+1))*y = 1/(t^2+1)
	D := CreateBaseDiffOperator("t")

	tVar := NewPolyVar("t")
	one := NewPolyConst(big.NewRat(1, 1))
	tSquared := tVar.Mul(tVar)
	tSquaredPlusOne := tSquared.Add(one)

	fNum := convertPolyMVToPolyOverField(tVar, "t")
	fDen := convertPolyMVToPolyOverField(tSquaredPlusOne, "t")
	gNum := NewPolyOverFieldConst(rationalOne)
	gDen := convertPolyMVToPolyOverField(tSquaredPlusOne, "t")

	result, err := RischDERational(fNum, fDen, gNum, gDen, D, "t")
	if err != nil {
		t.Fatalf("RischDERational failed: %v", err)
	}

	if result == nil {
		t.Error("Result should not be nil")
	}
}

func TestRischDERational_ZeroG(t *testing.T) {
	// Test: Dy + (1/t)*y = 0
	// Expected solution: y = 0
	D := CreateBaseDiffOperator("t")

	tVar := NewPolyVar("t")

	fNum := NewPolyOverFieldConst(rationalOne)
	fDen := convertPolyMVToPolyOverField(tVar, "t")
	gNum := NewPolyOverFieldZero()
	gDen := NewPolyOverFieldConst(rationalOne)

	result, err := RischDERational(fNum, fDen, gNum, gDen, D, "t")
	if err != nil {
		t.Fatalf("RischDERational failed: %v", err)
	}

	if !result.HasSolution {
		t.Error("Expected solution to exist (y = 0)")
	}

	if result.Y == nil || !result.Y.IsZero() {
		t.Error("Solution should be zero")
	}
}

func TestRischDE_GeneralRationalCase(t *testing.T) {
	// Test that RischDE now handles the general rational case
	D := CreateBaseDiffOperator("t")

	tVar := NewPolyVar("t")
	one := NewPolyConst(big.NewRat(1, 1))
	tPlusOne := tVar.Add(one)

	fNum := NewPolyOverFieldConst(rationalOne)
	fDen := convertPolyMVToPolyOverField(tPlusOne, "t")
	gNum := NewPolyOverFieldConst(rationalOne)
	gDen := convertPolyMVToPolyOverField(tPlusOne, "t")

	result, err := RischDE(fNum, fDen, gNum, gDen, D, "t")
	if err != nil {
		// Should not return "general rational case not fully implemented" error
		if err.Error() == "RischDE: general rational case not fully implemented" {
			t.Fatal("RischDE still returns 'not fully implemented' error for rational case")
		}
		t.Fatalf("RischDE failed: %v", err)
	}

	if result == nil {
		t.Error("Result should not be nil")
	}
}
