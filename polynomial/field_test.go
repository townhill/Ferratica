package polynomial

import (
	"strings"
	"testing"
)

func TestCollectPolyVariablesReturnsCanonicalOrder(t *testing.T) {
	p := NewPolyVar("z").Add(NewPolyVar("a")).Add(NewPolyVar("m"))
	if got := strings.Join(collectPolyVariables(p), ","); got != "a,m,z" {
		t.Fatalf("collectPolyVariables order = %q, want %q", got, "a,m,z")
	}
}

func TestDifferentialField(t *testing.T) {
	// Base field Q(x)
	df := NewDifferentialField("x")

	// 1. Add t1 = ln(x)
	x := NewPolyVar("x")
	xRat := NewRationalFunc(x, polyOne)

	err := df.ConstructElementaryExtension(ExtensionLog, xRat, "t1")
	if err != nil {
		t.Fatalf("Failed to add ln(x): %v", err)
	}

	// Verify D(t1) = 1/x
	dt1 := df.DerivOp.VarDeriv["t1"]
	invX := NewRationalFunc(polyOne, x)
	if !dt1.Sub(invX).IsZero() {
		t.Errorf("Expected D(t1) = 1/x, got %v", dt1)
	}

	// 2. Add t2 = exp(x) (algebraically independent from t1 = ln(x))
	// This tests that exp(x) can be added when it's independent
	xRat2 := NewRationalFunc(NewPolyVar("x"), polyOne)
	err = df.ConstructElementaryExtension(ExtensionExp, xRat2, "t2")
	if err != nil {
		t.Fatalf("Failed to add exp(x): %v", err)
	}

	// Verify D(t2) = D(x) * t2 = 1 * t2 = t2
	dt2 := df.DerivOp.VarDeriv["t2"]
	t2 := NewPolyVar("t2")
	t2Rat := NewRationalFunc(t2, polyOne)
	expectedDt2 := t2Rat

	if !dt2.Sub(expectedDt2).IsZero() {
		t.Errorf("Expected D(t2) = t2, got %v", dt2)
	}

	// 3. Test that exp(ln(x)) is correctly rejected as dependent
	t1Rat := NewRationalFunc(NewPolyVar("t1"), polyOne)
	err = df.ConstructElementaryExtension(ExtensionExp, t1Rat, "t3")
	if err == nil {
		t.Error("Expected error when adding exp(ln(x)) (should be detected as dependent), but got none")
	}
}
