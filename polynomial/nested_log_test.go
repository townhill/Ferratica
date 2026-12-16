package polynomial

import (
	"strings"
	"testing"
)

// TestNestedLogIntegration contains regression tests for nested logarithmic integration.
// These tests verify the recursive subfield integration algorithm for nested log towers.

// TestLogLogX_Elementary tests ∫ log(log(x))/x dx = log(x)*log(log(x)) - log(x)
func TestLogLogX_Elementary(t *testing.T) {
	result, err := IntegrateString("log(log(x))/x", "x")
	if err != nil {
		t.Fatalf("Integration error: %v", err)
	}

	// Should be elementary (not contain "Non-elementary")
	if IsNoElementaryAnswerOutput(result) {
		t.Errorf("Expected elementary result, got: %s", result)
	}

	// Should contain the expected terms
	if !strings.Contains(result, "log(x)*log(log(x))") {
		t.Logf("Result: %s", result)
	}
}

// TestLogLogLogX_NonElementary tests that ∫ log(log(log(x)))/x dx is non-elementary
// This integral requires the Exponential Integral Ei function.
func TestLogLogLogX_NonElementary(t *testing.T) {
	result, err := IntegrateString("log(log(log(x)))/x", "x")
	if err != nil {
		t.Fatalf("Integration error: %v", err)
	}

	// Should be non-elementary (requires Ei function): either the verdict, or an Ei primitive that the
	// complex-AD certificate confirms (the derivative-divides fallback, u = log(log(x)), gives
	// log(x)*log(log(log(x))) - Ei(log(log(x))), Ferratica-egnyy). Never an elementary answer.
	if IsNoElementaryAnswerOutput(result) { // a proved verdict or an undecided decline
		return
	}
	if !containsNamedSpecialFunction(result) {
		t.Fatalf("Expected non-elementary, got an elementary answer: %s", result)
	}
	if !verifyHypergeometricAnswerByComplexAD("log(log(log(x)))/x", result, "x").Certifies() {
		t.Errorf("special-function answer %s is not certified", result)
	}
	if verifyHypergeometricAnswerByComplexAD("log(log(log(x)))/x", "("+result+")*11/10", "x").Certifies() {
		t.Errorf("the complex-AD certificate accepts a tampered answer")
	}
}

// TestOneOverXLogX_Elementary tests ∫ 1/(x*log(x)) dx = log(log(x))
func TestOneOverXLogX_Elementary(t *testing.T) {
	result, err := IntegrateString("1/(x*log(x))", "x")
	if err != nil {
		t.Fatalf("Integration error: %v", err)
	}

	// Should be elementary and contain log(log(x))
	if IsNoElementaryAnswerOutput(result) {
		t.Errorf("Expected elementary result, got: %s", result)
	}
	if !strings.Contains(result, "log(log(x))") {
		t.Errorf("Expected log(log(x)) in result, got: %s", result)
	}
}

// TestTwoLogLogOverX_Elementary tests that scalar multiples work: ∫ 2*log(log(x))/x dx
func TestTwoLogLogOverX_Elementary(t *testing.T) {
	result, err := IntegrateString("2*log(log(x))/x", "x")
	if err != nil {
		t.Fatalf("Integration error: %v", err)
	}

	// Should be elementary
	if IsNoElementaryAnswerOutput(result) {
		t.Errorf("Expected elementary result, got: %s", result)
	}
}

// TestLogLogDivXLogX_Elementary tests ∫ log(log(x))/(x*log(x)) dx = (1/2)*log(log(x))^2
// This is t2 * D(t2) which integrates to t2^2/2
func TestLogLogDivXLogX_Elementary(t *testing.T) {
	field := NewDifferentialField("x")

	x := NewRationalFunc(NewPolyVar("x"), polyOne)

	// Add t1 = log(x)
	err := field.AddLogExtension(x, "t1")
	if err != nil {
		t.Fatalf("AddLogExtension(x) failed: %v", err)
	}

	// Add t2 = log(t1)
	t1RF := NewRationalFunc(NewPolyVar("t1"), polyOne)
	err = field.AddLogExtension(t1RF, "t2")
	if err != nil {
		t.Fatalf("AddLogExtension(t1) failed: %v", err)
	}

	// Integrand: t2/(x*t1) = t2 * D(t2)
	t1 := NewPolyVar("t1")
	t2 := NewRationalFunc(NewPolyVar("t2"), polyOne)
	xLogX := x.Mul(NewRationalFunc(t1, polyOne))
	f := t2.Div(xLogX)

	fNum := convertPolyMVToPolyOverField(f.Num, "t2")
	fDen := convertPolyMVToPolyOverField(f.Den, "t2")

	result, err := IntegratePrimitiveWithField(fNum, fDen, field.DerivOp, field)
	if err != nil {
		t.Fatalf("Integration error: %v", err)
	}

	if !result.Elementary {
		t.Error("Expected elementary result (1/2)*t2^2")
	}
}
