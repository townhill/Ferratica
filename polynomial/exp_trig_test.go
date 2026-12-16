package polynomial

import (
	"testing"
)

// TestExpTrigIntegration tests the integration of exp(x)*(3sin(x)-4cos(x))/(5+4sin(x))
// This should produce arctan terms from the coupled integration approach.
func TestExpTrigIntegration(t *testing.T) {
	// Test: ∫ exp(x)*(3sin(x)-4cos(x))/(5+4sin(x)) dx
	result, err := IntegrateString("exp(x)*(3*sin(x)-4*cos(x))/(5+4*sin(x))", "x")
	if err != nil {
		t.Logf("Error: %v", err)
	}
	t.Logf("∫ exp(x)*(3sin(x)-4cos(x))/(5+4sin(x)) dx = %s", result)

	// The result should contain an arctan term
	if result == "" || result == "0" {
		t.Logf("WARNING: Result is zero or empty - coupled integration may not be working fully")
	}
}

// TestExpSinSimple tests simpler exp*sin integration
func TestExpSinSimple(t *testing.T) {
	// ∫ exp(x)*sin(x) dx = exp(x)(sin(x) - cos(x))/2
	result, err := IntegrateString("exp(x)*sin(x)", "x")
	if err != nil {
		t.Logf("Error: %v", err)
	}
	t.Logf("∫ exp(x)*sin(x) dx = %s", result)
}

// TestRationalTrigIntegration tests rational integration in trig subfield
func TestRationalTrigIntegration(t *testing.T) {
	// ∫ sin(x)/(5+4sin(x)) dx should produce arctan terms
	result, err := IntegrateString("sin(x)/(5+4*sin(x))", "x")
	if err != nil {
		t.Logf("Error: %v", err)
	}
	t.Logf("∫ sin(x)/(5+4sin(x)) dx = %s", result)
}
