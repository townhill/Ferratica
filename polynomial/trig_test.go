package polynomial_test

import (
	"ferratica/polynomial"
	"strings"
	"testing"
)

func TestTrigFunctions(t *testing.T) {
	// Test sin(x)
	sinRes, sinErr := polynomial.IntegrateString("sin(x)", "x")
	if sinErr != nil {
		t.Logf("sin(x) error: %v", sinErr)
	} else {
		t.Logf("∫ sin(x) dx = %s", sinRes)
	}

	// Test cos(x)
	cosRes, cosErr := polynomial.IntegrateString("cos(x)", "x")
	if cosErr != nil {
		t.Logf("cos(x) error: %v", cosErr)
	} else {
		t.Logf("∫ cos(x) dx = %s", cosRes)
	}

	// Test tan(x)
	tanRes, tanErr := polynomial.IntegrateString("tan(x)", "x")
	if tanErr != nil {
		t.Logf("tan(x) error: %v", tanErr)
	} else {
		t.Logf("∫ tan(x) dx = %s", tanRes)
	}

	// Test sec(x) = 1/cos(x)
	secRes, secErr := polynomial.IntegrateString("1/cos(x)", "x")
	if secErr != nil {
		t.Fatalf("sec(x) error: %v", secErr)
	}
	t.Logf("∫ sec(x) dx = %s", secRes)
	// Accept Weierstrass form with tan((1/2)*x), tan(x/2), or tan(1/2*x) (AST pipeline format).
	if !strings.Contains(secRes, "sec") && !strings.Contains(secRes, "tan((1/2)*x)") && !strings.Contains(secRes, "tan(x/2)") && !strings.Contains(secRes, "tan(1/2*x)") {
		t.Fatalf("∫ sec(x) dx unexpected form: %s", secRes)
	}
}

// TestTanLogX3 is a regression test for the direct tangent extension fix.
// tan(log(x))^3/x was previously returning "Non-elementary" because the builder
// used Weierstrass half-angle substitution t = tan(arg/2), creating degree-6 denominators.
// With direct tangent extension t = tan(arg), the integrand is simply t^3/x which is elementary.
func TestTanLogX3(t *testing.T) {
	result, err := polynomial.IntegrateString("(tan(log(x))^3)/x", "x")
	if err != nil {
		t.Fatalf("tan(log(x))^3/x error: %v", err)
	}

	t.Logf("∫ tan(log(x))^3/x dx = %s", result)

	// The result should be elementary (not "Non-elementary")
	if polynomial.IsNoElementaryAnswerOutput(result) {
		t.Fatalf("tan(log(x))^3/x should be elementary, got: %s", result)
	}

	// Should contain tan(log(x))^2 term
	if !strings.Contains(result, "tan") || !strings.Contains(result, "log") {
		t.Fatalf("expected tan(log(x)) in result, got: %s", result)
	}
}
