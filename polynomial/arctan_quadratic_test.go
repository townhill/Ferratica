package polynomial

import (
	"strings"
	"testing"
)

func TestQuadraticIrreducibleArctan(t *testing.T) {
	result, err := IntegrateString("1/(x^2+x+1)", "x")
	if err != nil {
		t.Fatalf("Integration error: %v", err)
	}

	t.Logf("Result: %s", result)

	if !strings.Contains(result, "arctan") {
		t.Errorf("Expected arctan in result: %s", result)
	}
	if !strings.Contains(result, "sqrt(3)") {
		t.Errorf("Expected sqrt(3) in result: %s", result)
	}
	if !strings.Contains(result, "2*x") {
		t.Errorf("Expected shifted argument (2*x+1) in result: %s", result)
	}
}
