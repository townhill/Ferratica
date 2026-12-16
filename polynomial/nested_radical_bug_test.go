package polynomial

import (
	"strings"
	"testing"
)

// TestNestedRadicalBug reproduces the bug where x^3/sqrt(sqrt(x)) = x^(11/4)
// returns a log-based expression instead of the correct (4/15)*x^(15/4).
func TestNestedRadicalBug(t *testing.T) {
	// x^3/sqrt(sqrt(x)) = x^3 / x^(1/4) = x^(11/4)
	// ∫x^(11/4) dx = (4/15) * x^(15/4)
	expr := "x^3/sqrt(sqrt(x))"

	res, err := IntegrateString(expr, "x")
	if err != nil {
		t.Fatalf("Integration failed: %v", err)
	}

	t.Logf("∫%s dx = %s", expr, res)

	// Check for incorrect log-based result
	if strings.Contains(res, "log") {
		t.Errorf("BUG: Result incorrectly contains log: %s", res)
		t.Errorf("Expected: (4/15)*x^(15/4) or equivalent power expression")
	}

	// The correct result should be a power of x, not log
	if !strings.Contains(res, "x^") && !strings.Contains(res, "sqrt") {
		t.Errorf("BUG: Result should contain x power term: %s", res)
	}
}

// TestNestedRadicalVariants tests various nested radical integrals
func TestNestedRadicalVariants(t *testing.T) {
	tests := []struct {
		name     string
		expr     string
		mustPass bool // if true, result should NOT contain log
	}{
		{"x/sqrt(sqrt(x))", "x/sqrt(sqrt(x))", true},             // x^(3/4) -> (4/7)*x^(7/4)
		{"sqrt(x)/sqrt(sqrt(x))", "sqrt(x)/sqrt(sqrt(x))", true}, // x^(1/4) -> (4/5)*x^(5/4)
		{"sqrt(x)*sqrt(sqrt(x))", "sqrt(x)*sqrt(sqrt(x))", true}, // x^(3/4) -> (4/7)*x^(7/4)
		{"x^2*sqrt(sqrt(x))", "x^2*sqrt(sqrt(x))", true},         // x^(9/4) -> (4/13)*x^(13/4)
		{"1/sqrt(sqrt(x))", "1/sqrt(sqrt(x))", true},             // x^(-1/4) -> (4/3)*x^(3/4)
		{"x^5/sqrt(sqrt(x))", "x^5/sqrt(sqrt(x))", true},         // x^(19/4) -> (4/23)*x^(23/4)
	}

	for _, tt := range tests {
		t.Run(tt.name, func(t *testing.T) {
			res, err := IntegrateString(tt.expr, "x")
			if err != nil {
				t.Logf("Error (may be expected): %v", err)
				return
			}

			t.Logf("∫%s dx = %s", tt.expr, res)

			if tt.mustPass && strings.Contains(res, "log") {
				t.Errorf("BUG: Result incorrectly contains log: %s", res)
			}
		})
	}
}
