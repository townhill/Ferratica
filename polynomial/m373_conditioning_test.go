package polynomial

import "strings"
import "testing"

func TestM373ConditioningRootAndExpressionData(t *testing.T) {
	root, err := RootConditionDataString("x^2-2", "1.41421356237", 6)
	if err != nil {
		t.Fatalf("RootConditionDataString returned error: %v", err)
	}
	for _, want := range []string{"absolute_condition", "f'(root)", "local_error_estimate"} {
		if !strings.Contains(root, want) {
			t.Fatalf("root condition output missing %q: %s", want, root)
		}
	}

	expr, err := ExpressionConditionDataString("x^2", "10", 6)
	if err != nil {
		t.Fatalf("ExpressionConditionDataString returned error: %v", err)
	}
	for _, want := range []string{"absolute_condition = 20", "relative_condition = 2"} {
		if !strings.Contains(expr, want) {
			t.Fatalf("expression condition output missing %q: %s", want, expr)
		}
	}
}

func TestM373ConditioningResidualRoundingAndInstabilityData(t *testing.T) {
	bound, err := LinearResidualBoundDataString("[[2,0],[0,1]]", "[2,1]", "[1,1]", 6)
	if err != nil {
		t.Fatalf("LinearResidualBoundDataString returned error: %v", err)
	}
	for _, want := range []string{"residual = [0, 0]", "relative_error_bound = 0"} {
		if !strings.Contains(bound, want) {
			t.Fatalf("linear residual output missing %q: %s", want, bound)
		}
	}

	rounded, err := PFigureRoundDataString("123.456", "4", 6, "123.456")
	if err != nil {
		t.Fatalf("PFigureRoundDataString returned error: %v", err)
	}
	for _, want := range []string{"rounded = 123.5", "absolute_error = 0.044"} {
		if !strings.Contains(rounded, want) {
			t.Fatalf("rounding output missing %q: %s", want, rounded)
		}
	}

	unstable, err := InducedInstabilityDataString("1/(x-1)", "1.01", "0.001", 6)
	if err != nil {
		t.Fatalf("InducedInstabilityDataString returned error: %v", err)
	}
	for _, want := range []string{"observed_amplification", "relative_output_change"} {
		if !strings.Contains(unstable, want) {
			t.Fatalf("instability output missing %q: %s", want, unstable)
		}
	}
}
