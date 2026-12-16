package polynomial

import (
	"strings"
	"testing"
)

func TestIntegrateInverseTrig(t *testing.T) {
	tests := []struct {
		name     string
		expr     string
		expected string
	}{
		{
			name:     "Arctan",
			expr:     "arctan(x)",
			expected: "x*arctan(x)+(-1/2)*log(x^2+1)",
		},
		{
			name:     "Arcsin",
			expr:     "arcsin(x)",
			expected: "x*arcsin(x)+sqrt(1-x^2)",
		},
		{
			name:     "Arccos",
			expr:     "arccos(x)",
			expected: "x*arccos(x)+(-1)*sqrt(1-x^2)",
		},
	}

	for _, tt := range tests {
		t.Run(tt.name, func(t *testing.T) {
			result, err := IntegrateString(tt.expr, "x")
			if err != nil {
				t.Fatalf("IntegrateString(%s) returned error: %v", tt.expr, err)
			}
			if normalizeResult(result) != normalizeResult(tt.expected) {
				t.Fatalf("Unexpected result.\nGot:  %s\nWant: %s", result, tt.expected)
			}
		})
	}
}

func normalizeResult(s string) string {
	s = strings.ReplaceAll(s, " ", "")
	s = strings.ReplaceAll(s, "(x)^2", "x^2")
	s = strings.ReplaceAll(s, "(x)", "x")
	s = strings.ReplaceAll(s, "+(-1)*", "-")
	s = strings.ReplaceAll(s, "+(-", "-(")
	s = strings.ReplaceAll(s, "+-", "-")
	// Canonicalize simple commutative reorderings in common log arguments.
	s = strings.ReplaceAll(s, "log(1+x^2)", "log(x^2+1)")
	s = strings.ReplaceAll(s, "sqrt(-x^2+1)", "sqrt(1-x^2)")
	return s
}
