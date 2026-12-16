package polynomial

import (
	"strings"
	"testing"
)

func TestEb1d_HyperbolicLogDerivativeFastPath(t *testing.T) {
	tests := []struct {
		expr              string
		requiredSubstring string
	}{
		{
			expr:              "sech(x)^2/(tanh(x))",
			requiredSubstring: "log(tanh(x))",
		},
		{
			expr:              "-csch(x)^2/(coth(x))",
			requiredSubstring: "log(coth(x))",
		},
		{
			expr:              "csch(x)^2/(coth(x))",
			requiredSubstring: "log(coth(x))",
		},
	}

	for _, tt := range tests {
		tt := tt
		t.Run(tt.expr, func(t *testing.T) {
			got, err := IntegrateString(tt.expr, "x")
			if err != nil {
				t.Fatalf("IntegrateString(%q) error: %v", tt.expr, err)
			}
			if IsNoElementaryAnswerOutput(got) {
				t.Fatalf("expected elementary antiderivative for %q, got %q", tt.expr, got)
			}
			if !strings.Contains(got, tt.requiredSubstring) {
				t.Fatalf("expected %q to contain %q", got, tt.requiredSubstring)
			}
		})
	}
}
