package polynomial

import "testing"

func TestHyperbolicChainRuleCompositions(t *testing.T) {
	tests := []struct {
		name string
		expr string
		want string
	}{
		{"sinh_quadratic", "sinh(x^2)*2*x", "cosh(x^2)"},
		{"cosh_quadratic", "cosh(x^2)*2*x", "sinh(x^2)"},
		{"tanh_quadratic", "tanh(x^2)*2*x", "log(cosh(x^2))"},
		{"sinh_nested_trig", "sinh(sin(x))*cos(x)", "cosh(sin(x))"},
		{"cosh_nested_exp", "cosh(exp(x))*exp(x)", "sinh(exp(x))"},
	}

	for _, tt := range tests {
		t.Run(tt.name, func(t *testing.T) {
			got, err := IntegrateString(tt.expr, "x")
			if err != nil {
				t.Fatalf("IntegrateString error: %v", err)
			}
			if IsNoElementaryAnswerOutput(got) {
				t.Fatalf("unexpected Non-elementary result for %s", tt.expr)
			}
			if ver := VerifyByDifferentiation(tt.expr, got, "x"); ver == nil || !ver.Valid {
				t.Fatalf("verification failed for %s -> %s: %+v", tt.expr, got, ver)
			}
			if tt.want != "" && got != tt.want {
				t.Fatalf("unexpected antiderivative for %s: got %q want %q", tt.expr, got, tt.want)
			}
		})
	}
}
