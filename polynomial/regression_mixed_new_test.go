package polynomial

import (
	"strings"
	"testing"
)

func TestMixedCrashRepro(t *testing.T) {
	tests := []struct {
		name string
		expr string
	}{
		{
			name: "Log_over_1+sqrt(x)",
			expr: "log(x) / (1 + sqrt(x))",
		},
		{
			name: "Exp_over_1+sqrt(exp)",
			expr: "exp(x) / (1 + sqrt(exp(x)))",
		},
		{
			name: "Sin_over_1+sqrt(sin)",
			expr: "sin(x) / (1 + sqrt(sin(x)))",
		},
		{
			name: "Log_over_sqrt(x)",
			expr: "log(x) / sqrt(x)",
		},
		{
			name: "Exp_times_sqrt(exp+1)",
			expr: "exp(x) * sqrt(exp(x) + 1)",
		},
		{
			name: "Exp_times_Sin",
			expr: "exp(x) * sin(x)",
		},
		{
			name: "Exp_times_Tan",
			expr: "exp(x) * tan(x)",
		},
		{
			name: "Sin_times_Log",
			expr: "sin(x) * log(x)",
		},
		{
			name: "Sqrt_times_Log",
			expr: "sqrt(x) * log(x)",
		},
		{
			name: "X_over_Sqrt_1_minus_x2_times_Log",
			expr: "x / sqrt(1-x^2) * log(x)",
		},
	}

	for _, tt := range tests {
		t.Run(tt.name, func(t *testing.T) {
			tracer := NewConsoleTracer()
			res, err := IntegrateString(tt.expr, "x", tracer)
			if err != nil {
				t.Logf("Integration error: %v", err)
				if strings.Contains(err.Error(), "incompatible field variables") {
					t.Fatalf("Reproduced incompatible field variables error: %v", err)
				}
				// Fail on panic or unexpected errors, but some "non-elementary" errors might be returned as errors depending on API
			} else {
				t.Logf("Result: %s", res)
				if IsNoElementaryAnswerOutput(res) {
					t.Logf("Result is Non-elementary")
				}
			}
		})
	}
}
