package polynomial

import "testing"

func TestDefiniteIntegrateString_FresnelConstantsHalfline(t *testing.T) {
	tests := []struct {
		name string
		expr string
		want string
	}{
		{
			name: "cos_x_squared",
			expr: "cos(x^2)",
			want: "sqrt(pi/8)",
		},
		{
			name: "sin_x_squared",
			expr: "sin(x^2)",
			want: "sqrt(pi/8)",
		},
		{
			name: "cos_scaled_square",
			expr: "cos(3*x^2)",
			want: "sqrt(pi/(8*(3)))",
		},
		{
			name: "sin_scaled_square",
			expr: "sin(a*x^2)",
			want: "sqrt(pi/(8*(a)))",
		},
	}

	for _, tc := range tests {
		t.Run(tc.name, func(t *testing.T) {
			got, err := DefiniteIntegrateString(tc.expr, "x", "0", "inf")
			if err != nil {
				t.Fatalf("unexpected error: %v", err)
			}
			if got != tc.want {
				t.Fatalf("unexpected result: got %q want %q", got, tc.want)
			}
		})
	}
}

func TestDefiniteIntegrateString_FresnelConstantsGuards(t *testing.T) {
	if _, err := DefiniteIntegrateString("cos(-x^2)", "x", "0", "inf"); err == nil {
		t.Fatalf("expected non-positive scale rejection")
	}
	if _, err := DefiniteIntegrateString("sin(x^3)", "x", "0", "inf"); err == nil {
		t.Fatalf("expected non-quadratic-phase rejection")
	}
	if _, err := definiteIntegrateSpecialOnlyInternal("cos(x^2)", "x", "0", "1", NoOpTracer{}, nil); err == nil {
		t.Fatalf("expected upper-bound rejection for finite interval")
	}
}
