package polynomial

import "testing"

func TestDefiniteIntegrateString_FiniteBoseEinsteinFamily(t *testing.T) {
	tests := []struct {
		name  string
		expr  string
		upper string
		want  string
	}{
		{
			name:  "CanonicalScale1",
			expr:  "x/(1-exp(-x))",
			upper: "a",
			want:  "(1/2)*(a)^2-PolyLog(2,exp(-(a)))+pi^2/6-(a)*log(1-exp(-(a)))",
		},
		{
			name:  "ScaledKernel_q2",
			expr:  "x/(1-exp(-2*x))",
			upper: "a",
			want:  "1/4*((1/2)*(2*a)^2-PolyLog(2,exp(-(2*a)))+pi^2/6-(2*a)*log(1-exp(-(2*a))))",
		},
		{
			name:  "CoefficientPreserved",
			expr:  "3*x/(1-exp(-x))",
			upper: "a",
			want:  "3*((1/2)*(a)^2-PolyLog(2,exp(-(a)))+pi^2/6-(a)*log(1-exp(-(a))))",
		},
	}

	for _, tc := range tests {
		t.Run(tc.name, func(t *testing.T) {
			got, err := DefiniteIntegrateString(tc.expr, "x", "0", tc.upper)
			if err != nil {
				t.Fatalf("unexpected error: %v", err)
			}
			if got != tc.want {
				t.Fatalf("unexpected result:\nexpr: %s\nupper: %s\n got: %s\nwant: %s", tc.expr, tc.upper, got, tc.want)
			}
		})
	}
}

func TestDefiniteIntegrateString_FiniteBoseEinsteinFamily_Guards(t *testing.T) {
	if _, err := DefiniteIntegrateString("x/(1-exp(-x))", "x", "0", "-1"); err == nil {
		t.Fatalf("expected rejection for negative finite upper bound")
	}
	if _, err := DefiniteIntegrateString("x/(1-exp(-x))", "x", "0", "x+1"); err == nil {
		t.Fatalf("expected rejection when upper bound depends on integration variable")
	}
	if _, err := DefiniteIntegrateString("x/(1-exp(x))", "x", "0", "a"); err == nil {
		t.Fatalf("expected rejection for non-decaying exponential denominator")
	}
	if _, err := DefiniteIntegrateString("1/(1-exp(-x))", "x", "0", "a"); err == nil {
		t.Fatalf("expected rejection when x numerator power is not 1")
	}
}
