package polynomial

import "testing"

func TestDefiniteIntegrateString_LogRationalPolyLog(t *testing.T) {
	tests := []struct {
		name string
		expr string
		want string
	}{
		{
			name: "NoLogPower",
			expr: "1/(1+x)",
			want: "-(PolyLog(1,-1))",
		},
		{
			name: "FirstLogPower",
			expr: "log(x)/(1+x)",
			want: "PolyLog(2,-1)",
		},
		{
			name: "SecondLogPower",
			expr: "log(x)^2/(1+x)",
			want: "(-2)*(PolyLog(3,-1))",
		},
		{
			name: "MinusAffineScale",
			expr: "log(x)/(1-x/2)",
			want: "(-2)*(PolyLog(2,1/2))",
		},
		{
			name: "WithCoefficient",
			expr: "3*log(x)/(1+x)",
			want: "3*PolyLog(2,-1)",
		},
	}

	for _, tc := range tests {
		t.Run(tc.name, func(t *testing.T) {
			got, err := DefiniteIntegrateString(tc.expr, "x", "0", "1")
			if err != nil {
				t.Fatalf("unexpected error: %v", err)
			}
			if got != tc.want {
				t.Fatalf("unexpected result:\nexpr: %s\n got: %s\nwant: %s", tc.expr, got, tc.want)
			}
		})
	}
}

func TestDefiniteIntegrateString_LogRationalPolyLog_Guards(t *testing.T) {
	if _, err := DefiniteIntegrateString("1/(1-2*x)", "x", "0", "1"); err == nil {
		t.Fatalf("expected pole guard rejection on [0,1]")
	}
	if _, err := definiteIntegrateSpecialOnlyInternal("x/(1+x)", "x", "0", "1", NoOpTracer{}, nil); err == nil {
		t.Fatalf("expected rejection for non-log numerator family")
	}
	if _, err := definiteIntegrateSpecialOnlyInternal("1/(1+x)", "x", "0", "2", NoOpTracer{}, nil); err == nil {
		t.Fatalf("expected upper-bound rejection")
	}
}
