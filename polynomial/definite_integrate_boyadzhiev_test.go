package polynomial

import "testing"

func TestDefiniteIntegrateString_BoyadzhievScopedFamily(t *testing.T) {
	tests := []struct {
		name string
		expr string
		want string
	}{
		{
			name: "example_5_3_1_base_case",
			expr: "log(1+x)/((1+x)*x)",
			want: "pi^2/6",
		},
		{
			name: "example_5_3_1_general_p",
			expr: "log(1+x)/(x*(1+x)^p)",
			want: "PolyGamma(1,p)",
		},
		{
			name: "example_5_3_1_numeric_p",
			expr: "log(1+x)/(x*(1+x)^3)",
			want: "PolyGamma(1,3)",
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

func TestDefiniteIntegrateString_BoyadzhievScopedFamilyGuards(t *testing.T) {
	if _, err := DefiniteIntegrateString("log(1+2*x)/(x*(1+x)^p)", "x", "0", "inf"); err == nil {
		t.Fatalf("expected log(1+x) structure guard rejection")
	}
	if _, err := DefiniteIntegrateString("log(1+x)/(x*(1+x)^0)", "x", "0", "inf"); err == nil {
		t.Fatalf("expected positive-p guard rejection")
	}
	if _, err := DefiniteIntegrateString("log(1+x)/(1+x)^p", "x", "0", "inf"); err == nil {
		t.Fatalf("expected missing 1/x factor rejection")
	}
}
