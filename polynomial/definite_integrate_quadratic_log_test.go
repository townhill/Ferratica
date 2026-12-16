package polynomial

import "testing"

func TestDefiniteIntegrateString_QuadraticLogRational_TableCases(t *testing.T) {
	tests := []struct {
		name string
		expr string
		want string
	}{
		{
			name: "4.233.1_x2_plus_x_plus_1",
			expr: "log(x)/(x^2+x+1)",
			want: "4*pi^2/27-(2/9)*PolyGamma(1,1/3)",
		},
		{
			name: "4.233.2_x2_minus_x_plus_1",
			expr: "log(x)/(x^2-x+1)",
			want: "2*pi^2/9-(1/3)*PolyGamma(1,1/3)",
		},
		{
			name: "4.233.3_x_log_over_x2_plus_x_plus_1",
			expr: "x*log(x)/(x^2+x+1)",
			want: "-7*pi^2/54+(1/9)*PolyGamma(1,1/3)",
		},
		{
			name: "4.233.4_x_log_over_x2_minus_x_plus_1",
			expr: "x*log(x)/(x^2-x+1)",
			want: "5*pi^2/36-(1/6)*PolyGamma(1,1/3)",
		},
		{
			name: "Generic_Irreducible_Clausen_Form",
			expr: "log(x)/(x^2-2*a*x+1)",
			want: "-(Cl_2(arccos(a)))/(sqrt(1-(a)^2))",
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

func TestDefiniteIntegrateString_QuadraticLogRational_Guards(t *testing.T) {
	if _, err := DefiniteIntegrateString("log(x)/(x^2+2*x+1)", "x", "0", "1"); err == nil {
		t.Fatalf("expected rejection for reducible/non-irreducible quadratic")
	}
	if _, err := DefiniteIntegrateString("log(x)/(x^2-3*x+1)", "x", "0", "1"); err == nil {
		t.Fatalf("expected rejection for real-root quadratic family")
	}
	if _, err := DefiniteIntegrateString("x^2*log(x)/(x^2-x+1)", "x", "0", "1"); err == nil {
		t.Fatalf("expected rejection outside supported x^k*log(x) family (k > 1)")
	}
}
