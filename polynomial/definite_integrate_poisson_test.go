package polynomial

import "testing"

func TestDefiniteIntegrateString_PoissonKernelFamilies(t *testing.T) {
	tests := []struct {
		name string
		expr string
		want string
	}{
		{
			name: "cos_kernel_5_4_halfline",
			expr: "cos(a*t)/(x^2+t^2)",
			want: "pi/(2*(x))*exp(-(a)*(x))",
		},
		{
			name: "cos_cos_kernel_5_6",
			expr: "cos(b*t)*cos(a*t)/(x^2+t^2)",
			want: "pi/(2*(x))*exp(-(b)*(x))*cosh((a)*(x))",
		},
		{
			name: "arctan_kernel_5_7",
			expr: "arctan(alpha*t)/(t*(x^2+t^2))",
			want: "(pi/2)*log(1+(alpha)*(x))/((x)^2)",
		},
	}

	for _, tc := range tests {
		t.Run(tc.name, func(t *testing.T) {
			got, err := DefiniteIntegrateString(tc.expr, "t", "0", "inf")
			if err != nil {
				t.Fatalf("unexpected error: %v", err)
			}
			if got != tc.want {
				t.Fatalf("unexpected result: got %q want %q", got, tc.want)
			}
		})
	}
}

func TestDefiniteIntegrateString_PoissonKernelGuards(t *testing.T) {
	if _, err := DefiniteIntegrateString("cos(a*t)/(x^2+2*t^2)", "t", "0", "inf"); err == nil {
		t.Fatalf("expected kernel-shape rejection")
	}
	if _, err := DefiniteIntegrateString("cos(2*t)*cos(5*t)/(x^2+t^2)", "t", "0", "inf"); err == nil {
		t.Fatalf("expected 5.6 ordering guard rejection for alpha > beta")
	}
	if _, err := DefiniteIntegrateString("arctan(alpha*t)/(x^2+t^2)", "t", "0", "inf"); err == nil {
		t.Fatalf("expected missing 1/t factor rejection")
	}
	if _, err := DefiniteIntegrateString("cos((-2)*t)/(x^2+t^2)", "t", "0", "inf"); err == nil {
		t.Fatalf("expected non-positive frequency rejection")
	}
}
