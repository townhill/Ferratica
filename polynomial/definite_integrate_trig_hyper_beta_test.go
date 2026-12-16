package polynomial

import "testing"

func TestDefiniteIntegrateString_TrigBetaPiOverTwo(t *testing.T) {
	tests := []struct {
		name string
		expr string
		want string
	}{
		{
			name: "SinCosPowers",
			expr: "sin(x)^2*cos(x)^3",
			want: "1/2*Gamma(3/2)*Gamma(2)*(Gamma((3/2)+(2)))^(-1)",
		},
		{
			name: "CosOnlyPower",
			expr: "cos(x)^3",
			want: "1/2*Gamma(1/2)*Gamma(2)*(Gamma((1/2)+(2)))^(-1)",
		},
	}

	for _, tc := range tests {
		t.Run(tc.name, func(t *testing.T) {
			got, err := DefiniteIntegrateString(tc.expr, "x", "0", "pi/2")
			if err != nil {
				t.Fatalf("unexpected error: %v", err)
			}
			if got != tc.want {
				t.Fatalf("unexpected result:\nexpr: %s\n got: %s\nwant: %s", tc.expr, got, tc.want)
			}
		})
	}
}

func TestDefiniteIntegrateString_HyperbolicBetaHalfline(t *testing.T) {
	tests := []struct {
		name string
		expr string
		want string
	}{
		{
			name: "TanhSechPowers",
			expr: "tanh(x)^2*sech(x)^3",
			want: "1/2*Gamma(3/2)*Gamma(3/2)*(Gamma((3/2)+(3/2)))^(-1)",
		},
		{
			name: "SinhCoshPowers",
			expr: "sinh(x)^2*cosh(x)^(-5)",
			want: "1/2*Gamma(3/2)*Gamma(3/2)*(Gamma((3/2)+(3/2)))^(-1)",
		},
	}

	for _, tc := range tests {
		t.Run(tc.name, func(t *testing.T) {
			got, err := DefiniteIntegrateString(tc.expr, "x", "0", "inf")
			if err != nil {
				t.Fatalf("unexpected error: %v", err)
			}
			if got != tc.want {
				t.Fatalf("unexpected result:\nexpr: %s\n got: %s\nwant: %s", tc.expr, got, tc.want)
			}
		})
	}
}

func TestDefiniteIntegrateString_TrigHyperBeta_Guards(t *testing.T) {
	ClearAssumptions()
	defer ClearAssumptions()
	if _, err := DefiniteIntegrateString("sin(x)^(-2)*cos(x)", "x", "0", "pi/2"); err == nil {
		t.Fatalf("expected divergence guard rejection for trig endpoint singularity")
	}
	if _, err := DefiniteIntegrateString("sin(x)^a*cos(x)^2", "x", "0", "pi/2"); err == nil {
		t.Fatalf("expected symbolic trig beta exponent rejection without assumptions")
	}
	if _, err := DefiniteIntegrateString("tanh(x)^2", "x", "0", "inf"); err == nil {
		t.Fatalf("expected rejection for missing sech/cosh decay factor")
	}
	if _, err := DefiniteIntegrateString("tanh(x)^a*sech(x)^3", "x", "0", "inf"); err == nil {
		t.Fatalf("expected symbolic tanh beta exponent rejection without assumptions")
	}
	if _, err := DefiniteIntegrateString("sinh(x)^2*cosh(x)^(-1)", "x", "0", "inf"); err == nil {
		t.Fatalf("expected rejection for divergent sinh/cosh exponent sum")
	}
	if _, err := DefiniteIntegrateString("sinh(x)^a*cosh(x)^(-5)", "x", "0", "inf"); err == nil {
		t.Fatalf("expected symbolic sinh beta exponent rejection without assumptions")
	}
}
