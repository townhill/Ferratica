package polynomial

import (
	"strings"
	"testing"
)

func TestDefiniteIntegrateString_GammaLogMoment_N0ToN4(t *testing.T) {
	tests := []struct {
		name string
		expr string
		want string
	}{
		{
			name: "n0",
			expr: "exp(-2*x)",
			want: "Gamma(1)*(2)^(-(1))",
		},
		{
			name: "n1",
			expr: "exp(-2*x)*log(x)",
			want: "Gamma(1)*(2)^(-(1))*(Digamma(1)-log(2))",
		},
		{
			name: "n2",
			expr: "exp(-2*x)*log(x)^2",
			want: "Gamma(1)*(2)^(-(1))*(((Digamma(1)-log(2)))^2+PolyGamma(1,1))",
		},
		{
			name: "n3",
			expr: "exp(-2*x)*log(x)^3",
			want: "Gamma(1)*(2)^(-(1))*(((Digamma(1)-log(2)))^3+3*((Digamma(1)-log(2)))*PolyGamma(1,1)+PolyGamma(2,1))",
		},
		{
			name: "n4",
			expr: "exp(-2*x)*log(x)^4",
			want: "Gamma(1)*(2)^(-(1))*(((Digamma(1)-log(2)))^4+6*((Digamma(1)-log(2)))^2*PolyGamma(1,1)+3*(PolyGamma(1,1))^2+4*((Digamma(1)-log(2)))*PolyGamma(2,1)+PolyGamma(3,1))",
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

func TestDefiniteIntegrateString_GammaLogMoment_ScaledAndShifted(t *testing.T) {
	got, err := DefiniteIntegrateString("x^2*exp(-x/3)*log(x)", "x", "0", "inf")
	if err != nil {
		t.Fatalf("unexpected error for scaled decay: %v", err)
	}
	want := "Gamma(3)*(1/3)^(-(3))*(Digamma(3)-log(1/3))"
	if got != want {
		t.Fatalf("unexpected scaled result:\n got: %s\nwant: %s", got, want)
	}

	ClearAssumptions()
	defer ClearAssumptions()
	if _, err := AssumeString("a", "positive"); err != nil {
		t.Fatalf("failed to set a assumption: %v", err)
	}

	got, err = DefiniteIntegrateString("x^(a-1)*exp(-2*x)*log(x)^3", "x", "0", "oo")
	if err != nil {
		t.Fatalf("unexpected error for assumed-positive symbolic shift: %v", err)
	}
	required := []string{
		"Gamma(a)*(2)^(-(a))",
		"Digamma(a)-log(2)",
		"PolyGamma(1,a)",
		"PolyGamma(2,a)",
	}
	for _, token := range required {
		if !strings.Contains(got, token) {
			t.Fatalf("symbolic shift output missing %q: %s", token, got)
		}
	}
}

func TestDefiniteIntegrateString_GammaLogMoment_Guards(t *testing.T) {
	ClearAssumptions()
	defer ClearAssumptions()
	if _, err := DefiniteIntegrateString("x^(-1)*exp(-x)", "x", "0", "inf"); err == nil {
		t.Fatalf("expected divergence guard rejection for alpha <= 0")
	}
	if _, err := DefiniteIntegrateString("x^(a-1)*exp(-x)", "x", "0", "inf"); err == nil {
		t.Fatalf("expected symbolic alpha rejection without positivity assumptions")
	}
	if _, err := DefiniteIntegrateString("exp(x)*log(x)", "x", "0", "inf"); err == nil {
		t.Fatalf("expected rejection for non-decaying exponential")
	}
	if _, err := DefiniteIntegrateString("exp(-x)*log(x)^5", "x", "0", "inf"); err == nil {
		t.Fatalf("expected rejection for unsupported log power")
	}
}
