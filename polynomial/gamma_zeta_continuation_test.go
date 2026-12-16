package polynomial

import (
	"strings"
	"testing"
)

func TestGammaContinuationHelpers(t *testing.T) {
	got, err := GammaPolesString()
	if err != nil {
		t.Fatalf("GammaPolesString returned error: %v", err)
	}
	for _, want := range []string{"[0, -1, -2, ...]", "simple", "(-1)^n/n!"} {
		if !strings.Contains(got, want) {
			t.Fatalf("GammaPolesString output %q missing %q", got, want)
		}
	}

	got, err = GammaResidueString("3")
	if err != nil {
		t.Fatalf("GammaResidueString returned error: %v", err)
	}
	if got != "-1/6" {
		t.Fatalf("GammaResidueString(3) = %q, want %q", got, "-1/6")
	}

	got, err = GammaReflectionString("z")
	if err != nil {
		t.Fatalf("GammaReflectionString returned error: %v", err)
	}
	for _, want := range []string{"Gamma(z)", "Gamma(1 - z)", "pi/sin(pi*z)"} {
		if !strings.Contains(got, want) {
			t.Fatalf("GammaReflectionString output %q missing %q", got, want)
		}
	}

	got, err = GammaRecurrenceString("z", "3")
	if err != nil {
		t.Fatalf("GammaRecurrenceString positive shift returned error: %v", err)
	}
	for _, want := range []string{"Gamma(z)", "z", "z + 1", "z + 2"} {
		if !strings.Contains(got, want) {
			t.Fatalf("GammaRecurrenceString(+3) output %q missing %q", got, want)
		}
	}

	got, err = GammaRecurrenceString("z", "-2")
	if err != nil {
		t.Fatalf("GammaRecurrenceString negative shift returned error: %v", err)
	}
	for _, want := range []string{"Gamma(z)", "z - 1", "z - 2"} {
		if !strings.Contains(got, want) {
			t.Fatalf("GammaRecurrenceString(-2) output %q missing %q", got, want)
		}
	}
}

func TestZetaContinuationHelpers(t *testing.T) {
	got, err := ZetaFunctionalEquationString("s")
	if err != nil {
		t.Fatalf("ZetaFunctionalEquationString returned error: %v", err)
	}
	for _, want := range []string{"zeta(s)", "2^(s)", "Gamma(1 - s)", "zeta(1 - s)"} {
		if !strings.Contains(got, want) {
			t.Fatalf("ZetaFunctionalEquationString output %q missing %q", got, want)
		}
	}

	got, err = ZetaTrivialZerosString()
	if err != nil {
		t.Fatalf("ZetaTrivialZerosString returned error: %v", err)
	}
	if got != "trivial_zeros = [-2, -4, -6, ...]" {
		t.Fatalf("ZetaTrivialZerosString = %q, want %q", got, "trivial_zeros = [-2, -4, -6, ...]")
	}

	cases := []struct {
		order string
		want  string
	}{
		{"2", "pi^2/6"},
		{"4", "pi^4/90"},
		{"6", "pi^6/945"},
	}
	for _, tc := range cases {
		got, err := ZetaEvenValueString(tc.order)
		if err != nil {
			t.Fatalf("ZetaEvenValueString(%s) returned error: %v", tc.order, err)
		}
		if got != tc.want {
			t.Fatalf("ZetaEvenValueString(%s) = %q, want %q", tc.order, got, tc.want)
		}
	}
}

func TestZetaRelatedDataString(t *testing.T) {
	got, err := ZetaRelatedDataString()
	if err != nil {
		t.Fatalf("ZetaRelatedDataString returned error: %v", err)
	}
	for _, want := range []string{"HurwitzZeta", "PolyLog", "LerchPhi", "DirichletL"} {
		if !strings.Contains(got, want) {
			t.Fatalf("ZetaRelatedDataString output %q missing %q", got, want)
		}
	}

	got, err = ZetaRelatedDataString("HurwitzZeta")
	if err != nil {
		t.Fatalf("ZetaRelatedDataString(HurwitzZeta) returned error: %v", err)
	}
	for _, want := range []string{"canonical = HurwitzZeta", "HurwitzZeta(s,a)=sum", "HurwitzZeta(s,a+1)+a^(-s)"} {
		if !strings.Contains(got, want) {
			t.Fatalf("HurwitzZeta data output missing %q:\n%s", want, got)
		}
	}

	got, err = ZetaRelatedDataString("DirichletL")
	if err != nil {
		t.Fatalf("ZetaRelatedDataString(DirichletL) returned error: %v", err)
	}
	for _, want := range []string{"DirichletL(s,chi)", "HurwitzZeta(s,r/k)", "Euler product"} {
		if !strings.Contains(got, want) {
			t.Fatalf("DirichletL data output missing %q:\n%s", want, got)
		}
	}
}
