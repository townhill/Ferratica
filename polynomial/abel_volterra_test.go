package polynomial

import (
	"strings"
	"testing"
)

func TestAbelIntegralString_PowerLaw(t *testing.T) {
	got, err := AbelIntegralString("1", "t")
	if err != nil {
		t.Fatalf("AbelIntegralString returned error: %v", err)
	}
	for _, want := range []string{"Gamma(1/2)", "Gamma(3/2)", "sqrt(t)"} {
		if !strings.Contains(got, want) {
			t.Fatalf("expected Abel integral to contain %q, got %q", want, got)
		}
	}
}

func TestAbelIntegralString_GeneralAlphaFormal(t *testing.T) {
	got, err := AbelIntegralString("exp(t)", "t", "1/3")
	if err != nil {
		t.Fatalf("AbelIntegralString general alpha returned error: %v", err)
	}
	// "(t-tau)^-1/3" was the old printer's text, which re-parses as ((t-tau)^-1)/3; the exponent
	// -1/3 is now parenthesised (Ferratica-packq).
	for _, want := range []string{"int(", "exp(tau)", "(t-tau)^(-1/3)"} {
		if !strings.Contains(got, want) {
			t.Fatalf("expected general-alpha Abel integral to contain %q, got %q", want, got)
		}
	}
}

func TestInverseAbelString_PowerLaw(t *testing.T) {
	got, err := InverseAbelString("sqrt(t)", "t")
	if err != nil {
		t.Fatalf("InverseAbelString returned error: %v", err)
	}
	if !strings.Contains(got, "Gamma(1/2)") || !strings.Contains(got, "Gamma(3/2)") {
		t.Fatalf("expected inverse Abel power law to contain Gamma ratio data, got %q", got)
	}
}

func TestInverseAbelString_Formal(t *testing.T) {
	got, err := InverseAbelString("exp(t)", "t")
	if err != nil {
		t.Fatalf("InverseAbelString formal returned error: %v", err)
	}
	for _, want := range []string{"1/pi", "diff(", "int(", "sqrt((t - tau))"} {
		if !strings.Contains(got, want) {
			t.Fatalf("expected formal inverse Abel operator to contain %q, got %q", want, got)
		}
	}
}

func TestVolterraConvolutionString_PowerLaw(t *testing.T) {
	got, err := VolterraConvolutionString("tau^(-1/2)", "1", "t")
	if err != nil {
		t.Fatalf("VolterraConvolutionString returned error: %v", err)
	}
	for _, want := range []string{"Gamma(1/2)", "Gamma(3/2)", "sqrt(t)"} {
		if !strings.Contains(got, want) {
			t.Fatalf("expected Volterra convolution to contain %q, got %q", want, got)
		}
	}
}

func TestVolterraConvolutionString_Formal(t *testing.T) {
	got, err := VolterraConvolutionString("exp(-tau)", "exp(t)", "t")
	if err != nil {
		t.Fatalf("VolterraConvolutionString formal returned error: %v", err)
	}
	for _, want := range []string{"int(", "exp(-((t-tau)))", "exp(tau)"} {
		if !strings.Contains(got, want) {
			t.Fatalf("expected formal Volterra convolution to contain %q, got %q", want, got)
		}
	}
}
