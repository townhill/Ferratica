package polynomial

import (
	"strings"
	"testing"
)

func TestResidueIntegralString_RationalFullLine(t *testing.T) {
	got, err := ResidueIntegralString("1/(x^2+1)", "x")
	if err != nil {
		t.Fatalf("ResidueIntegralString returned error: %v", err)
	}
	diff, err := SimplifyString("(("+got+")-(pi))", "x")
	if err != nil {
		t.Fatalf("SimplifyString returned error: %v", err)
	}
	if strings.TrimSpace(diff) != "0" {
		t.Fatalf("ResidueIntegralString(1/(x^2+1)) = %q, want pi", got)
	}
}

func TestResidueIntegralString_OscillatoryFamilies(t *testing.T) {
	got, err := ResidueIntegralString("cos(x)/(x^2+1)", "x")
	if err != nil {
		t.Fatalf("ResidueIntegralString(cos) returned error: %v", err)
	}
	if compact := strings.ReplaceAll(got, " ", ""); compact != "pi*exp(-1)" && compact != "exp(-1)*pi" && compact != "pi/exp(1)" {
		t.Fatalf("ResidueIntegralString(cos(x)/(x^2+1)) = %q, want pi*exp(-1) or pi/exp(1)", got)
	}

	got, err = ResidueIntegralString("sin(x)/(x^2+1)", "x")
	if err != nil {
		t.Fatalf("ResidueIntegralString(sin) returned error: %v", err)
	}
	if strings.TrimSpace(got) != "0" {
		t.Fatalf("ResidueIntegralString(sin(x)/(x^2+1)) = %q, want 0", got)
	}
}

func TestResidueIntegralString_RejectsUnsupportedFamilies(t *testing.T) {
	_, err := ResidueIntegralString("1/(x^2-1)", "x")
	if err == nil || !strings.Contains(err.Error(), "real-axis poles") {
		t.Fatalf("expected real-axis pole rejection, got %v", err)
	}

	_, err = ResidueIntegralString("1/x", "x")
	if err == nil || !strings.Contains(err.Error(), "denominator degree at least numerator degree + 2") {
		t.Fatalf("expected decay rejection, got %v", err)
	}
}
