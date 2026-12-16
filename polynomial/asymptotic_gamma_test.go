package polynomial

import (
	"strings"
	"testing"
)

func TestStirlingString_N(t *testing.T) {
	got, err := StirlingString("n", "2")
	if err != nil {
		t.Fatalf("StirlingString returned error: %v", err)
	}
	if !strings.Contains(got, "sqrt(2*pi)") {
		t.Fatalf("missing Stirling prefactor in %q", got)
	}
	if !strings.Contains(got, "exp((1/12)/(n) - (1/360)/(n)^3)") {
		t.Fatalf("missing Bernoulli correction in %q", got)
	}
	if !strings.Contains(got, "log-relative remainder = O(1/((n)^5))") {
		t.Fatalf("missing remainder scale in %q", got)
	}
}

func TestAsymptoticString_LogGamma(t *testing.T) {
	got, err := AsymptoticString("log(Gamma(x))", "x", "inf", "2")
	if err != nil {
		t.Fatalf("AsymptoticString returned error: %v", err)
	}
	if !strings.Contains(got, "((x)-(1/2))*log(x)") {
		t.Fatalf("missing leading log-gamma term in %q", got)
	}
	if !strings.Contains(got, "(1/12)/(x) - (1/360)/(x)^3") {
		t.Fatalf("missing Bernoulli corrections in %q", got)
	}
	if !strings.Contains(got, "remainder = O(1/((x)^5))") {
		t.Fatalf("missing remainder scale in %q", got)
	}
}

func TestAsymptoticString_GammaRatio(t *testing.T) {
	got, err := AsymptoticString("Gamma(x+1)/Gamma(x)", "x", "inf", "1")
	if err != nil {
		t.Fatalf("AsymptoticString ratio returned error: %v", err)
	}
	if !strings.Contains(got, "exp((") || !strings.Contains(got, "log(x + 1)") {
		t.Fatalf("missing ratio structure in %q", got)
	}
}
