package polynomial

import (
	"strings"
	"testing"
)

func TestExpandStringPolynomialAndPower(t *testing.T) {
	got, err := ExpandString("(x + 1)^3", "x")
	if err != nil {
		t.Fatalf("ExpandString power case returned error: %v", err)
	}
	assertStandaloneEquivalent(t, got, "x^3 + 3*x^2 + 3*x + 1", "x")
	if strings.Contains(got, "(x + 1)^3") {
		t.Fatalf("expected power to be expanded, got %q", got)
	}
}

func TestExpandStringRationalAndExtensionInputs(t *testing.T) {
	got, err := ExpandString("(x + 1)*(y + 1)/(z + 1)", "x")
	if err != nil {
		t.Fatalf("ExpandString rational case returned error: %v", err)
	}
	assertStandaloneEquivalent(t, got, "(x*y + x + y + 1)/(z + 1)", "x")

	ext, err := ExpandString("(x + 1)*(log(y) + 1)", "x")
	if err != nil {
		t.Fatalf("ExpandString extension case returned error: %v", err)
	}
	assertStandaloneEquivalent(t, ext, "x*log(y) + x + log(y) + 1", "x")
	if strings.Contains(ext, "t1") || strings.Contains(ext, "u1") {
		t.Fatalf("expected extension output to stay in user syntax, got %q", ext)
	}
}

func TestExpandStringLeavesNegativePowersStructured(t *testing.T) {
	got, err := ExpandString("(x + 1)^(-1)", "x")
	if err != nil {
		t.Fatalf("ExpandString negative-power case returned error: %v", err)
	}
	assertStandaloneEquivalent(t, got, "1/(x+1)", "x")
}

func TestExpandStringBinomialPowerAvoidsDuplicateTermExplosion(t *testing.T) {
	got, err := ExpandString("(x + 1)*(y + 1)/(z + 1)^20", "x")
	if err != nil {
		t.Fatalf("ExpandString high binomial power case returned error: %v", err)
	}
	for _, want := range []string{
		"z^20",
		"20*z^19",
		"184756*z^10",
		"20*z + 1",
	} {
		if !strings.Contains(got, want) {
			t.Fatalf("expected expanded denominator to contain %q, got %q", want, got)
		}
	}
	if strings.Contains(got, "z*z*z*z") {
		t.Fatalf("expected binomial power to be collected rather than duplicated as raw products, got %q", got)
	}

	sub, err := ExpandString("(z - 1)^3", "z")
	if err != nil {
		t.Fatalf("ExpandString subtraction binomial case returned error: %v", err)
	}
	assertStandaloneEquivalent(t, sub, "z^3 - 3*z^2 + 3*z - 1", "z")
}

func TestExpandStringMultinomialPowerUsesSparseComposition(t *testing.T) {
	got, err := ExpandString("(x + y + z + 1)^12", "x")
	if err != nil {
		t.Fatalf("ExpandString multinomial power case returned error: %v", err)
	}
	assertStandaloneEquivalent(t, got, "(x + y + z + 1)^12", "x")
	for _, want := range []string{
		"x^12",
		"(12*y + 12*z + 12)*x^11",
		"34650*z^4",
		"1320*z",
	} {
		if !strings.Contains(got, want) {
			t.Fatalf("expected multinomial expansion to contain %q, got %q", want, got)
		}
	}
	if strings.Contains(got, "x*x*x") || strings.Contains(got, "y*y*y") || strings.Contains(got, "z*z*z") {
		t.Fatalf("expected multinomial powers to stay collected, got %q", got)
	}
}
