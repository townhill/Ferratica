package polynomial

import (
	"strings"
	"testing"
)

func TestCollectStringPolynomialTerms(t *testing.T) {
	got, err := CollectString("y*(x+1) + 2*x + (z+1)*x^2", "x")
	if err != nil {
		t.Fatalf("CollectString polynomial case returned error: %v", err)
	}
	assertStandaloneEquivalent(t, got, "(z+1)*x^2 + (y+2)*x + y", "x")
	if !strings.Contains(got, "x^2") {
		t.Fatalf("expected collected output to preserve the x^2 block, got %q", got)
	}
}

func TestCollectStringMixedRationalAndExtensionCoefficients(t *testing.T) {
	got, err := CollectString("(x + 1)/(y+1) + 2*x/(y+1)", "x")
	if err != nil {
		t.Fatalf("CollectString mixed rational case returned error: %v", err)
	}
	assertStandaloneEquivalent(t, got, "3*x/(y+1) + 1/(y+1)", "x")

	ext, err := CollectString("x*log(y) + 2*log(y) + exp(y)*x^2", "x")
	if err != nil {
		t.Fatalf("CollectString extension coefficient case returned error: %v", err)
	}
	assertStandaloneEquivalent(t, ext, "exp(y)*x^2 + log(y)*x + 2*log(y)", "x")
	if strings.Contains(ext, "t1") || strings.Contains(ext, "u1") {
		t.Fatalf("expected extension coefficients to be rewritten back into user syntax, got %q", ext)
	}
}

func TestCollectStringRejectsLaurentInput(t *testing.T) {
	if _, err := CollectString("x + 1/x", "x"); err == nil {
		t.Fatal("expected Laurent-style input to be rejected")
	}
}
