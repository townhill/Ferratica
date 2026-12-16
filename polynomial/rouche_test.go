package polynomial

import (
	"strings"
	"testing"
)

func TestCountZerosAnnulusString_PolynomialFamilies(t *testing.T) {
	got, err := CountZerosAnnulusString("z*(z-2)", "z", "0", "1", "3")
	if err != nil {
		t.Fatalf("CountZerosAnnulusString returned error: %v", err)
	}
	if got != "1" {
		t.Fatalf("CountZerosAnnulusString returned %q, want 1", got)
	}
}

func TestDominantTermZerosString_CertifiedCounts(t *testing.T) {
	got, err := DominantTermZerosString("z^3 + 3*z^2 + 1", "z", "0", "4")
	if err != nil {
		t.Fatalf("DominantTermZerosString returned error: %v", err)
	}
	for _, want := range []string{"zeros = 3", "dominant_term = z^3"} {
		if !strings.Contains(got, want) {
			t.Fatalf("DominantTermZerosString output %q missing %q", got, want)
		}
	}

	got, err = DominantTermZerosString("1 + z^4", "z", "0", "1/2")
	if err != nil {
		t.Fatalf("DominantTermZerosString(constant-dominant) returned error: %v", err)
	}
	if !strings.Contains(got, "zeros = 0") {
		t.Fatalf("DominantTermZerosString constant-dominant output %q missing zeros = 0", got)
	}
}

func TestRoucheCountString_CertifiedReferenceCount(t *testing.T) {
	got, err := RoucheCountString("z^3 + 3*z^2 + 1", "z^3", "z", "0", "4")
	if err != nil {
		t.Fatalf("RoucheCountString returned error: %v", err)
	}
	for _, want := range []string{"zeros = 3", "dominant_term = z^3"} {
		if !strings.Contains(got, want) {
			t.Fatalf("RoucheCountString output %q missing %q", got, want)
		}
	}
}

func TestRoucheCountString_RejectsUncertifiedCase(t *testing.T) {
	_, err := RoucheCountString("z^3 + 3*z^2 + 1", "z^3", "z", "0", "2")
	if err == nil || !strings.Contains(err.Error(), "could not certify") {
		t.Fatalf("expected uncertified Rouché failure, got %v", err)
	}
}
