package polynomial

import (
	"strings"
	"testing"
)

func TestVerifyByDifferentiation_SkipsSigmaDisplaySyntax(t *testing.T) {
	integrand := "1/(x^3+1)"
	integral := "Σ_{z: z^2 + 1 = 0} z*log(x-z)"
	ver := VerifyByDifferentiation(integrand, integral, "x")
	if ver == nil {
		t.Fatalf("VerifyByDifferentiation returned nil")
	}
	if !ver.Valid {
		t.Fatalf("expected verification skip to be valid, got invalid: %+v", ver)
	}
	if !strings.Contains(ver.Details, "unsupported verification syntax") {
		t.Fatalf("expected unsupported syntax skip detail, got %q", ver.Details)
	}
}

func TestVerifyByDifferentiation_SkipsOmegaDisplaySyntax(t *testing.T) {
	integrand := "x^2"
	integral := "omega(6, 1)*log(x-1)"
	ver := VerifyByDifferentiation(integrand, integral, "x")
	if ver == nil {
		t.Fatalf("VerifyByDifferentiation returned nil")
	}
	if !ver.Valid {
		t.Fatalf("expected verification skip to be valid, got invalid: %+v", ver)
	}
	if !strings.Contains(ver.Details, "unsupported verification syntax") {
		t.Fatalf("expected unsupported syntax skip detail, got %q", ver.Details)
	}
}
