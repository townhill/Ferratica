package polynomial

import (
	"strings"
	"testing"
)

func TestPrimitiveCofactorIBPDegreeOneMixedPrimitive(t *testing.T) {
	const integrand = "arcsin(x)*log(x)"
	got, err := IntegrateString(integrand, "x")
	if err != nil {
		t.Fatalf("IntegrateString(%q): %v", integrand, err)
	}
	if strings.TrimSpace(got) == "" || IsNoElementaryAnswerOutput(got) {
		t.Fatalf("IntegrateString(%q) returned %q", integrand, got)
	}
	if !verifyAntiderivativeNumeric(integrand, got, "x", nil) {
		t.Fatalf("candidate for %q failed differentiation check: %s", integrand, got)
	}
}
