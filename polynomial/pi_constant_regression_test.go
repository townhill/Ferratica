package polynomial

import (
	"strings"
	"testing"
)

func TestPiConstant_CofunctionDifference_ContainsPiHalfTerm(t *testing.T) {
	integrand := "arccos(x)-arcsin(x)"
	result, err := IntegrateString(integrand, "x")
	if err != nil {
		t.Fatalf("IntegrateString(%q) failed: %v", integrand, err)
	}

	if !containsPiHalfTerm(result) {
		t.Fatalf("result %q should contain π/2 term", result)
	}
	normalized := strings.ReplaceAll(result, " ", "")
	if !strings.Contains(normalized, "sqrt(1-(x)^2)") && !strings.Contains(normalized, "sqrt(1-x^2)") {
		t.Fatalf("result %q should retain the algebraic arccos part", result)
	}

	// Use an equivalent integrand form so string-level verification does not depend
	// on the cofunction identity simplifier (arccos(x)-arcsin(x) = 2*arccos(x)-π/2).
	equivalentIntegrand := "2*arccos(x)-π/2"
	ver := VerifyByDifferentiation(equivalentIntegrand, result, "x")
	if ver == nil || !ver.Valid {
		t.Fatalf("verification failed for equivalent integrand %q with result %q: %+v", equivalentIntegrand, result, ver)
	}
}

func TestPiConstant_PiAliases(t *testing.T) {
	tests := []struct {
		name      string
		integrand string
		expected  string
	}{
		{
			name:      "ascii_pi",
			integrand: "sin(pi*x)",
			expected:  "cos(pi*x)",
		},
		{
			name:      "unicode_pi",
			integrand: "sin(π*x)",
			expected:  "cos(π*x)",
		},
	}

	for _, tc := range tests {
		t.Run(tc.name, func(t *testing.T) {
			result, err := IntegrateString(tc.integrand, "x")
			if err != nil {
				t.Fatalf("IntegrateString(%q) failed: %v", tc.integrand, err)
			}
			if !strings.Contains(result, tc.expected) {
				t.Fatalf("result %q does not contain %q", result, tc.expected)
			}

			ver := VerifyByDifferentiation(tc.integrand, result, "x")
			if ver == nil || !ver.Valid {
				t.Fatalf("verification failed for %q with result %q: %+v", tc.integrand, result, ver)
			}
		})
	}
}
