package polynomial

import (
	"strings"
	"testing"
)

// Khristo Ch.2/Ch.4 (parameter differentiation + ODE / Laplace-Fourier techniques)
// motivates these special-function families. We assert they remain available in
// symbolic output and still verify by differentiation.
func TestKhristoParameterODE_SpecialFunctionFamilies(t *testing.T) {
	tests := []struct {
		name        string
		expr        string
		mustContain string
		altContains string
	}{
		{
			name:        "EiShiftedDenominator",
			expr:        "exp(x)/(x+1)",
			mustContain: "Ei(",
		},
		{
			name:        "EiScaledExponent",
			expr:        "exp(2*x)/x",
			mustContain: "Ei(",
		},
		{
			name:        "SiKernel",
			expr:        "sin(x)/x",
			mustContain: "Si(",
		},
		{
			name:        "CiKernel",
			expr:        "cos(x)/x",
			mustContain: "Ci(",
			altContains: "ci(",
		},
	}

	for _, tc := range tests {
		t.Run(tc.name, func(t *testing.T) {
			got, err := IntegrateString(tc.expr, "x")
			if err != nil {
				t.Fatalf("IntegrateString(%q) error: %v", tc.expr, err)
			}
			if got == "" || IsNoElementaryAnswerOutput(got) {
				t.Fatalf("IntegrateString(%q) returned %q", tc.expr, got)
			}

			hasPrimary := strings.Contains(got, tc.mustContain)
			hasAlt := tc.altContains != "" && strings.Contains(got, tc.altContains)
			if !hasPrimary && !hasAlt {
				t.Fatalf("IntegrateString(%q) = %q, expected %q", tc.expr, got, tc.mustContain)
			}

			ver := VerifyByDifferentiation(tc.expr, got, "x")
			if ver == nil || !ver.Valid {
				t.Fatalf("verification failed for %q -> %q: %+v", tc.expr, got, ver)
			}
		})
	}
}
