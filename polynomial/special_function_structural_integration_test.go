package polynomial

import (
	"strings"
	"testing"
)

func TestIntegrateString_StructuralSpecialPrimitivePowerDerivative(t *testing.T) {
	tests := []struct {
		name       string
		integrand  string
		wantTokens []string
	}{
		{
			name:       "erf-square",
			integrand:  "erf(x)*exp(-x^2)",
			wantTokens: []string{"erf(x)^2"},
		},
		{
			name:       "ei-cube",
			integrand:  "Ei(x)^2*exp(x)/x",
			wantTokens: []string{"Ei(x)^3"},
		},
		{
			name:       "fresnel-s-square",
			integrand:  "FresnelS(x)*sin(pi*x^2/2)",
			wantTokens: []string{"FresnelS(x)^2"},
		},
	}
	for _, tc := range tests {
		t.Run(tc.name, func(t *testing.T) {
			got, err := IntegrateString(tc.integrand, "x")
			if err != nil {
				t.Fatalf("IntegrateString(%q) returned error: %v", tc.integrand, err)
			}
			for _, want := range tc.wantTokens {
				if !strings.Contains(got, want) {
					t.Fatalf("IntegrateString(%q) = %q, want token %q", tc.integrand, got, want)
				}
			}
			ver := VerifyByDifferentiation(tc.integrand, strings.TrimSuffix(got, " + C"), "x")
			if ver == nil || !ver.Valid {
				t.Fatalf("candidate did not verify: got=%q verification=%+v", got, ver)
			}
		})
	}
}
