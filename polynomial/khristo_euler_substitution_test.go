package polynomial

import (
	"strings"
	"testing"
)

// Regression family from Khristo Ch.1 Euler-substitution style quadratic-radical
// integrals (first/second/third Euler substitutions).
func TestKhristoEulerSubstitution_QuadraticRadicalFamily(t *testing.T) {
	tests := []struct {
		name        string
		expr        string
		mustContain string
	}{
		{
			name:        "FirstEulerStyle",
			expr:        "1/sqrt(x^2+x+1)",
			mustContain: "log(",
		},
		{
			name:        "SecondEulerStyle",
			expr:        "1/sqrt(x^2-1)",
			mustContain: "arccosh(",
		},
		{
			name:        "ThirdEulerStyle",
			expr:        "1/(x*sqrt(1-2*x-x^2))",
			mustContain: "log(",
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
			matched := strings.Contains(got, tc.mustContain)
			if !matched && tc.mustContain == "arccosh(" && strings.Contains(got, "log(") {
				matched = true
			}
			if !matched {
				t.Fatalf("IntegrateString(%q) = %q, expected %q", tc.expr, got, tc.mustContain)
			}
			if containsExposedInternalVar(got, "x") {
				t.Fatalf("IntegrateString(%q) leaked internal vars: %q", tc.expr, got)
			}

			ver := VerifyByDifferentiation(tc.expr, got, "x")
			if ver == nil || !ver.Valid {
				t.Fatalf("verification failed for %q -> %q: %+v", tc.expr, got, ver)
			}
		})
	}
}
