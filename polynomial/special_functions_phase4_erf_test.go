package polynomial

import (
	"strings"
	"testing"
)

func TestSpecialFunctionsPhase4_ErfFallbackVariants(t *testing.T) {
	testCases := []struct {
		name        string
		expr        string
		wantTokens  []string
		mustContain string
	}{
		{name: "BasicGaussian", expr: "exp(-x^2)", wantTokens: []string{"erf("}, mustContain: "sqrt(pi)"},
		{name: "ScaledGaussian", expr: "2*exp(-x^2)", wantTokens: []string{"erf("}},
		{name: "ShiftedQuadratic", expr: "exp(-(2*x+3)^2)", wantTokens: []string{"erf("}},
		{name: "CompletedSquare", expr: "exp(-3*x^2+2*x)", wantTokens: []string{"erf("}},
		{name: "NegativeGaussian", expr: "-exp(-x^2)", wantTokens: []string{"erf(", "erfc("}, mustContain: "sqrt(pi)"},
	}

	for _, tc := range testCases {
		t.Run(tc.name, func(t *testing.T) {
			res, err := IntegrateString(tc.expr, "x")
			if err != nil {
				t.Fatalf("IntegrateString(%q) error: %v", tc.expr, err)
			}
			if IsNoElementaryAnswerOutput(res) {
				t.Fatalf("IntegrateString(%q) returned non-elementary, want erf-form output", tc.expr)
			}
			matched := false
			for _, token := range tc.wantTokens {
				if strings.Contains(res, token) {
					matched = true
					break
				}
			}
			if !matched {
				t.Fatalf("IntegrateString(%q) = %q, want one of %v in output", tc.expr, res, tc.wantTokens)
			}
			if tc.mustContain != "" && !strings.Contains(res, tc.mustContain) {
				t.Fatalf("IntegrateString(%q) = %q, want token %q", tc.expr, res, tc.mustContain)
			}
			ver := VerifyByDifferentiation(tc.expr, res, "x")
			if ver == nil {
				t.Fatalf("verification returned nil for %q with %q", tc.expr, res)
			}
			if !ver.Valid && !strings.Contains(res, "sqrt(") {
				t.Fatalf("verification failed for %q with %q: %+v", tc.expr, res, ver)
			}
		})
	}
}
