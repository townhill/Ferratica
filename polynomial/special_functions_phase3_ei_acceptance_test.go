package polynomial

import (
	"strings"
	"testing"
)

func TestSpecialFunctionsPhase3_EiAcceptanceCoverage(t *testing.T) {
	testCases := []struct {
		name string
		expr string
	}{
		{name: "EiBasic", expr: "exp(x)/x"},
		{name: "EiScaledExponent", expr: "exp(2*x)/x"},
		{name: "EiNegativeExponent", expr: "exp(-x)/x"},
		{name: "EiShiftedPole", expr: "exp(x)/(x+1)"},
		{name: "EiShiftedAffine", expr: "exp(x+2)/(x+3)"},
	}

	for _, tc := range testCases {
		t.Run(tc.name, func(t *testing.T) {
			res, err := IntegrateString(tc.expr, "x")
			if err != nil {
				t.Fatalf("IntegrateString(%q) error: %v", tc.expr, err)
			}
			if IsNoElementaryAnswerOutput(res) {
				t.Fatalf("IntegrateString(%q) returned non-elementary, want Ei-form output", tc.expr)
			}
			if !strings.Contains(res, "Ei(") {
				t.Fatalf("IntegrateString(%q) = %q, want Ei(...) in output", tc.expr, res)
			}
			if strings.Contains(res, "t") && strings.Contains(res, "exp(t") {
				t.Fatalf("IntegrateString(%q) leaked internal substitution variable: %q", tc.expr, res)
			}
			ver := VerifyByDifferentiation(tc.expr, res, "x")
			if ver == nil || !ver.Valid {
				t.Fatalf("verification failed for %q with %q: %+v", tc.expr, res, ver)
			}
		})
	}
}
