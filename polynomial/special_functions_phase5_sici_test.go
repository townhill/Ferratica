package polynomial

import (
	"strings"
	"testing"
)

func TestSpecialFunctionsPhase5_SiCiFallbackVariants(t *testing.T) {
	testCases := []struct {
		name      string
		expr      string
		wantToken string
	}{
		{name: "SiBasic", expr: "sin(x)/x", wantToken: "Si("},
		{name: "CiBasic", expr: "cos(x)/x", wantToken: "Ci("},
		{name: "SiScaledArg", expr: "sin(3*x)/x", wantToken: "Si("},
		{name: "CiScaledArg", expr: "cos(5*x)/x", wantToken: "Ci("},
		{name: "SiWithConstantMultiple", expr: "2*sin(3*x)/x", wantToken: "Si("},
		{name: "CiWithReciprocalMultiple", expr: "cos(2*x)/(2*x)", wantToken: "Ci("},
		{name: "SiAffineShift", expr: "sin(3*(x+1))/(x+1)", wantToken: "Si("},
		{name: "CiAffineShift", expr: "cos(2*(x-1))/(x-1)", wantToken: "Ci("},
		{name: "SiShiftedDenominator", expr: "sin(x)/(x+a)", wantToken: "Si("},
		{name: "CiShiftedDenominator", expr: "cos(x)/(x+a)", wantToken: "Ci("},
		{name: "CiSymbolicScale", expr: "cos(a*x)/x", wantToken: "Ci("},
		{name: "SiNegativeScale", expr: "-sin(4*x)/x", wantToken: "Si("},
		{name: "LogTimesSin", expr: "sin(x)*log(x)", wantToken: "Ci("},
		{name: "LogTimesCos", expr: "cos(x)*log(x)", wantToken: "Si("},
	}

	for _, tc := range testCases {
		t.Run(tc.name, func(t *testing.T) {
			res, err := IntegrateString(tc.expr, "x")
			if err != nil {
				t.Fatalf("IntegrateString(%q) error: %v", tc.expr, err)
			}
			if IsNoElementaryAnswerOutput(res) {
				t.Fatalf("IntegrateString(%q) returned non-elementary, want %s output", tc.expr, tc.wantToken)
			}
			if !strings.Contains(res, tc.wantToken) {
				t.Fatalf("IntegrateString(%q) = %q, want token %q", tc.expr, res, tc.wantToken)
			}

			ver := VerifyByDifferentiation(tc.expr, res, "x")
			if ver == nil || !ver.Valid {
				t.Fatalf("verification failed for %q with %q: %+v", tc.expr, res, ver)
			}
		})
	}
}

func TestSpecialFunctionsPhase5_SiCi_NoRegressionElementaryTrigPaths(t *testing.T) {
	testCases := []struct {
		expr         string
		mustContain  string
		mustNotToken string
	}{
		{expr: "sin(x)", mustContain: "cos(x)", mustNotToken: "Si("},
		{expr: "cos(x)", mustContain: "sin(x)", mustNotToken: "Ci("},
	}

	for _, tc := range testCases {
		t.Run(tc.expr, func(t *testing.T) {
			res, err := IntegrateString(tc.expr, "x")
			if err != nil {
				t.Fatalf("IntegrateString(%q) error: %v", tc.expr, err)
			}
			if strings.Contains(res, tc.mustNotToken) {
				t.Fatalf("IntegrateString(%q) unexpectedly used special-function fallback: %q", tc.expr, res)
			}
			if !strings.Contains(res, tc.mustContain) {
				t.Fatalf("IntegrateString(%q) = %q, expected %q", tc.expr, res, tc.mustContain)
			}
			ver := VerifyByDifferentiation(tc.expr, res, "x")
			if ver == nil || !ver.Valid {
				t.Fatalf("verification failed for %q with %q: %+v", tc.expr, res, ver)
			}
		})
	}
}
