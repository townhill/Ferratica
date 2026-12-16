package polynomial

import (
	"strings"
	"testing"
)

func TestSpecialFunctionsPhase9_FresnelFallbackVariants(t *testing.T) {
	testCases := []struct {
		name      string
		expr      string
		wantToken string
	}{
		{name: "FresnelSBasic", expr: "sin(x^2)", wantToken: "FresnelS("},
		{name: "FresnelCBasic", expr: "cos(x^2)", wantToken: "FresnelC("},
		{name: "FresnelSScaledSquareArg", expr: "sin((2*x)^2)", wantToken: "FresnelS("},
		{name: "FresnelCScaledSquareArg", expr: "cos((3*x)^2)", wantToken: "FresnelC("},
		{name: "FresnelSShiftedSquareArg", expr: "sin((x+1)^2)", wantToken: "FresnelS("},
		{name: "FresnelCShiftedSquareArg", expr: "cos((x-2)^2)", wantToken: "FresnelC("},
		{name: "FresnelSNegativeAffineSquareArg", expr: "sin((-2*x)^2)", wantToken: "FresnelS("},
		{name: "FresnelCNegativeAffineSquareArg", expr: "cos((-3*x)^2)", wantToken: "FresnelC("},
		{name: "FresnelSLinearOverSqrtLinear", expr: "sin(x)/sqrt(1+x)", wantToken: "FresnelS("},
		{name: "FresnelCLinearOverSqrtLinear", expr: "cos(x)/sqrt(1+x)", wantToken: "FresnelC("},
		{name: "FresnelSLinearOverSqrtLinearScaled", expr: "sin(2*x)/sqrt(3*x+4)", wantToken: "FresnelS("},
		{name: "FresnelCLinearOverSqrtLinearScaled", expr: "cos(2*x)/sqrt(3*x+4)", wantToken: "FresnelC("},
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
