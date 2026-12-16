package polynomial

import (
	"strings"
	"testing"
)

func TestSpecialFunctionsPhase3_EiFallbackVariants(t *testing.T) {
	testCases := []struct {
		name string
		expr string
	}{
		{name: "ShiftedDenominator", expr: "exp(x)/(1+x)"},
		{name: "ScaledExponent", expr: "exp(2*x)/x"},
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
			ver := VerifyByDifferentiation(tc.expr, res, "x")
			if ver == nil || !ver.Valid {
				t.Fatalf("verification failed for %q with %q: %+v", tc.expr, res, ver)
			}
		})
	}
}

func TestSpecialFunctionsPhase3_EiApostolRubiRegressions(t *testing.T) {
	testCases := []struct {
		name     string
		expr     string
		verifyAs string
		variable string
		params   []string
	}{
		{name: "ReciprocalExponentialArgument", expr: "e^(1/t)", verifyAs: "exp(1/t)", variable: "t", params: []string{"e"}},
		{name: "ShiftedNegativeExponentialPole", expr: "1/(e^t*(-1-a+t))", verifyAs: "exp(-t)/(-1-a+t)", variable: "t", params: []string{"a", "e"}},
		{name: "QuadraticEiSubstitution", expr: "e^(t^2)*t/(1+t^2)", verifyAs: "exp(t^2)*t/(1+t^2)", variable: "t", params: []string{"e"}},
		{name: "RepeatedShiftedPoleByParts", expr: "e^t/(1+t)^2", verifyAs: "exp(t)/(1+t)^2", variable: "t", params: []string{"e"}},
		{name: "ExpTimesLogByParts", expr: "e^t*log(1+t)", verifyAs: "exp(t)*log(1+t)", variable: "t", params: []string{"e"}},
	}

	for _, tc := range testCases {
		t.Run(tc.name, func(t *testing.T) {
			res, err := IntegrateStringWithParams(tc.expr, tc.variable, tc.params)
			if err != nil {
				t.Fatalf("IntegrateStringWithParams(%q) error: %v", tc.expr, err)
			}
			if IsNoElementaryAnswerOutput(res) || IsNoElementaryAnswerOutput(res) {
				t.Fatalf("IntegrateStringWithParams(%q) returned non-elementary", tc.expr)
			}
			if !strings.Contains(res, "Ei(") {
				t.Fatalf("IntegrateStringWithParams(%q) = %q, want Ei(...) in output", tc.expr, res)
			}
			if containsExposedInternalVar(res, tc.variable) || strings.Contains(res, "cexp") {
				t.Fatalf("IntegrateStringWithParams(%q) exposed internal variables/constants: %q", tc.expr, res)
			}
			verifyExpr := tc.expr
			if strings.TrimSpace(tc.verifyAs) != "" {
				verifyExpr = tc.verifyAs
			}
			ver := VerifyByDifferentiation(verifyExpr, res, tc.variable)
			if ver == nil || !ver.Valid {
				t.Fatalf("verification failed for %q with %q: %+v", tc.expr, res, ver)
			}
		})
	}
}

func TestSpecialFunctionsPhase3_LogarithmicIntegralChainRule(t *testing.T) {
	testCases := []struct {
		name     string
		expr     string
		variable string
		want     string
	}{
		{
			name:     "ShiftedLogarithmicIntegral",
			expr:     "1/log(1+x)",
			variable: "x",
			want:     "li(1 + x)",
		},
		{
			name:     "ScaledShiftedLogarithmicIntegral",
			expr:     "2/log(1+x)",
			variable: "x",
			want:     "2*li(1 + x)",
		},
		{
			name:     "QuadraticLogarithmicIntegralChain",
			expr:     "2*x/log(1+x^2)",
			variable: "x",
			want:     "li(1 + x^2)",
		},
		{
			name:     "CubicLogarithmicIntegralChain",
			expr:     "3*x^2/log(1+x^3)",
			variable: "x",
			want:     "li(1 + x^3)",
		},
	}

	for _, tc := range testCases {
		t.Run(tc.name, func(t *testing.T) {
			res, err := IntegrateString(tc.expr, tc.variable)
			if err != nil {
				t.Fatalf("IntegrateString(%q) error: %v", tc.expr, err)
			}
			if IsNoElementaryAnswerOutput(res) {
				t.Fatalf("IntegrateString(%q) returned non-elementary: %q", tc.expr, res)
			}
			if !strings.Contains(res, tc.want) {
				t.Fatalf("IntegrateString(%q) = %q, want substring %q", tc.expr, res, tc.want)
			}
			ver := VerifyByDifferentiation(tc.expr, res, tc.variable)
			if ver == nil || !ver.Valid || ver.IsSkipped() {
				t.Fatalf("verification failed for %q with %q: %+v", tc.expr, res, ver)
			}
		})
	}
}
