package polynomial

import (
	"strings"
	"testing"
	"time"
)

func TestSpecialFunctionsPhase11_EllipticEFallbackVariants(t *testing.T) {
	testCases := []struct {
		name string
		expr string
	}{
		{name: "HalfSinSquare", expr: "sqrt(1 - 1/2*sin(x)^2)"},
		{name: "EquivalentDivisionForm", expr: "sqrt(1 - sin(x)^2/2)"},
		{name: "ScaledLinearArg", expr: "sqrt(1 - (1/2)*sin(3*x)^2)"},
		{name: "OuterConstantScale", expr: "3*sqrt(1 - (1/2)*sin(x)^2)"},
	}

	for _, tc := range testCases {
		t.Run(tc.name, func(t *testing.T) {
			res, err := IntegrateString(tc.expr, "x")
			if err != nil {
				t.Fatalf("IntegrateString(%q) error: %v", tc.expr, err)
			}
			if !strings.Contains(res, "EllipticE(") {
				t.Fatalf("IntegrateString(%q) = %q, want EllipticE(...) in output", tc.expr, res)
			}
			ver := VerifyByDifferentiation(tc.expr, res, "x")
			if ver == nil || !ver.Valid {
				t.Fatalf("result did not verify by differentiation: expr=%q result=%q details=%v err=%v", tc.expr, res, ver.Details, ver.Error)
			}
		})
	}
}

var ellipticEVariableModulusCases = []string{
	"sqrt(1 - x*sin(x)^2)",
	"2*sqrt(1 - x*sin(3*x)^2)",
	"sqrt(1 + (-x/2)*sin(x)^2)",
}

// Ferratica-2hdo/xfts: process isolation replaces an unjoined goroutine raced against
// time.After. Only PASS/FAIL crosses the process boundary, so each ROW is registered as its own
// case and each subtest becomes a single bounded call. The table is hoisted so the registration
// and the test cannot drift apart. The bound is a LAST-RESORT HANG BOUND.
func init() {
	for _, expr := range ellipticEVariableModulusCases {
		expr := expr
		BLRegisterSubprocCase(blPolySubprocKey("elliptic-e-variable-modulus", expr), func(t *testing.T) {
			res, err := IntegrateString(expr, "x")
			if err != nil {
				t.Fatalf("IntegrateString(%q) error: %v", expr, err)
			}
			if !IsNoElementaryAnswerOutput(res) { // a variable modulus is a decline (undecided), never an EllipticE answer
				t.Fatalf("IntegrateString(%q) = %q, want no elementary antiderivative", expr, res)
			}
			if strings.Contains(res, "EllipticE(") {
				t.Fatalf("IntegrateString(%q) unexpectedly used EllipticE fallback: %q", expr, res)
			}
		})
	}
}

func TestSpecialFunctionsPhase11_EllipticERejectsVariableModulus(t *testing.T) {
	for _, expr := range ellipticEVariableModulusCases {
		expr := expr
		t.Run(expr, func(t *testing.T) {
			BLRunBounded(t, blPolySubprocKey("elliptic-e-variable-modulus", expr),
				parallelLoadTimeout(120*time.Second))
		})
	}
}
