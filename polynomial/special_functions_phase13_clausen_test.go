package polynomial

import (
	"strings"
	"testing"
)

func TestSpecialFunctionsPhase13_ClausenFallback_LogSineFamily(t *testing.T) {
	testCases := []struct {
		name string
		expr string
	}{
		{name: "Base", expr: "log(sin(x))"},
		{name: "CosShift", expr: "log(cos(x))"},
		{name: "ShiftedAffine", expr: "log(sin(2*x))"},
		{name: "Scaled", expr: "3*log(sin(x))"},
		{name: "ConstantMultipleInsideLog", expr: "log(sqrt(2)*sin(x+pi/4))"},
		{name: "SinPlusCosShift", expr: "log(sin(x)+cos(x))"},
	}

	for _, tc := range testCases {
		t.Run(tc.name, func(t *testing.T) {
			res, err := IntegrateString(tc.expr, "x")
			if err != nil {
				t.Fatalf("IntegrateString(%q) error: %v", tc.expr, err)
			}
			if !strings.Contains(res, "Cl_2(") {
				t.Fatalf("IntegrateString(%q) = %q, want Cl_2(...) output", tc.expr, res)
			}
			ver := VerifyByDifferentiation(tc.expr, res, "x")
			if ver == nil || !ver.Valid {
				t.Fatalf("result did not verify by differentiation: expr=%q result=%q details=%v err=%v", tc.expr, res, ver.Details, ver.Error)
			}
			if (tc.name == "ConstantMultipleInsideLog" || tc.name == "SinPlusCosShift") && strings.Contains(res, "log(sqrt(2))") {
				t.Fatalf("IntegrateString(%q) = %q, want simplified log(2)-based output", tc.expr, res)
			}
		})
	}
}

func TestSpecialFunctionsPhase13_ClausenFallback_GuardUnrelatedLog(t *testing.T) {
	res, err := IntegrateString("log(x)", "x")
	if err != nil {
		t.Fatalf("IntegrateString(log(x)) error: %v", err)
	}
	if strings.Contains(res, "Cl_2(") {
		t.Fatalf("IntegrateString(log(x)) unexpectedly used Cl_2 fallback: %q", res)
	}
}
