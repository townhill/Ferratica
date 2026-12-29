package polynomial

import (
	"strings"
	"testing"

	"ferratica/parser"
)

// TestSpecialFunctionsPhase13_ClausenFallback_LogSineFamily: the route's Clausen answers for this family are right
// only where the log's argument is positive, so it declines them (Ferratica-lowhx) and the family is
// answered by polylogarithms of exp(i*u), which must still verify and be right on the real line.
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
			if strings.Contains(res, "Cl_2(") || !strings.Contains(res, "polylog(") {
				t.Fatalf("IntegrateString(%q) = %q, want polylog(...) output", tc.expr, res)
			}
			if bad, _ := lowhxRealLineMismatches(t, tc.expr, res, []float64{-5.5, -2.3, -0.6, 0.4, 1.3, 2.3, 4.7, 6.1}); len(bad) > 0 {
				t.Fatalf("IntegrateString(%q) = %q is wrong on the real line: %v", tc.expr, res, bad)
			}
			ver := VerifyByDifferentiation(tc.expr, res, "x")
			if ver == nil || !ver.Valid {
				t.Fatalf("result did not verify by differentiation: expr=%q result=%q details=%v err=%v", tc.expr, res, ver.Details, ver.Error)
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

// TestSpecialFunctionsPhase13_ClausenDirectDeclinesWrongBranch: the direct route matches log(c*sin(u)) and declines,
// since its Clausen answer is refuted where c*sin(u) < 0 (Ferratica-lowhx).
func TestSpecialFunctionsPhase13_ClausenDirectDeclinesWrongBranch(t *testing.T) {
	for _, expr := range []string{"log(sin(x))", "log(2*sin(x))", "log(cos(x))", "log(3*sin(2*x+1))"} {
		parsed, errs := parser.Parse(expr)
		if len(errs) > 0 {
			t.Fatalf("parse %q: %v", expr, errs)
		}
		if _, ok := extractDirectClausenPhase13Integrand(parsed, "x"); !ok {
			t.Fatalf("%s no longer matches the direct Clausen route; the test would not exercise its gate", expr)
		}
		if got, ok := tryIntegrateClausenPhase13Direct(parsed, expr, "x"); ok {
			t.Fatalf("direct Clausen route shipped %q for %s, wrong wherever the log's argument is negative", got, expr)
		}
	}
}
