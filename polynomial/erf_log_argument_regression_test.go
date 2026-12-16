package polynomial

import "testing"

func TestIntegrateString_ErfLogArgumentFamily_NoPanic(t *testing.T) {
	testCases := []string{
		"erf(log(x))",
		"erf(log(x+1))",
		"erf(2*log(x))",
	}

	for _, expr := range testCases {
		t.Run(expr, func(t *testing.T) {
			got, err := IntegrateString(expr, "x")
			if err != nil {
				t.Fatalf("IntegrateString(%q) returned error: %v", expr, err)
			}
			if got == "" {
				t.Fatalf("IntegrateString(%q) returned empty result", expr)
			}
			if containsExposedInternalVar(got, "x") {
				t.Fatalf("IntegrateString(%q) exposed internal variables: %q", expr, got)
			}
		})
	}
}

func TestIntegrateExpr_ErfLogArgumentFamily_ExactCoreNoPanic(t *testing.T) {
	opts := DefaultIntegrateOptions()
	opts.AllowHeuristics = false
	opts.Verify = true

	for _, expr := range []string{"erf(log(x))", "erf(log(x+1))"} {
		t.Run(expr, func(t *testing.T) {
			outcome, err := IntegrateExpr(expr, "x", opts)
			if err != nil {
				t.Fatalf("IntegrateExpr(%q) returned error: %v", expr, err)
			}
			if outcome == nil {
				t.Fatalf("IntegrateExpr(%q) returned nil outcome", expr)
			}
			if outcome.Formatted == "" {
				t.Fatalf("IntegrateExpr(%q) returned empty formatted result", expr)
			}
			if containsExposedInternalVar(outcome.Formatted, "x") {
				t.Fatalf("IntegrateExpr(%q) exposed internal variables: %q", expr, outcome.Formatted)
			}
		})
	}
}
