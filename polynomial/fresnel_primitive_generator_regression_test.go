package polynomial

import (
	"strings"
	"testing"
)

func TestIntegrateString_FresnelPrimitiveGeneratorByParts(t *testing.T) {
	testCases := []struct {
		name       string
		expr       string
		wantTokens []string
	}{
		{name: "FresnelCBase", expr: "FresnelC(x)", wantTokens: []string{"FresnelC(", "sin("}},
		{name: "FresnelSBase", expr: "FresnelS(x)", wantTokens: []string{"FresnelS(", "cos("}},
		{name: "FresnelCAffine", expr: "FresnelC(2*x+1)", wantTokens: []string{"FresnelC(", "sin("}},
		{name: "FresnelSAffine", expr: "FresnelS(3*x-2)", wantTokens: []string{"FresnelS(", "cos("}},
	}

	for _, tc := range testCases {
		t.Run(tc.name, func(t *testing.T) {
			got, err := IntegrateString(tc.expr, "x")
			if err != nil {
				t.Fatalf("IntegrateString(%q) returned error: %v", tc.expr, err)
			}
			if IsNoElementaryAnswerOutput(got) {
				t.Fatalf("IntegrateString(%q) unexpectedly returned non-elementary", tc.expr)
			}
			for _, token := range tc.wantTokens {
				if !strings.Contains(got, token) {
					t.Fatalf("IntegrateString(%q) = %q; expected token %q", tc.expr, got, token)
				}
			}
			ver := VerifyByDifferentiation(tc.expr, got, "x")
			if ver == nil || !ver.Valid {
				t.Fatalf("verification failed for %q: result=%q details=%v", tc.expr, got, ver)
			}
		})
	}
}

func TestIntegrateExpr_FresnelPrimitiveExactCoreNoPanic(t *testing.T) {
	opts := DefaultIntegrateOptions()
	opts.AllowHeuristics = false
	opts.Verify = true

	for _, expr := range []string{"FresnelC(x)", "FresnelS(x)", "FresnelC(2*x+1)"} {
		t.Run(expr, func(t *testing.T) {
			outcome, err := IntegrateExpr(expr, "x", opts)
			if err != nil {
				t.Fatalf("IntegrateExpr(%q) returned error: %v", expr, err)
			}
			if outcome == nil {
				t.Fatalf("IntegrateExpr(%q) returned nil outcome", expr)
			}
			if outcome.Status != IntegrationStatusSuccess {
				t.Fatalf("IntegrateExpr(%q) status=%s formatted=%q", expr, outcome.Status, outcome.Formatted)
			}
			if outcome.Formatted == "" || containsExposedInternalVar(outcome.Formatted, "x") {
				t.Fatalf("IntegrateExpr(%q) left exposed internal variables: %q", expr, outcome.Formatted)
			}
		})
	}
}
