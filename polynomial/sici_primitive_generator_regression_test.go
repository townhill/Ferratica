package polynomial

import (
	"strings"
	"testing"
)

func TestIntegrateString_SiCiPrimitiveGeneratorAffineArgument(t *testing.T) {
	testCases := []struct {
		name       string
		expr       string
		wantTokens []string
	}{
		{name: "SiBase", expr: "Si(x)", wantTokens: []string{"Si(x)", "cos(x)"}},
		{name: "SiShifted", expr: "Si(x+1)", wantTokens: []string{"Si(x+1)", "cos(x+1)"}},
		{name: "CiShifted", expr: "Ci(x+1)", wantTokens: []string{"Ci(x+1)", "sin(x+1)"}},
		{name: "SiScaledShifted", expr: "Si(2*x+1)", wantTokens: []string{"Si(2*x+1)", "cos(2*x+1)"}},
		{name: "CiScaledShifted", expr: "Ci(3*x-2)", wantTokens: []string{"Ci(3*x-2)", "sin(3*x-2)"}},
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

func TestIntegrateExpr_SiCiPrimitiveGeneratorExactCore(t *testing.T) {
	opts := DefaultIntegrateOptions()
	opts.AllowHeuristics = false
	opts.Verify = true

	for _, expr := range []string{"Si(x+1)", "Ci(x+1)", "Si(2*x+1)", "Ci(3*x-2)", "Si(x)", "Ci(x)", "Si(1-x)", "Ci(x/2+1)"} {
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
			if outcome.Formatted == "" || outcome.Formatted == "Non-elementary integral" {
				t.Fatalf("IntegrateExpr(%q) returned empty/non-elementary output: %q", expr, outcome.Formatted)
			}
			// containsExposedInternalVar looks for y/t names only, and VerifyByDifferentiation reads
			// the tower's own names back in (s2 = Si(x+1), u1 = tan((x+1)/2)), so the core's raw
			// "(x + 1)*s2 + 2/(u1^2 + 1)" passed both. Check the extension names, and verify the
			// printed string by complex AD, which knows no tower.
			if containsExposedInternalVar(outcome.Formatted, "x") || containsInternalServiceVar(outcome.Formatted, outcome.Extensions, "x") {
				t.Fatalf("IntegrateExpr(%q) left exposed internal variables: %q", expr, outcome.Formatted)
			}
			ver := VerifyByDifferentiation(expr, outcome.Formatted, "x")
			if ver == nil || !ver.Valid {
				t.Fatalf("verification failed for %q: result=%q details=%v", expr, outcome.Formatted, ver)
			}
			pts := []complex128{complex(0.7, 0.3), complex(1.9, -0.4), complex(-2.3, 0.6)}
			if v, err := verifyByComplexADAt(outcome.Formatted, expr, "x", nil, pts); err != nil || v.checked < 2 || v.worst > 1e-8 {
				t.Fatalf("complex AD rejects %q for %q: %+v, err %v", outcome.Formatted, expr, v, err)
			}
		})
	}
}
