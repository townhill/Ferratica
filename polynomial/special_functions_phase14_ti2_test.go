package polynomial

import (
	"strings"
	"testing"
)

func containsAnyToken(s string, tokens []string) bool {
	for _, tok := range tokens {
		if strings.Contains(s, tok) {
			return true
		}
	}
	return false
}

func TestSpecialFunctionsPhase14_Ti2Fallback(t *testing.T) {
	testCases := []struct {
		name               string
		expr               string
		wantTokens         []string
		allowNonElementary bool
	}{
		{name: "Ti2Basic", expr: "log(x)/(1+x^2)", wantTokens: []string{"Ti_2("}},
		{name: "Ti2NegativeArg", expr: "log(-x)/(1+x^2)", wantTokens: []string{"Ti_2("}},
		{name: "Ti2ScaledDenom", expr: "log(x)/(4+x^2)", wantTokens: []string{"Ti_2("}},
		{name: "Ti2AffineArg", expr: "log(2*x)/(1+(2*x)^2)", wantTokens: []string{"Ti_2("}},
		{name: "ArcTanOverX", expr: "arctan(x)/x", wantTokens: []string{"Ti_2("}},
		// Related families from tables may require additional identities beyond the
		// core phase-14 recognizer. Keep them as non-regression probes.
		{name: "Ti2LogShiftedNum", expr: "log(x+1)/(1+x^2)", wantTokens: []string{"Ti_2(", "Li_2(", "Cl_2(", "polylog("}, allowNonElementary: true},
		{name: "Ti2LogPlusX", expr: "log(1+x^2)/(1+x^2)", wantTokens: []string{"Ti_2(", "Cl_2(", "polylog("}, allowNonElementary: true},
	}

	for _, tc := range testCases {
		t.Run(tc.name, func(t *testing.T) {
			res, err := IntegrateString(tc.expr, "x")
			if err != nil {
				t.Fatalf("IntegrateString(%q) error: %v", tc.expr, err)
			}
			if tc.allowNonElementary && IsNoElementaryAnswerOutput(res) {
				return
			}
			if !containsAnyToken(res, tc.wantTokens) {
				t.Fatalf("IntegrateString(%q) = %q, want one of %v", tc.expr, res, tc.wantTokens)
			}
			if rubiPolylogEllipticCall.MatchString(res) {
				// polylog answers (batch 22): the symbolic verifier has no extension for them.
				if !specialAnswerCertifies(tc.expr, res) {
					t.Fatalf("polylog answer is not certified: expr=%q result=%q", tc.expr, res)
				}
				return
			}
			ver := VerifyByDifferentiation(tc.expr, res, "x")
			if ver == nil || !ver.Valid {
				t.Fatalf("result did not verify by differentiation: expr=%q result=%q details=%v err=%v", tc.expr, res, ver.Details, ver.Error)
			}
		})
	}
}
