package polynomial

import (
	"ferratica/parser"
	"strings"
	"testing"
)

func TestSpecialFunctionsPhase10_GammaIncFallbackVariants(t *testing.T) {
	testCases := []struct {
		name       string
		expr       string
		wantTokens []string
	}{
		{name: "GammaIncSymbolicOrder", expr: "exp(-x)*x^(a-1)", wantTokens: []string{"GammaInc("}},
		{name: "GammaIncSymbolicOrderScaled", expr: "3*exp(-x)*x^(a-1)", wantTokens: []string{"GammaInc("}},
		{name: "GammaIncRationalOrder", expr: "exp(-x)*x^(-2/3)", wantTokens: []string{"GammaInc("}},
		{name: "GammaIncRationalOrderScaled", expr: "2*exp(-x)*x^(-2/3)", wantTokens: []string{"GammaInc("}},
		{name: "GammaIncShiftedArg", expr: "exp(-(x+1))*(x+1)^(-2/3)", wantTokens: []string{"GammaInc("}},
		{name: "GammaIncZeroOrderNormalizedToEi", expr: "exp(-x)/x", wantTokens: []string{"Ei(", "GammaInc("}},
		// -1/2*GammaInc(3/4, x^2) has the derivative x*(x^2)^(-1/4)*exp(-x^2), which is sqrt(x)*exp(-x^2) for Re x > 0 only. The
		// refuter reads the incomplete gamma function of this spelling since Ferratica-2j83o, and the 1F1 answer is right
		// on the whole cut plane (TestIncompleteGammaOfAPowerKeepsItsBranch2j83o).
		{name: "GammaIncQuadraticArgHalfPower", expr: "exp(-x^2)*sqrt(x)", wantTokens: []string{"Hypergeometric1F1("}},
		{name: "GammaIncQuadraticArgReciprocalHalfPower", expr: "exp(-x^2)/sqrt(x)", wantTokens: []string{"Hypergeometric1F1("}},
	}

	for _, tc := range testCases {
		t.Run(tc.name, func(t *testing.T) {
			res, err := IntegrateString(tc.expr, "x")
			if err != nil {
				t.Fatalf("IntegrateString(%q) error: %v", tc.expr, err)
			}
			if IsNoElementaryAnswerOutput(res) {
				t.Fatalf("IntegrateString(%q) returned non-elementary, want %v output", tc.expr, tc.wantTokens)
			}
			found := false
			for _, tok := range tc.wantTokens {
				if strings.Contains(res, tok) {
					found = true
					break
				}
			}
			if !found {
				t.Fatalf("IntegrateString(%q) = %q, want one of tokens %v", tc.expr, res, tc.wantTokens)
			}

			ver := VerifyByDifferentiation(tc.expr, res, "x")
			if ver == nil || !ver.Valid {
				t.Fatalf("verification failed for %q with %q: %+v", tc.expr, res, ver)
			}
		})
	}
}

func TestSpecialFunctionsPhase10_GammaIncCandidateInference(t *testing.T) {
	testCases := []struct {
		expr     string
		wantCore string
	}{
		{expr: "exp(-x)*x^(a-1)", wantCore: "GammaInc(a, x)"},
		{expr: "exp(-x^2)*sqrt(x)", wantCore: "GammaInc((3/2)/2, x^2)"},
		{expr: "exp(-x^2)/sqrt(x)", wantCore: "GammaInc((1/2)/2, x^2)"},
	}

	for _, tc := range testCases {
		t.Run(tc.expr, func(t *testing.T) {
			parsed, errs := parser.Parse(tc.expr)
			if len(errs) > 0 || parsed == nil {
				t.Fatalf("parse(%q) failed: %v", tc.expr, errs)
			}
			candidates := collectGammaIncPhase10Candidates(normalizeForVerification(parsed, "x"), "x")
			found := false
			for _, candidate := range candidates {
				core := "GammaInc(" + candidate.aExpr + ", " + candidate.uExpr + ")"
				if core == tc.wantCore {
					found = true
					scale, _, ok := inferSiCiPhase5ConstantScale(tc.expr, "x", core)
					if !ok || scale == nil {
						t.Fatalf("scale inference failed for %q using %q", tc.expr, core)
					}
					break
				}
			}
			if !found {
				t.Fatalf("collectGammaIncPhase10Candidates(%q) missing %q; got %+v", tc.expr, tc.wantCore, candidates)
			}
		})
	}
}
