package polynomial

import (
	"strings"
	"testing"
)

func TestVerifyByDifferentiation_IncompleteBeta(t *testing.T) {
	res := VerifyByDifferentiation("x^(a-1)*(1-x)^(b-1)", "IncompleteBeta(a,b,x)", "x")
	if res == nil || !res.Valid {
		t.Fatalf("expected IncompleteBeta verification to pass, got: %+v", res)
	}
}

func TestSpecialFunctionsPhase12_IncompleteBetaFallback(t *testing.T) {
	expr := "x^(2/3)*(1-x)^(-3/5)"
	builder := NewFieldBuilder("x")
	result := &IntegrationResult{
		RationalPartNum: NewPolyOverFieldZero(),
		RationalPartDen: NewPolyOverFieldConst(rationalOne),
		IsElementary:    false,
	}
	res, ok := tryIncompleteBetaPhase12FallbackFromPowerObstruction(expr, "x", builder, result, "")
	if !ok {
		t.Fatalf("expected IncompleteBeta fallback for %q", expr)
	}
	if !strings.Contains(res, "IncompleteBeta(") {
		t.Fatalf("fallback(%q) = %q, want IncompleteBeta(...) in output", expr, res)
	}
	ver := VerifyByDifferentiation(expr, res, "x")
	if ver == nil || !ver.Valid {
		t.Fatalf("fallback result failed verification: %+v", ver)
	}
}
