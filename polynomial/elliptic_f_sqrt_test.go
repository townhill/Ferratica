package polynomial

import (
	"strings"
	"testing"
)

func TestEllipticESqrtIsol(t *testing.T) {
	expr := "sqrt(1 - 1/2 * sin(x)^2)"
	got, err := IntegrateString(expr, "x")
	if err != nil {
		t.Fatalf("IntegrateString(%q) error: %v", expr, err)
	}
	if !strings.Contains(got, "EllipticE(") {
		t.Fatalf("IntegrateString(%q) = %q, want EllipticE(...) in output", expr, got)
	}
	ver := VerifyByDifferentiation(expr, got, "x")
	if ver == nil || !ver.Valid {
		t.Fatalf("result did not verify by differentiation: expr=%q result=%q details=%v err=%v", expr, got, ver.Details, ver.Error)
	}
}

func TestEllipticESqrtIsolScaled(t *testing.T) {
	expr := "3*sqrt(1 - 1/2 * sin(x)^2)"
	got, err := IntegrateString(expr, "x")
	if err != nil {
		t.Fatalf("IntegrateString(%q) error: %v", expr, err)
	}
	if !strings.Contains(got, "EllipticE(") {
		t.Fatalf("IntegrateString(%q) = %q, want EllipticE(...) in output", expr, got)
	}
	ver := VerifyByDifferentiation(expr, got, "x")
	if ver == nil || !ver.Valid {
		t.Fatalf("result did not verify by differentiation: expr=%q result=%q details=%v err=%v", expr, got, ver.Details, ver.Error)
	}
}
