package polynomial

import (
	"strings"
	"testing"
)

func TestRiobooArctanGuard_X3OverX3Plus1_Verifies(t *testing.T) {
	expr := "x^3/(x^3+1)"
	got, err := IntegrateString(expr, "x")
	if err != nil {
		t.Fatalf("IntegrateString(%q) error: %v", expr, err)
	}
	if strings.Contains(got, "arctan(") {
		ver := VerifyByDifferentiation(expr, got, "x")
		if ver == nil {
			t.Fatalf("VerifyByDifferentiation returned nil for expr=%q result=%q", expr, got)
		}
		if !ver.Valid {
			t.Fatalf("verification failed for expr=%q result=%q: %s", expr, got, ver.Details)
		}
		return
	}
	if !strings.Contains(got, "Σ_{") {
		t.Fatalf("expected safe fallback to symbolic sum when arctan rewrite is not validated, got %q", got)
	}
}

func TestRiobooArctanGuard_ReciprocalShiftedQuadratic_Verifies(t *testing.T) {
	expr := "(1/(x+1))/(x^2+1)"
	got, err := IntegrateString(expr, "x")
	if err != nil {
		t.Fatalf("IntegrateString(%q) error: %v", expr, err)
	}
	if strings.Contains(got, "arctan(") {
		ver := VerifyByDifferentiation(expr, got, "x")
		if ver == nil {
			t.Fatalf("VerifyByDifferentiation returned nil for expr=%q result=%q", expr, got)
		}
		if !ver.Valid {
			t.Fatalf("verification failed for expr=%q result=%q: %s", expr, got, ver.Details)
		}
		return
	}
	if !strings.Contains(got, "Σ_{") {
		t.Fatalf("expected safe fallback to symbolic sum when arctan rewrite is not validated, got %q", got)
	}
}
