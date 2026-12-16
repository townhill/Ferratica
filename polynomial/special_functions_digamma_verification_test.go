package polynomial

import "testing"

func TestVerifyByDifferentiation_Digamma(t *testing.T) {
	res := VerifyByDifferentiation("PolyGamma(1,x)", "Digamma(x)", "x")
	if res == nil || !res.Valid {
		t.Fatalf("expected Digamma verification to pass, got: %+v", res)
	}
}

func TestVerifyByDifferentiation_PolyGamma(t *testing.T) {
	res := VerifyByDifferentiation("PolyGamma(4,x)", "PolyGamma(3,x)", "x")
	if res == nil || !res.Valid {
		t.Fatalf("expected PolyGamma verification to pass, got: %+v", res)
	}
}

func TestFieldBuilder_DigammaPolyGammaAliases(t *testing.T) {
	builder := NewFieldBuilder("x")
	rf := buildSpecialExpr(t, builder, "digamma(x)-psi(x)+trigamma(x)-polygamma(1,x)")
	if !IsZeroInField(rf, builder.Field) {
		t.Fatalf("expected aliases to cancel, got %v", rf)
	}
}
