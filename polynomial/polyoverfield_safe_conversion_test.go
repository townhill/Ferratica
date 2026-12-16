package polynomial

import (
	"strings"
	"testing"
)

func malformedPolyMVWithMainVarInCoeff() *PolyMV {
	// Intentionally non-canonical shape: coefficient of x^1 depends on x.
	return &PolyMV{
		Var: "x",
		Head: &TermMV{
			Coeff: NewPolyVar("x"),
			Exp:   1,
		},
	}
}

func malformedPolyMVWithNilCoeff() *PolyMV {
	// Intentionally invalid shape: nil coefficient pointer on a non-zero term.
	return &PolyMV{
		Var: "x",
		Head: &TermMV{
			Coeff: nil,
			Exp:   2,
		},
	}
}

func TestPolyMVToPolyOverFieldSafe_MalformedCoefficientReturnsError(t *testing.T) {
	bad := malformedPolyMVWithMainVarInCoeff()

	_, err := PolyMVToPolyOverFieldSafe(bad, "x")
	if err == nil {
		t.Fatalf("expected conversion error for malformed poly, got nil")
	}
	if !strings.Contains(err.Error(), "depends on main variable") {
		t.Fatalf("expected structural dependency error, got: %v", err)
	}
}

func TestConvertPolyMVToPolyOverField_MalformedCoefficientDoesNotPanic(t *testing.T) {
	bad := malformedPolyMVWithMainVarInCoeff()

	defer func() {
		if r := recover(); r != nil {
			t.Fatalf("convertPolyMVToPolyOverField panicked on malformed input: %v", r)
		}
	}()

	got := convertPolyMVToPolyOverField(bad, "x")
	if got == nil {
		t.Fatalf("expected fallback polynomial, got nil")
	}
	if got.Var != "" || got.Const == nil {
		t.Fatalf("expected constant fallback representation, got var=%q constNil=%v", got.Var, got.Const == nil)
	}
}

func TestPolyMVToPolyOverFieldSafe_NilCoeffReturnsError(t *testing.T) {
	bad := malformedPolyMVWithNilCoeff()

	_, err := PolyMVToPolyOverFieldSafe(bad, "x")
	if err == nil {
		t.Fatalf("expected conversion error for nil coefficient term, got nil")
	}
	if !strings.Contains(err.Error(), "nil coefficient") {
		t.Fatalf("expected nil coefficient error, got: %v", err)
	}
}

func TestConvertPolyMVToPolyOverField_NilCoeffDoesNotPanicAndPreservesFallbackRF(t *testing.T) {
	bad := malformedPolyMVWithNilCoeff()

	defer func() {
		if r := recover(); r != nil {
			t.Fatalf("convertPolyMVToPolyOverField panicked on nil-coeff input: %v", r)
		}
	}()

	got := convertPolyMVToPolyOverField(bad, "x")
	if got == nil {
		t.Fatalf("expected non-nil fallback polynomial")
	}
	if got.Var != "" {
		t.Fatalf("expected fallback as constant polynomial, got var=%q", got.Var)
	}

	// Invalid malformed terms may normalize to zero; the key regression is
	// that conversion is panic-free and returns a representable constant value.
	if got.Const == nil && !got.IsZero() {
		t.Fatalf("expected zero-or-constant fallback, got %#v", got)
	}
}
