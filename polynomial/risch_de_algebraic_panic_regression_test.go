package polynomial

import "testing"

func TestPolyOverFieldToSingleRF_NonConstantReturnsErrorNotPanic(t *testing.T) {
	defer func() {
		if r := recover(); r != nil {
			t.Fatalf("polyOverFieldToSingleRF panicked: %v", r)
		}
	}()

	p := NewPolyOverFieldMonomial("theta", rationalOne, 1)
	if _, err := polyOverFieldToSingleRF(p); err == nil {
		t.Fatalf("expected error for non-constant polynomial input")
	}
}

func TestExtractCoefficient_InvalidCoefficientReturnsErrorNotPanic(t *testing.T) {
	defer func() {
		if r := recover(); r != nil {
			t.Fatalf("extractCoefficient panicked: %v", r)
		}
	}()

	invalidCoeff := &RationalFunc{Num: NewPolyVar("x"), Den: nil}
	p := &PolyOverField{
		Var: "y",
		Head: &TermOverField{
			Coeff: invalidCoeff,
			Exp:   1,
		},
	}

	if _, err := extractCoefficient(p, "theta", 0); err == nil {
		t.Fatalf("expected conversion error for invalid coefficient denominator")
	}
}
