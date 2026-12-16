package polynomial

import "testing"

func TestCanUseSimpleRadicalFastPathRequiresUnitBaseDerivation(t *testing.T) {
	field := &DifferentialField{
		DerivOp: &DiffOperator{
			VarDeriv: map[string]*RationalFunc{
				"x": rationalOne,
			},
		},
	}
	if !canUseSimpleRadicalFastPath(field, "x") {
		t.Fatalf("expected fast path enabled when D(x)=1")
	}
}

func TestCanUseSimpleRadicalFastPathRejectsNonUnitBaseDerivation(t *testing.T) {
	tVar := NewPolyVar("t")
	field := &DifferentialField{
		DerivOp: &DiffOperator{
			VarDeriv: map[string]*RationalFunc{
				"t": NewRationalFunc(tVar.Mul(tVar).Add(polyOne), polyOne),
			},
		},
	}
	if canUseSimpleRadicalFastPath(field, "t") {
		t.Fatalf("expected fast path disabled when D(t)!=1")
	}
}
