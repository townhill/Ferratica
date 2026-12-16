package polynomial

import "testing"

func TestCreateMinimalField_ChoosesDeterministicBaseVar(t *testing.T) {
	D := &DiffOperator{
		VarDeriv: map[string]*RationalFunc{
			"z": rationalOne,
			"a": rationalOne,
			"t": rationalOne,
		},
	}

	field := createMinimalField(D, "t")
	if field.BaseVar != "a" {
		t.Fatalf("expected deterministic base var 'a', got %q", field.BaseVar)
	}
}

func TestSortedDerivationVars_DeterministicOrder(t *testing.T) {
	D := &DiffOperator{
		VarDeriv: map[string]*RationalFunc{
			"z": rationalOne,
			"a": rationalOne,
			"m": rationalOne,
		},
	}

	got := sortedDerivationVars(D)
	want := []string{"a", "m", "z"}
	if len(got) != len(want) {
		t.Fatalf("expected %d vars, got %d: %v", len(want), len(got), got)
	}
	for i := range want {
		if got[i] != want[i] {
			t.Fatalf("expected vars %v, got %v", want, got)
		}
	}
}
