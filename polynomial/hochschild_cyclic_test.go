package polynomial

import (
	"strings"
	"testing"
)

func TestHochschildHomologyGroundField(t *testing.T) {
	got, err := HochschildHomologyString("[[[1]]]", 2)
	if err != nil {
		t.Fatalf("HochschildHomologyString returned error: %v", err)
	}
	for _, want := range []string{"associativity = verified", "b_squared = verified", "HH_0_dim = 1", "HH_1_dim = 0", "HH_2_dim = 0"} {
		if !strings.Contains(got, want) {
			t.Fatalf("ground-field Hochschild output %q missing %q", got, want)
		}
	}
}

func TestHochschildHomologyDualNumbersSmoke(t *testing.T) {
	// Basis 1,e with e^2=0. Output checks the boundary machinery and
	// associativity validation on a non-semisimple two-dimensional algebra.
	got, err := HochschildHomologyString("[[[1,0],[0,0]], [[0,1],[1,0]]]", 1)
	if err != nil {
		t.Fatalf("HochschildHomologyString dual numbers returned error: %v", err)
	}
	for _, want := range []string{"algebra_dimension = 2", "associativity = verified", "HH_0_dim = 2"} {
		if !strings.Contains(got, want) {
			t.Fatalf("dual-number Hochschild output %q missing %q", got, want)
		}
	}
}

func TestHochschildHomologyRejectsNonAssociativeConstants(t *testing.T) {
	if _, err := HochschildHomologyString("[[[0,0],[0,1]], [[0,1],[0,0]]]", 1); err == nil {
		t.Fatalf("accepted non-associative structure constants")
	}
}

func TestCyclicOperatorDataGroundField(t *testing.T) {
	got, err := CyclicOperatorDataString("[[[1]]]", "2")
	if err != nil {
		t.Fatalf("CyclicOperatorDataString returned error: %v", err)
	}
	for _, want := range []string{"degree = 2", "chain_dimension = 1", "t_power_identity = verified"} {
		if !strings.Contains(got, want) {
			t.Fatalf("cyclic-operator output %q missing %q", got, want)
		}
	}
}

func TestCyclicHomologyGroundFieldConnesBicomplex(t *testing.T) {
	got, err := CyclicHomologyString("[[[1]]]", 2)
	if err != nil {
		t.Fatalf("CyclicHomologyString returned error: %v", err)
	}
	for _, want := range []string{
		"unit = [1]",
		"Connes_B = constructed",
		"B_squared = verified",
		"bB_plus_Bb = verified",
		"total_d_squared = verified",
		"HC_0_dim = 1",
		"HC_1_dim = 0",
		"HC_2_dim = 1",
	} {
		if !strings.Contains(got, want) {
			t.Fatalf("cyclic-homology output %q missing %q", got, want)
		}
	}
}

func TestCyclicHomologyDualNumbersSmoke(t *testing.T) {
	got, err := CyclicHomologyString("[[[1,0],[0,0]], [[0,1],[1,0]]]", 1)
	if err != nil {
		t.Fatalf("CyclicHomologyString dual numbers returned error: %v", err)
	}
	for _, want := range []string{"algebra_dimension = 2", "unit = [1, 0]", "total_d_squared = verified", "HC_0_dim = 2"} {
		if !strings.Contains(got, want) {
			t.Fatalf("dual-number cyclic-homology output %q missing %q", got, want)
		}
	}
}
