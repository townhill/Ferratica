package polynomial

import (
	"strings"
	"testing"
)

func TestHighestWeightDataA2Adjoint(t *testing.T) {
	got, err := HighestWeightDataString("A2", "", "[1,1]")
	if err != nil {
		t.Fatalf("HighestWeightDataString returned error: %v", err)
	}
	for _, want := range []string{
		"family = A2",
		"dominant_integral = true",
		"dimension = 8",
		"weyl_orbit_size = 6",
		"verma_character = e^lambda / product_{alpha>0}(1-e^(-alpha))",
	} {
		if !strings.Contains(got, want) {
			t.Fatalf("expected %q in output:\n%s", want, got)
		}
	}
}

func TestWeightLatticeDataA2Fundamental(t *testing.T) {
	got, err := WeightLatticeDataString("A", "2", "[1,0]")
	if err != nil {
		t.Fatalf("WeightLatticeDataString returned error: %v", err)
	}
	for _, want := range []string{
		"fundamental_coordinates = [1, 0]",
		"ambient_coordinates = [2/3, -1/3, -1/3]",
		"positive_root_coroot_pairings = [e1-e2:1, e1-e3:1, e2-e3:0]",
	} {
		if !strings.Contains(got, want) {
			t.Fatalf("expected %q in output:\n%s", want, got)
		}
	}
}

func TestVermaModuleDataNonIntegralDominant(t *testing.T) {
	got, err := VermaModuleDataString("A2", "", "[1/2,0]")
	if err != nil {
		t.Fatalf("VermaModuleDataString returned error: %v", err)
	}
	for _, want := range []string{
		"highest_weight = [1/2, 0]",
		"finite_dimensional_quotient = not certified",
		"character = e^lambda / product_{alpha>0}(1-e^(-alpha))",
	} {
		if !strings.Contains(got, want) {
			t.Fatalf("expected %q in output:\n%s", want, got)
		}
	}
}

func TestWeylOrbitAndRootStrings(t *testing.T) {
	orbit, err := WeylOrbitString("sl3", "", "[1,0]")
	if err != nil {
		t.Fatalf("WeylOrbitString returned error: %v", err)
	}
	if !strings.Contains(orbit, "orbit_size = 3") {
		t.Fatalf("expected A2 fundamental orbit size 3, got:\n%s", orbit)
	}

	rootStrings, err := RootStringDataString("A2", "", "[1,1]")
	if err != nil {
		t.Fatalf("RootStringDataString returned error: %v", err)
	}
	for _, want := range []string{
		"e1-e2: pairing=1",
		"e1-e3: pairing=2",
		"finite_highest_string_length=3",
		"Verma_singular_weight=",
	} {
		if !strings.Contains(rootStrings, want) {
			t.Fatalf("expected %q in output:\n%s", want, rootStrings)
		}
	}
}
