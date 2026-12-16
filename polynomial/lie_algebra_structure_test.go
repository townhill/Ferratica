package polynomial

import (
	"strings"
	"testing"
)

const lieAffine2Constants = "[[[0,0],[0,0]], [[0,1],[-1,0]]]"
const lieHeisenberg3Constants = "[[[0,0,0],[0,0,0],[0,0,0]], [[0,0,0],[0,0,0],[0,0,0]], [[0,1,0],[-1,0,0],[0,0,0]]]"
const lieSL2Constants = "[[[0,-2,0],[2,0,0],[0,0,0]], [[0,0,1],[0,0,0],[-1,0,0]], [[0,0,0],[0,0,-2],[0,2,0]]]"

func TestLieAlgebraStructureAffineLine(t *testing.T) {
	got, err := LieAlgebraStructureString(lieAffine2Constants)
	if err != nil {
		t.Fatalf("LieAlgebraStructureString returned error: %v", err)
	}
	for _, want := range []string{
		"basis_dimension = 2",
		"jacobi = verified",
		"center_dim = 0",
		"commutator_ideal_dim = 1",
		"derived_dimensions = [2, 1, 0]",
		"lower_central_dimensions = [2, 1, 1]",
		"solvable = true",
		"nilpotent = false",
		"low_dimensional_classification = two-dimensional_nonabelian_affine_line",
	} {
		if !strings.Contains(got, want) {
			t.Fatalf("affine Lie structure output %q missing %q", got, want)
		}
	}
}

func TestLieAlgebraBracketByConstants(t *testing.T) {
	got, err := LieBracketByConstantsString(lieAffine2Constants, "[1,0]", "[0,1]")
	if err != nil {
		t.Fatalf("LieBracketByConstantsString returned error: %v", err)
	}
	if got != "[0, 1]" {
		t.Fatalf("bracket = %q, want [0, 1]", got)
	}
}

func TestLieCommutatorIdealString(t *testing.T) {
	got, err := LieCommutatorIdealString(lieAffine2Constants)
	if err != nil {
		t.Fatalf("LieCommutatorIdealString returned error: %v", err)
	}
	for _, want := range []string{
		"commutator_ideal_dim = 1",
		"commutator_ideal_basis = [[0, 1]]",
	} {
		if !strings.Contains(got, want) {
			t.Fatalf("commutator ideal output %q missing %q", got, want)
		}
	}
}

func TestLieAlgebraStructureHeisenberg(t *testing.T) {
	got, err := LieAlgebraStructureString(lieHeisenberg3Constants)
	if err != nil {
		t.Fatalf("LieAlgebraStructureString returned error: %v", err)
	}
	for _, want := range []string{
		"center_dim = 1",
		"derived_dimensions = [3, 1, 0]",
		"lower_central_dimensions = [3, 1, 0]",
		"solvable = true",
		"nilpotent = true",
		"low_dimensional_classification = three-dimensional_heisenberg",
	} {
		if !strings.Contains(got, want) {
			t.Fatalf("Heisenberg Lie structure output %q missing %q", got, want)
		}
	}
}

func TestLieAlgebraKillingFormSL2(t *testing.T) {
	got, err := LieKillingFormString(lieSL2Constants)
	if err != nil {
		t.Fatalf("LieKillingFormString returned error: %v", err)
	}
	for _, want := range []string{
		"killing_rank = 3",
		"killing_non_degenerate = true",
		"semisimple_by_cartan_criterion = true",
	} {
		if !strings.Contains(got, want) {
			t.Fatalf("sl2 Killing output %q missing %q", got, want)
		}
	}
	classification, err := LieLowDimensionalClassificationString(lieSL2Constants)
	if err != nil {
		t.Fatalf("LieLowDimensionalClassificationString returned error: %v", err)
	}
	if !strings.Contains(classification, "three-dimensional_semisimple_form") {
		t.Fatalf("sl2 classification = %q", classification)
	}
}

func TestLieAlgebraStructureRejectsJacobiFailure(t *testing.T) {
	bad := "[[[0,0,0],[0,0,0],[0,0,0]], [[0,1,0],[-1,0,0],[0,0,0]], [[0,0,0],[0,0,1],[0,-1,0]]]"
	if _, err := LieAlgebraValidateString(bad); err == nil || !strings.Contains(err.Error(), "Jacobi") {
		t.Fatalf("expected Jacobi failure, got %v", err)
	}
}

func TestLieAlgebraStructureRejectsSkewFailure(t *testing.T) {
	bad := "[[[0,0],[0,0]], [[0,1],[0,0]]]"
	if _, err := LieAlgebraValidateString(bad); err == nil || !strings.Contains(err.Error(), "skew-symmetric") {
		t.Fatalf("expected skew-symmetry failure, got %v", err)
	}
}
