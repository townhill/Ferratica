package polynomial

import (
	"strings"
	"testing"
)

func TestLieAlgebraCohomologyAbelianTwoDimensional(t *testing.T) {
	got, err := LieAlgebraCohomologyString("[[[0,0],[0,0]], [[0,0],[0,0]]]", 2)
	if err != nil {
		t.Fatalf("LieAlgebraCohomologyString returned error: %v", err)
	}
	for _, want := range []string{"jacobi = verified", "H^0_dim = 1", "H^1_dim = 2", "H^2_dim = 1"} {
		if !strings.Contains(got, want) {
			t.Fatalf("abelian Lie cohomology output %q missing %q", got, want)
		}
	}
}

func TestLieAlgebraCohomologyAffineLine(t *testing.T) {
	got, err := LieAlgebraCohomologyString("[[[0,0],[0,0]], [[0,1],[-1,0]]]", 2)
	if err != nil {
		t.Fatalf("LieAlgebraCohomologyString returned error: %v", err)
	}
	for _, want := range []string{"basis_dimension = 2", "rank_d1 = 1", "H^1_dim = 1", "H^2_dim = 0"} {
		if !strings.Contains(got, want) {
			t.Fatalf("affine Lie cohomology output %q missing %q", got, want)
		}
	}
}

func TestLieAlgebraCohomologyRejectsNonSkewConstants(t *testing.T) {
	if _, err := LieAlgebraCohomologyString("[[[1]]]", 2); err == nil {
		t.Fatalf("accepted non-skew one-dimensional structure constants")
	}
}

func TestGroupCohomologyCyclicOrderTwo(t *testing.T) {
	got, err := GroupCohomologyString("[[0,1],[1,0]]", 2)
	if err != nil {
		t.Fatalf("GroupCohomologyString returned error: %v", err)
	}
	for _, want := range []string{"group_order = 2", "identity = 0", "associativity = verified", "H^0_dim = 1", "H^1_dim = 0", "H^2_dim = 0"} {
		if !strings.Contains(got, want) {
			t.Fatalf("C2 group cohomology output %q missing %q", got, want)
		}
	}
}

func TestGroupCohomologyRejectsNonAssociativeTable(t *testing.T) {
	if _, err := GroupCohomologyString("[[0,1,2],[1,2,0],[2,0,1]]", 2); err != nil {
		t.Fatalf("cyclic order-three table should be valid: %v", err)
	}
	if _, err := GroupCohomologyString("[[0,1,2],[1,0,2],[2,1,0]]", 2); err == nil {
		t.Fatalf("accepted invalid finite-group table")
	}
}
