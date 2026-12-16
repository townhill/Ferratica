package polynomial

import (
	"strings"
	"testing"
)

func TestM373LinearNormAndIterationMatrixData(t *testing.T) {
	vec, err := VectorNormDataString("[1,-2,3]", 6, "inf")
	if err != nil {
		t.Fatalf("VectorNormDataString returned error: %v", err)
	}
	if !strings.Contains(vec, "value = 3") {
		t.Fatalf("unexpected vector norm output: %s", vec)
	}

	mat, err := MatrixNormDataString("[[1,-2],[3,4]]", 6, "inf")
	if err != nil {
		t.Fatalf("MatrixNormDataString returned error: %v", err)
	}
	if !strings.Contains(mat, "value = 7") {
		t.Fatalf("unexpected matrix norm output: %s", mat)
	}

	iter, err := LinearIterationMatrixDataString("[[4,1],[2,3]]", "jacobi", 6)
	if err != nil {
		t.Fatalf("LinearIterationMatrixDataString returned error: %v", err)
	}
	for _, want := range []string{"iteration_matrix = [[0, -0.25], [-0.666667, 0]]", "sufficient_convergence = true"} {
		if !strings.Contains(iter, want) {
			t.Fatalf("iteration matrix output missing %q: %s", want, iter)
		}
	}
}

func TestM373LinearDominanceConvergenceAndStoppingData(t *testing.T) {
	dom, err := DiagonalDominanceDataString("[[4,1],[2,3]]", 6)
	if err != nil {
		t.Fatalf("DiagonalDominanceDataString returned error: %v", err)
	}
	if !strings.Contains(dom, "strictly_row_diagonally_dominant = true") {
		t.Fatalf("unexpected dominance output: %s", dom)
	}

	conv, err := LinearIterationConvergenceDataString("[[0,0.25],[0.666667,0]]", 6, "inf")
	if err != nil {
		t.Fatalf("LinearIterationConvergenceDataString returned error: %v", err)
	}
	if !strings.Contains(conv, "convergence_guaranteed = true") {
		t.Fatalf("unexpected convergence output: %s", conv)
	}

	stop, err := LinearIterationStoppingDataString("[0,0]", "[0.1,0.05]", "0.5", 6)
	if err != nil {
		t.Fatalf("LinearIterationStoppingDataString returned error: %v", err)
	}
	if !strings.Contains(stop, "error_bound = 0.1") {
		t.Fatalf("unexpected stopping output: %s", stop)
	}
}
