package polynomial

import (
	"strings"
	"testing"
)

func TestSymbolicMatrixBasicOperations(t *testing.T) {
	det, err := MatrixDetString("[[a,b],[c,d]]")
	if err != nil {
		t.Fatalf("MatrixDetString failed: %v", err)
	}
	for _, want := range []string{"a", "d", "b", "c"} {
		if !strings.Contains(det, want) {
			t.Fatalf("determinant %q missing %q", det, want)
		}
	}

	trace, err := MatrixTraceString("[[a,b],[c,d]]")
	if err != nil {
		t.Fatalf("MatrixTraceString failed: %v", err)
	}
	if trace != "a + d" && trace != "d + a" {
		t.Fatalf("trace = %q", trace)
	}

	transpose, err := MatrixTransposeString("[[1,2,3],[4,5,6]]")
	if err != nil {
		t.Fatalf("MatrixTransposeString failed: %v", err)
	}
	if transpose != "[[1, 4], [2, 5], [3, 6]]" {
		t.Fatalf("transpose = %q", transpose)
	}
}

func TestSymbolicMatrixInverseAndCharpoly(t *testing.T) {
	inv, err := MatrixInverseString("[[1,2],[3,4]]")
	if err != nil {
		t.Fatalf("MatrixInverseString failed: %v", err)
	}
	for _, want := range []string{"-2", "1", "3/2", "-1/2"} {
		if !strings.Contains(inv, want) {
			t.Fatalf("inverse %q missing %q", inv, want)
		}
	}

	charpoly, err := MatrixCharpolyString("[[1,2],[3,4]]")
	if err != nil {
		t.Fatalf("MatrixCharpolyString failed: %v", err)
	}
	for _, want := range []string{"lambda^2", "5*lambda", "lambda", "- 2"} {
		if !strings.Contains(charpoly, want) {
			t.Fatalf("charpoly %q missing %q", charpoly, want)
		}
	}

	diag, err := MatrixDiagonalizationString("[[1,2],[3,4]]")
	if err != nil {
		t.Fatalf("MatrixDiagonalizationString failed: %v", err)
	}
	if !strings.Contains(diag, "charpoly =") || !strings.Contains(diag, "unsupported") {
		t.Fatalf("unexpected diagonalization diagnostics: %q", diag)
	}
}

func TestSymbolicMatrixRowReductionSpaces(t *testing.T) {
	rref, err := MatrixRREFString("[[1,2,3],[2,4,6]]")
	if err != nil {
		t.Fatalf("MatrixRREFString failed: %v", err)
	}
	if rref != "[[1, 2, 3], [0, 0, 0]]" {
		t.Fatalf("rref = %q", rref)
	}

	rank, err := MatrixRankString("[[1,2,3],[2,4,6]]")
	if err != nil {
		t.Fatalf("MatrixRankString failed: %v", err)
	}
	if rank != "1" {
		t.Fatalf("rank = %q", rank)
	}

	nullspace, err := MatrixNullspaceString("[[1,2,3],[2,4,6]]")
	if err != nil {
		t.Fatalf("MatrixNullspaceString failed: %v", err)
	}
	for _, want := range []string{"[-2, 1, 0]", "[-3, 0, 1]"} {
		if !strings.Contains(nullspace, want) {
			t.Fatalf("nullspace %q missing %q", nullspace, want)
		}
	}

	rowspace, err := MatrixRowspaceString("[[1,2,3],[2,4,6]]")
	if err != nil {
		t.Fatalf("MatrixRowspaceString failed: %v", err)
	}
	if rowspace != "[[1, 2, 3]]" {
		t.Fatalf("rowspace = %q", rowspace)
	}

	colspace, err := MatrixColspaceString("[[1,2,3],[2,4,6]]")
	if err != nil {
		t.Fatalf("MatrixColspaceString failed: %v", err)
	}
	if colspace != "[[1, 2]]" {
		t.Fatalf("colspace = %q", colspace)
	}
}
