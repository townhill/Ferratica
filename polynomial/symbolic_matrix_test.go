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

// The variable of the characteristic polynomial is a symbol the command adds. For a matrix with
// an entry lambda the default lambda gave det(lambda*I - A) with the entry cancelled against it:
// -6 for [[lambda,2],[3,4]], a constant, where the polynomial has degree 2.
func TestMatrixCharpolyString_VariableIsNotASymbolOfTheMatrix(t *testing.T) {
	for _, tc := range []struct {
		matrix   string
		variable string // the name the answer must use
		shifted  string // z*I - A written out, with the same variable
	}{
		{"[[lambda,2],[3,4]]", "lambda1", "[[lambda1-lambda,-2],[-3,lambda1-4]]"},
		{"[[lambda,lambda1],[3,4]]", "lambda2", "[[lambda2-lambda,-lambda1],[-3,lambda2-4]]"},
		{"[[lambda,1,0],[0,2,1],[1,0,3]]", "lambda1", "[[lambda1-lambda,-1,0],[0,lambda1-2,-1],[-1,0,lambda1-3]]"},
		{"[[a,lambda],[lambda1,b]]", "lambda2", "[[lambda2-a,-lambda],[-lambda1,lambda2-b]]"},
	} {
		got, err := MatrixCharpolyString(tc.matrix)
		if err != nil {
			t.Errorf("MatrixCharpolyString(%s): %v", tc.matrix, err)
			continue
		}
		if !identifiersIn(got)[tc.variable] {
			t.Errorf("MatrixCharpolyString(%s) = %q, want a polynomial in %s", tc.matrix, got, tc.variable)
			continue
		}
		want, err := MatrixDetString(tc.shifted)
		if err != nil {
			t.Fatalf("MatrixDetString(%s): %v", tc.shifted, err)
		}
		point := map[string]complex128{"lambda": complex(0.7, 0.3), "lambda1": complex(-1.3, 0.2), "lambda2": complex(2.1, -0.4), "a": 1.9, "b": -0.6}
		if g, w := exTestValue(t, got, point), exTestValue(t, want, point); !exTestClose(g, w) {
			t.Errorf("MatrixCharpolyString(%s) = %q is %v at %v, but det(%s*I - A) is %v", tc.matrix, got, g, point, tc.variable, w)
		}
	}
}

func TestMatrixCharpolyString_NamedVariable(t *testing.T) {
	// A variable that is named stays as named.
	got, err := MatrixCharpolyString("[[lambda,2],[3,4]]", "x")
	if err != nil {
		t.Fatalf("MatrixCharpolyString with x: %v", err)
	}
	want, err := MatrixDetString("[[x-lambda,-2],[-3,x-4]]")
	if err != nil {
		t.Fatalf("MatrixDetString: %v", err)
	}
	point := map[string]complex128{"lambda": complex(0.7, 0.3), "x": complex(-1.3, 0.2)}
	if g, w := exTestValue(t, got, point), exTestValue(t, want, point); !exTestClose(g, w) {
		t.Errorf("charpoly in x = %q is %v, want %v", got, g, w)
	}

	// One that the matrix contains is an error, also when it is the default name.
	for _, tc := range [][2]string{{"[[x,2],[3,4]]", "x"}, {"[[lambda,2],[3,4]]", "lambda"}, {"[[1,2],[3,a*b]]", "b"}} {
		got, err := MatrixCharpolyString(tc[0], tc[1])
		if err == nil || !strings.Contains(err.Error(), "already contains the symbol "+tc[1]) {
			t.Errorf("MatrixCharpolyString(%s, %s) = %q, %v, want an error that names %s", tc[0], tc[1], got, err, tc[1])
		}
	}

	// Without a clash the answer is as before.
	got, err = MatrixCharpolyString("[[1,2],[3,4]]")
	if err != nil || got != "lambda^2 - 5*lambda - 2" {
		t.Errorf("MatrixCharpolyString([[1,2],[3,4]]) = %q, %v, want lambda^2 - 5*lambda - 2", got, err)
	}
}
