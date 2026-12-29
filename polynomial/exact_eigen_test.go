package polynomial

import (
	"fmt"
	"testing"
)

// exTestEigen checks an eigen-decomposition against its definition at every test point: each
// basis vector v has A*v = eigenvalue*v, the vectors of one eigenvalue are independent, and
// all eigenvectors together are independent (so distinct eigenvalues were not confused).
func exTestEigen(t *testing.T, matrix string, got *ExactEigen) {
	t.Helper()
	for _, p := range exTestPoints {
		A := exTestInput(t, matrix, p)
		var all [][]complex128
		for _, s := range got.Spaces {
			lambda := exTestValue(t, s.Eigenvalue, p)
			B := exTestGrid(t, s.Basis, p)
			if len(B) == 0 || len(B) > s.Multiplicity || exTestRank(B) != len(B) {
				t.Errorf("%s: eigenvalue %s has multiplicity %d and basis %v", matrix, s.Eigenvalue, s.Multiplicity, s.Basis)
			}
			// The geometric multiplicity is the whole kernel of A - lambda*I, not a part of it.
			shifted := make([][]complex128, len(A))
			for i := range A {
				shifted[i] = append([]complex128(nil), A[i]...)
				shifted[i][i] -= lambda
			}
			if kernel := len(A) - exTestRank(shifted); kernel != len(B) {
				t.Errorf("%s: eigenvalue %s has a kernel of dimension %d at %v, basis %v", matrix, s.Eigenvalue, kernel, p, s.Basis)
			}
			for _, v := range B {
				for i, x := range exTestApply(A, v) {
					if !exTestClose(x, lambda*v[i]) {
						t.Errorf("%s: (A*v)[%d] = %v, want %v for eigenvalue %s, v = %v at %v", matrix, i, x, lambda*v[i], s.Eigenvalue, s.Basis, p)
					}
				}
			}
			all = append(all, B...)
		}
		if exTestRank(all) != len(all) {
			t.Errorf("%s: the eigenvectors are dependent at %v", matrix, p)
		}
	}
}

func TestExactEigenvectors(t *testing.T) {
	type space struct {
		value string
		mult  int
		basis string
	}
	for _, tc := range []struct {
		matrix     string
		spaces     []space // nil: checked by definition only
		count      int     // number of distinct eigenvalues
		conditions string
	}{
		{"[[-3,2],[2,-3]]", []space{{"-5", 1, "[[-1 1]]"}, {"-1", 1, "[[1 1]]"}}, 2, ""},
		// Defective: algebraic multiplicity 2, one eigenvector.
		{"[[1,1],[0,1]]", []space{{"1", 2, "[[1 0]]"}}, 1, ""},
		{"[[2,1,0],[0,2,1],[0,0,2]]", []space{{"2", 3, "[[1 0 0]]"}}, 1, ""},
		{"[[2,1,0],[0,2,0],[0,0,2]]", []space{{"2", 3, "[[1 0 0] [0 0 1]]"}}, 1, ""},
		// Repeated and not defective.
		{"[[2,0],[0,2]]", []space{{"2", 2, "[[1 0] [0 1]]"}}, 1, ""},
		{"[[1,-1,0],[0,5,2],[0,0,-1]]", []space{{"-1", 1, "[[-1/6 -1/3 1]]"}, {"1", 1, "[[1 0 0]]"}, {"5", 1, "[[-1/4 1 0]]"}}, 3, ""},
		// Complex eigenvalues, printed with sqrt(-1) as solve and eigenvalues print them.
		{"[[0,1],[-1,0]]", []space{{"-sqrt(-1)", 1, "[[sqrt(-1) 1]]"}, {"sqrt(-1)", 1, "[[-sqrt(-1) 1]]"}}, 2, ""},
		{"[[1,-2],[2,1]]", nil, 2, ""},
		// Irrational eigenvalues.
		{"[[1,2],[3,4]]", nil, 2, ""},
		{"[[1,1],[1,0]]", nil, 2, ""},
		{"[[2,0,0],[0,1,1],[0,1,0]]", nil, 3, ""},
		{"[[0,0],[0,0]]", []space{{"0", 2, "[[1 0] [0 1]]"}}, 1, ""},
		{"[[7]]", []space{{"7", 1, "[[1]]"}}, 1, ""},
		{"[[1/2,0],[1,1/3]]", nil, 2, ""},
		// Cubic with one real and two complex eigenvalues (Cardano).
		{"[[0,0,2],[1,0,0],[0,1,0]]", nil, 3, ""},
		// Symbols: the eigenvalues are distinct only under the conditions.
		{"[[a,1],[0,b]]", nil, 2, "a - b != 0"},
		{"[[a,b],[c,d]]", nil, 2, "a^2 - 2*a*d + 4*b*c + d^2 != 0; b != 0; c != 0"},
		{"[[a,0],[0,a]]", []space{{"a", 2, "[[1 0] [0 1]]"}}, 1, ""},
		// Triangular with symbols: the diagonal is divided out of the characteristic polynomial
		// exactly, before the factorizer sees it.
		{"[[a,1,2],[0,b,3],[0,0,c]]", nil, 3, "a - b != 0; a - c != 0; b - c != 0"},
		{"[[a,0,0],[1,a,0],[0,0,b]]", nil, 2, "a - b != 0"},
		{"[[2,0,0],[0,a,1],[0,1,a]]", nil, 3, "a - 1 != 0; a - 3 != 0"},
		{"[[a,1],[0,a]]", []space{{"a", 2, "[[1 0]]"}}, 1, ""},
	} {
		got, err := MatrixEigenvectorsExact(tc.matrix)
		if err != nil {
			t.Errorf("%s: %v", tc.matrix, err)
			continue
		}
		total := 0
		for _, s := range got.Spaces {
			total += s.Multiplicity
		}
		rows, _ := parseSymbolicMatrix(tc.matrix)
		if len(got.Spaces) != tc.count || total != len(rows) {
			t.Errorf("%s: %d eigenvalues with multiplicities summing to %d: %+v", tc.matrix, len(got.Spaces), total, got.Spaces)
		}
		exTestConditions(t, tc.matrix, got.Conditions, tc.conditions)
		for i, want := range tc.spaces {
			if i >= len(got.Spaces) {
				break
			}
			s := got.Spaces[i]
			if s.Eigenvalue != want.value || s.Multiplicity != want.mult || fmt.Sprint(s.Basis) != want.basis {
				t.Errorf("%s: eigenspace %d is %+v, want %+v", tc.matrix, i, s, want)
			}
		}
		exTestEigen(t, tc.matrix, got)
	}
}

func TestExactEigenvectorsDeclinedAndErrors(t *testing.T) {
	// The roots of x^5 - a*x - 1 have no fixed order: declined, with no partial list.
	got, err := MatrixEigenvectorsExact("[[0,0,0,0,1],[1,0,0,0,a],[0,1,0,0,0],[0,0,1,0,0],[0,0,0,1,0]]")
	exTestDeclined(t, "quintic companion with a symbol", err)
	if got != nil {
		t.Errorf("a declined decomposition returned %+v", got)
	}
	_, err = MatrixEigenvectorsExact("[[log(4)-2*log(2),1],[0,0]]")
	exTestDeclined(t, "a zero that is not found", err)
	_, err = MatrixEigenvectorsExact("[[1,2,3],[4,5,6]]")
	exTestInputError(t, "not square", err)
}
