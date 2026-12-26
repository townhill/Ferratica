package polynomial

import (
	"errors"
	"fmt"
	"math/cmplx"
	"reflect"
	"strings"
	"testing"
)

// The tests of exact_linalg.go, exact_eigen.go and solve_system.go check every result against
// its definition (A*inverse = I, A*v = 0, A*v = lambda*v, the equations themselves) by
// evaluating the printed text at several values of the parameters, and compare the purely
// rational results with their exact text as well.

// exTestPoints give values to the parameters. They avoid every condition the tests meet.
var exTestPoints = []map[string]complex128{
	{"a": 0.61, "b": -0.47, "c": 1.3, "d": 2.9, "k": 0.7, "m": -1.9},
	{"a": 1.9, "b": 0.33, "c": -0.8, "d": 0.45, "k": -2.3, "m": 0.6},
	{"a": complex(0.4, 0.7), "b": 1.5, "c": complex(-1.1, 0.2), "d": 2.2, "k": complex(0.3, -1.2), "m": 1.1},
}

func exTestValue(t *testing.T, text string, point map[string]complex128) complex128 {
	t.Helper()
	ev, err := NewAnswerEvaluator(text, "")
	if err != nil {
		t.Fatalf("cannot read %q: %v", text, err)
	}
	v := ev.Eval(point)
	if v.Err != "" {
		t.Fatalf("%q has no value at %v: %s", text, point, v.Err)
	}
	re, _ := v.Re.Float64()
	im, _ := v.Im.Float64()
	return complex(re, im)
}

func exTestGrid(t *testing.T, m [][]string, point map[string]complex128) [][]complex128 {
	t.Helper()
	out := make([][]complex128, len(m))
	for i, row := range m {
		out[i] = make([]complex128, len(row))
		for j, cell := range row {
			out[i][j] = exTestValue(t, cell, point)
		}
	}
	return out
}

func exTestInput(t *testing.T, raw string, point map[string]complex128) [][]complex128 {
	t.Helper()
	m, err := parseSymbolicMatrix(raw)
	if err != nil {
		t.Fatalf("%s: %v", raw, err)
	}
	return exTestGrid(t, m, point)
}

func exTestApply(A [][]complex128, v []complex128) []complex128 {
	out := make([]complex128, len(A))
	for i := range A {
		for j := range v {
			out[i] += A[i][j] * v[j]
		}
	}
	return out
}

func exTestClose(a, b complex128) bool { return cmplx.Abs(a-b) <= 1e-9*(1+cmplx.Abs(a)+cmplx.Abs(b)) }

func exTestRank(m [][]complex128) int {
	a := make([][]complex128, len(m))
	for i := range m {
		a[i] = append([]complex128(nil), m[i]...)
	}
	rank := 0
	for col := 0; len(a) > 0 && col < len(a[0]) && rank < len(a); col++ {
		best := rank
		for i := rank; i < len(a); i++ {
			if cmplx.Abs(a[i][col]) > cmplx.Abs(a[best][col]) {
				best = i
			}
		}
		if cmplx.Abs(a[best][col]) < 1e-9 {
			continue
		}
		a[rank], a[best] = a[best], a[rank]
		for i := rank + 1; i < len(a); i++ {
			f := a[i][col] / a[rank][col]
			for j := col; j < len(a[0]); j++ {
				a[i][j] -= f * a[rank][j]
			}
		}
		rank++
	}
	return rank
}

func exTestConditions(t *testing.T, name string, got []string, want string) {
	t.Helper()
	if strings.Join(got, "; ") != want {
		t.Errorf("%s: conditions %q, want %q", name, strings.Join(got, "; "), want)
	}
}

// exTestDeclined requires an error that is neither a mistake in the input nor a singular matrix.
func exTestDeclined(t *testing.T, name string, err error) {
	t.Helper()
	var input *ExactInputError
	if err == nil || errors.As(err, &input) || errors.Is(err, ErrExactSingular) {
		t.Errorf("%s: want declined, got %v", name, err)
	}
}

func exTestInputError(t *testing.T, name string, err error) {
	t.Helper()
	var input *ExactInputError
	if !errors.As(err, &input) {
		t.Errorf("%s: want an input error, got %v", name, err)
	}
}

func TestExactInverse(t *testing.T) {
	for _, tc := range []struct {
		matrix, want, det, conditions string
	}{
		{"[[1,2],[3,4]]", "[[-2 1] [3/2 -1/2]]", "-2", ""},
		{"[[2]]", "[[1/2]]", "2", ""},
		{"[[1/2,1/3],[1/4,1/5]]", "[[12 -20] [-15 30]]", "1/60", ""},
		{"[[2,0,0],[0,3,0],[0,0,5]]", "[[1/2 0 0] [0 1/3 0] [0 0 1/5]]", "30", ""},
		{"[[0,1],[1,0]]", "[[0 1] [1 0]]", "-1", ""},
		{"[[1,2,3],[0,1,4],[5,6,0]]", "[[-24 18 5] [20 -15 -4] [-5 4 1]]", "1", ""},
		{"[[a,b],[c,d]]", "", "a*d - b*c", "a*d - b*c != 0"},
		{"[[a,1],[1,a]]", "", "a^2 - 1", "a + 1 != 0; a - 1 != 0"},
		{"[[1/a,0],[0,b]]", "", "b/a", "a != 0; b != 0"},
		{"[[a,b,0],[0,c,d],[1,0,k]]", "", "", "a*c*k + b*d != 0"},
		{"[[e,1],[1,1]]", "", "e - 1", ""},
	} {
		got, err := MatrixInverseExact(tc.matrix)
		if err != nil {
			t.Errorf("%s: %v", tc.matrix, err)
			continue
		}
		if tc.want != "" && fmt.Sprint(got.Matrix) != tc.want {
			t.Errorf("%s: inverse %v, want %s", tc.matrix, got.Matrix, tc.want)
		}
		if tc.det != "" && got.Determinant != tc.det {
			t.Errorf("%s: determinant %q, want %q", tc.matrix, got.Determinant, tc.det)
		}
		exTestConditions(t, tc.matrix, got.Conditions, tc.conditions)
		for _, p := range exTestPoints {
			A, inv := exTestInput(t, tc.matrix, p), exTestGrid(t, got.Matrix, p)
			for j := range A {
				col := make([]complex128, len(A))
				for i := range A {
					col[i] = inv[i][j]
				}
				for i, v := range exTestApply(A, col) {
					want := complex128(0)
					if i == j {
						want = 1
					}
					if !exTestClose(v, want) {
						t.Errorf("%s: (A*inverse)[%d][%d] = %v at %v", tc.matrix, i, j, v, p)
					}
				}
			}
		}
	}
}

func TestExactInverseSingularAndDeclined(t *testing.T) {
	for _, m := range []string{
		"[[1,2],[2,4]]", "[[0]]", "[[1,2,3],[4,5,6],[7,8,9]]", "[[a,a],[b,b]]", "[[1/a,1],[1,a]]",
		"[[a,b,a+b],[c,d,c+d],[1,2,3]]",
	} {
		if _, err := MatrixInverseExact(m); !errors.Is(err, ErrExactSingular) {
			t.Errorf("%s: want ErrExactSingular, got %v", m, err)
		}
	}
	for _, m := range []string{"[[1,2,3],[4,5,6]]", "[[1],[2]]"} {
		_, err := MatrixInverseExact(m)
		exTestInputError(t, m, err)
	}
	// What cannot be calculated with, or not be shown to differ from 0, is declined, never approximated.
	// Other entries outside Q(parameters) are in exact_functions_test.go.
	for _, m := range []string{"[[log(4)-2*log(2),1],[0,1]]", "[[piecewise(1,x>0,2),1],[1,1]]"} {
		_, err := MatrixInverseExact(m)
		exTestDeclined(t, m, err)
	}
}

func TestExactRREF(t *testing.T) {
	for _, tc := range []struct {
		matrix, want string
		pivots       []int
		conditions   string
	}{
		{"[[1,2,5],[3,4,6]]", "[[1 0 -4] [0 1 9/2]]", []int{0, 1}, ""},
		{"[[1,2],[2,4]]", "[[1 2] [0 0]]", []int{0}, ""},
		{"[[0,0],[0,0]]", "[[0 0] [0 0]]", []int{}, ""},
		{"[[0,2,4],[0,1,2],[1,0,0]]", "[[1 0 0] [0 1 2] [0 0 0]]", []int{0, 1}, ""},
		{"[[0,0,1],[0,0,2]]", "[[0 0 1] [0 0 0]]", []int{2}, ""},
		{"[[1,2,3],[4,5,6],[7,8,9]]", "[[1 0 -1] [0 1 2] [0 0 0]]", []int{0, 1}, ""},
		{"[[1],[2],[3]]", "[[1] [0] [0]]", []int{0}, ""},
		{"[[1/2,1/3],[1,1]]", "[[1 0] [0 1]]", []int{0, 1}, ""},
		// A symbolic pivot is recorded, never assumed.
		{"[[a,b],[c,d]]", "[[1 0] [0 1]]", []int{0, 1}, "a != 0; a*d - b*c != 0"},
		{"[[a,1],[0,0]]", "[[1 1/a] [0 0]]", []int{0}, "a != 0"},
		{"[[1,a],[0,1]]", "[[1 0] [0 1]]", []int{0, 1}, ""},
		{"[[a,a],[b,b]]", "[[1 1] [0 0]]", []int{0}, "a != 0"},
	} {
		got, err := MatrixRREFExact(tc.matrix)
		if err != nil {
			t.Errorf("%s: %v", tc.matrix, err)
			continue
		}
		if fmt.Sprint(got.Matrix) != tc.want || fmt.Sprint(got.Pivots) != fmt.Sprint(tc.pivots) || got.Rank != len(tc.pivots) {
			t.Errorf("%s: %v pivots %v rank %d, want %s pivots %v", tc.matrix, got.Matrix, got.Pivots, got.Rank, tc.want, tc.pivots)
		}
		exTestConditions(t, tc.matrix, got.Conditions, tc.conditions)
		for _, p := range exTestPoints {
			// Same row space: stacking the form under the matrix does not raise the rank.
			A, R := exTestInput(t, tc.matrix, p), exTestGrid(t, got.Matrix, p)
			stacked := append(append([][]complex128{}, A...), R...)
			if ra, rr, both := exTestRank(A), exTestRank(R), exTestRank(stacked); ra != got.Rank || rr != got.Rank || both != got.Rank {
				t.Errorf("%s at %v: ranks %d, %d and %d stacked, want %d", tc.matrix, p, ra, rr, both, got.Rank)
			}
		}
		// The form is its own reduced form.
		rows := make([]string, len(got.Matrix))
		for i, row := range got.Matrix {
			rows[i] = "[" + strings.Join(row, ",") + "]"
		}
		again, err := MatrixRREFExact("[" + strings.Join(rows, ",") + "]")
		if err != nil || fmt.Sprint(again.Matrix) != tc.want {
			t.Errorf("%s: reducing the form again gives %v, %v", tc.matrix, again, err)
		}
	}
	_, err := MatrixRREFExact("[[log(4)-2*log(2),1],[0,1]]")
	exTestDeclined(t, "a zero that is not found", err)
}

func TestExactNullspace(t *testing.T) {
	for _, tc := range []struct {
		matrix, want, conditions string
	}{
		{"[[1,2],[2,4]]", "[[-2 1]]", ""},
		{"[[1,0],[0,1]]", "[]", ""},
		{"[[0,0],[0,0]]", "[[1 0] [0 1]]", ""},
		{"[[1,2,3],[4,5,6],[7,8,9]]", "[[1 -2 1]]", ""},
		{"[[1,1,1]]", "[[-1 1 0] [-1 0 1]]", ""},
		{"[[1,2,3,4],[2,4,6,8]]", "[[-2 1 0 0] [-3 0 1 0] [-4 0 0 1]]", ""},
		{"[[1],[2]]", "[]", ""},
		{"[[a,b],[c,d]]", "[]", "a != 0; a*d - b*c != 0"},
		{"[[a,b]]", "[[-b/a 1]]", "a != 0"},
		{"[[a,a],[b,b]]", "[[-1 1]]", "a != 0"},
		{"[[1,a,0],[0,0,1]]", "[[-a 1 0]]", ""},
	} {
		got, err := MatrixNullspaceExact(tc.matrix)
		if err != nil {
			t.Errorf("%s: %v", tc.matrix, err)
			continue
		}
		if fmt.Sprint(got.Basis) != tc.want {
			t.Errorf("%s: basis %v, want %s", tc.matrix, got.Basis, tc.want)
		}
		exTestConditions(t, tc.matrix, got.Conditions, tc.conditions)
		for _, p := range exTestPoints {
			A, B := exTestInput(t, tc.matrix, p), exTestGrid(t, got.Basis, p)
			if got.Rank+len(B) != len(A[0]) || exTestRank(A) != got.Rank || exTestRank(B) != len(B) {
				t.Errorf("%s at %v: rank %d and %d basis vectors for %d columns", tc.matrix, p, got.Rank, len(B), len(A[0]))
			}
			for _, v := range B {
				for i, x := range exTestApply(A, v) {
					if !exTestClose(x, 0) {
						t.Errorf("%s: (A*v)[%d] = %v for v = %v at %v", tc.matrix, i, x, v, p)
					}
				}
			}
		}
	}
}

func TestExactCharpoly(t *testing.T) {
	for _, tc := range []struct {
		matrix, variable, want, coefficients string
	}{
		{"[[1,2],[3,4]]", "", "lambda^2 - 5*lambda - 2", "[-2 -5 1]"},
		{"[[1,2],[3,4]]", "t", "t^2 - 5*t - 2", "[-2 -5 1]"},
		{"[[5]]", "", "lambda - 5", "[-5 1]"},
		{"[[0,1],[-1,0]]", "", "lambda^2 + 1", "[1 0 1]"},
		{"[[1,1],[0,1]]", "", "lambda^2 - 2*lambda + 1", "[1 -2 1]"},
		{"[[1,-1,0],[0,5,2],[0,0,-1]]", "x", "x^3 - 5*x^2 - x + 5", "[5 -1 -5 1]"},
		{"[[1/2,0],[0,1/3]]", "", "", "[1/6 -5/6 1]"},
		{"[[a,b],[c,d]]", "t", "", "[a*d - b*c -a - d 1]"},
		{"[[a,1,0],[0,a,1],[0,0,a]]", "", "", ""},
	} {
		got, err := MatrixCharpolyExact(tc.matrix, tc.variable)
		if err != nil {
			t.Errorf("%s: %v", tc.matrix, err)
			continue
		}
		name := tc.variable
		if name == "" {
			name = "lambda"
		}
		if got.Variable != name || (tc.want != "" && got.Polynomial != tc.want) ||
			(tc.coefficients != "" && fmt.Sprint(got.Coefficients) != tc.coefficients) {
			t.Errorf("%s: %q in %s with %v, want %q with %s", tc.matrix, got.Polynomial, got.Variable, got.Coefficients, tc.want, tc.coefficients)
		}
		// The REPL's matrix_charpoly has the same convention, det(variable*I - A).
		repl, err := MatrixCharpolyString(tc.matrix, name)
		if err != nil {
			t.Fatalf("%s: matrix_charpoly: %v", tc.matrix, err)
		}
		for _, p := range exTestPoints {
			for _, x := range []complex128{0.3, -1.7, complex(0.2, 1.1)} {
				q := map[string]complex128{name: x}
				for k, v := range p {
					q[k] = v
				}
				sum, power := complex128(0), complex128(1)
				for _, c := range got.Coefficients {
					sum += exTestValue(t, c, q) * power
					power *= x
				}
				if v := exTestValue(t, got.Polynomial, q); !exTestClose(v, sum) || !exTestClose(v, exTestValue(t, repl, q)) {
					t.Errorf("%s at %v: polynomial %v, coefficients %v, matrix_charpoly %q", tc.matrix, q, v, sum, repl)
				}
			}
		}
	}
	_, err := MatrixCharpolyExact("[[a,1],[1,2]]", "a")
	exTestInputError(t, "variable in the matrix", err)
	_, err = MatrixCharpolyExact("[[1,2,3],[4,5,6]]", "")
	exTestInputError(t, "not square", err)
	_, err = MatrixCharpolyExact("[[1,2],[3,4]]", "2x")
	exTestInputError(t, "bad variable", err)
}

func TestExactLinearSolve(t *testing.T) {
	for _, tc := range []struct {
		matrix, rhs string
		consistent  bool
		particular  string
		basis       string
		conditions  string
	}{
		{"[[1,1],[1,-1]]", "[3,1]", true, "[2 1]", "[]", ""},
		{"[[1,1],[2,2]]", "[3,6]", true, "[3 0]", "[[-1 1]]", ""},
		{"[[1,1],[2,2]]", "[3,7]", false, "", "", ""},
		{"[[1,1,1],[0,1,1],[0,0,1]]", "[6,5,3]", true, "[1 2 3]", "[]", ""},
		{"[[2,1,-1],[-3,-1,2],[-2,1,2]]", "[8,-11,-3]", true, "[2 3 -1]", "[]", ""},
		// More equations than unknowns: consistent and not.
		{"[[1,1],[1,-1],[2,0]]", "[3,1,4]", true, "[2 1]", "[]", ""},
		{"[[1,1],[1,-1],[2,0]]", "[3,1,5]", false, "", "", ""},
		// Fewer equations than unknowns.
		{"[[1,1,1]]", "[3]", true, "[3 0 0]", "[[-1 1 0] [-1 0 1]]", ""},
		{"[[1,2,3],[4,5,6]]", "[6,15]", true, "[0 3 0]", "[[1 -2 1]]", ""},
		{"[[0,0],[0,0]]", "[0,0]", true, "[0 0]", "[[1 0] [0 1]]", ""},
		{"[[0,0],[0,0]]", "[0,1]", false, "", "", ""},
		// Symbols in the matrix and in the right-hand side.
		{"[[a,1],[1,1]]", "[1,2]", true, "[-1/(a - 1) (2*a - 1)/(a - 1)]", "[]", "a - 1 != 0"},
		{"[[1,1],[1,-1]]", "[a,b]", true, "", "[]", ""},
		{"[[a,b],[c,d]]", "[k,m]", true, "", "[]", "a != 0; a*d - b*c != 0"},
	} {
		name := tc.matrix + " x = " + tc.rhs
		got, err := LinearSolveExact(tc.matrix, tc.rhs)
		if err != nil {
			t.Errorf("%s: %v", name, err)
			continue
		}
		if got.Consistent != tc.consistent {
			t.Errorf("%s: consistent %v", name, got.Consistent)
			continue
		}
		exTestConditions(t, name, got.Conditions, tc.conditions)
		if !got.Consistent {
			if len(got.Particular) != 0 || len(got.Basis) != 0 {
				t.Errorf("%s: an inconsistent system has %v + %v", name, got.Particular, got.Basis)
			}
			continue
		}
		if (tc.particular != "" && fmt.Sprint(got.Particular) != tc.particular) || fmt.Sprint(got.Basis) != tc.basis {
			t.Errorf("%s: %v + span %v, want %s + span %s", name, got.Particular, got.Basis, tc.particular, tc.basis)
		}
		for _, p := range exTestPoints {
			A, b := exTestInput(t, tc.matrix, p), exTestInput(t, "["+tc.rhs+"]", p)[0]
			x := exTestGrid(t, [][]string{got.Particular}, p)[0]
			for i, v := range exTestApply(A, x) {
				if !exTestClose(v, b[i]) {
					t.Errorf("%s: (A*particular)[%d] = %v, want %v at %v", name, i, v, b[i], p)
				}
			}
			B := exTestGrid(t, got.Basis, p)
			if got.Rank+len(B) != len(A[0]) || exTestRank(B) != len(B) {
				t.Errorf("%s: rank %d with %d free directions for %d unknowns", name, got.Rank, len(B), len(A[0]))
			}
			for _, h := range B {
				for i, v := range exTestApply(A, h) {
					if !exTestClose(v, 0) {
						t.Errorf("%s: (A*basis)[%d] = %v at %v", name, i, v, p)
					}
				}
			}
		}
	}
	for _, bad := range [][2]string{{"[[1,1],[1,-1]]", "[3,1,2]"}, {"[[1,1],[1,-1]]", "[3]"}, {"[[1,1],[1]]", "[3,1]"}} {
		if _, err := LinearSolveExact(bad[0], bad[1]); err == nil {
			t.Errorf("%v: accepted", bad)
		}
	}
	_, err := LinearSolveExact("[[1,1],[1,-1]]", "[piecewise(1,x>0,2),1]")
	exTestDeclined(t, "cases in the right-hand side", err)
}

// A pivot that vanishes for some parameter value must show in the conditions: at such a value
// the printed result may be wrong, and without the condition it would be claimed there.
func TestExactConditionsCoverDegenerateParameters(t *testing.T) {
	// For a = 1 the system [[a,1],[1,1]] x = [1,2] has no solution.
	sol, err := LinearSolveExact("[[a,1],[1,1]]", "[1,2]")
	if err != nil || len(sol.Conditions) != 1 || sol.Conditions[0] != "a - 1 != 0" {
		t.Fatalf("%+v %v", sol, err)
	}
	at1, err := LinearSolveExact("[[1,1],[1,1]]", "[1,2]")
	if err != nil || at1.Consistent {
		t.Errorf("a = 1 is inconsistent: %+v %v", at1, err)
	}
	// An inconsistent verdict on symbols carries the conditions it was reached under: for
	// a = 1 the system below has the solutions x + y = 1.
	no, err := LinearSolveExact("[[a,a],[1,1]]", "[1,1]")
	if err != nil || no.Consistent || len(no.Conditions) == 0 || !reflect.DeepEqual(no.Conditions[len(no.Conditions)-1], "a - 1 != 0") {
		t.Errorf("[[a,a],[1,1]] x = [1,1]: %+v %v", no, err)
	}
	// Numbers never give a condition.
	for _, m := range []string{"[[2,1],[1,3]]", "[[1/7,5],[3,-2/9]]"} {
		inv, err := MatrixInverseExact(m)
		if err != nil || len(inv.Conditions) != 0 {
			t.Errorf("%s: %+v %v", m, inv, err)
		}
		red, err := MatrixRREFExact(m)
		if err != nil || len(red.Conditions) != 0 {
			t.Errorf("%s: %+v %v", m, red, err)
		}
	}
}
