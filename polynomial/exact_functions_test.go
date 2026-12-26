package polynomial

import (
	"errors"
	"fmt"
	"math/rand"
	"slices"
	"strings"
	"testing"
)

func exRowsText(rows [][]string) string {
	parts := make([]string, len(rows))
	for i, row := range rows {
		parts[i] = "[" + strings.Join(row, ", ") + "]"
	}
	return "[" + strings.Join(parts, ", ") + "]"
}

func TestMatrixInverseWithFunctions(t *testing.T) {
	for _, tc := range []struct {
		matrix, want string
		conditions   []string
	}{
		{"[[sin(t),cos(t)],[cos(t),-sin(t)]]", "[[sin(t), cos(t)], [cos(t), -sin(t)]]", nil},
		{"[[cos(t),-sin(t)],[sin(t),cos(t)]]", "[[cos(t), sin(t)], [-sin(t), cos(t)]]", nil},
		{"[[cosh(t),sinh(t)],[sinh(t),cosh(t)]]", "[[cosh(t), -sinh(t)], [-sinh(t), cosh(t)]]", nil},
		{"[[sin(t)^2+cos(t)^2-1,1],[1,0]]", "[[0, 1], [1, 0]]", nil},
		{"[[sin(t),1],[2,3]]", "[[3/(3*sin(t) - 2), -1/(3*sin(t) - 2)], [-2/(3*sin(t) - 2), sin(t)/(3*sin(t) - 2)]]", []string{"3*sin(t) - 2 != 0"}},
		{"[[cos(t),0],[0,1+cos(t)]]", "[[1/cos(t), 0], [0, (-cos(t) + 1)/sin(t)^2]]", []string{"cos(t) != 0", "sin(t) != 0"}},
		// 2*t and t share the generators at t.
		{"[[sin(2*t),sin(t)],[cos(t),1]]", "[[1/(sin(t)*cos(t)), -1/cos(t)], [-1/sin(t), 2]]", []string{"cos(t) != 0", "sin(t) != 0"}},
		{"[[exp(t),0],[0,exp(-2*t)]]", "[[1/exp(t), 0], [0, exp(2*t)]]", nil},
		{"[[sqrt(2),1],[1,sqrt(8)]]", "[[2*sqrt(2)/3, -1/3], [-1/3, sqrt(2)/3]]", nil},
		{"[[1,i],[-i,2]]", "[[2, -i], [i, 1]]", nil},
		{"[[f(t),1],[0,x]]", "[[1/f(t), -1/(x*f(t))], [0, 1/x]]", []string{"f(t) != 0", "x != 0"}},
		{"[[besselj(0,x),0],[0,1]]", "[[1/besselj(0, x), 0], [0, 1]]", []string{"besselj(0, x) != 0"}},
		{"[[abs(x),0],[0,1]]", "[[1/abs(x), 0], [0, 1]]", []string{"abs(x) != 0"}},
		{"[[e,pi],[pi,1]]", "[[-1/(pi^2 - e), pi/(pi^2 - e)], [pi/(pi^2 - e), -e/(pi^2 - e)]]", nil},
	} {
		got, err := MatrixInverseExact(tc.matrix)
		if err != nil {
			t.Errorf("%s: %v", tc.matrix, err)
			continue
		}
		if exRowsText(got.Matrix) != tc.want || !slices.Equal(got.Conditions, tc.conditions) {
			t.Errorf("%s: %s if %q, want %s if %q", tc.matrix, exRowsText(got.Matrix), got.Conditions, tc.want, tc.conditions)
		}
	}
}

func TestMatrixWithFunctionsDeclines(t *testing.T) {
	for _, matrix := range []string{
		"[[sin(t)^2+cos(t)^2-1,0],[1,0]]",
		"[[sin(a+b)-sin(a)*cos(b)-cos(a)*sin(b),0],[1,1]]",
		"[[exp(2*t),exp(t)],[exp(t),1]]",
		"[[sqrt(2),2],[1,sqrt(2)]]",
		"[[cosh(t)^2-sinh(t)^2-1,0],[1,1]]",
		"[[exp(t)-cosh(t)-sinh(t),0],[1,1]]",
	} {
		if got, err := MatrixInverseExact(matrix); !errors.Is(err, ErrExactSingular) {
			t.Errorf("%s: %v, %v, want singular", matrix, got, err)
		}
	}
	// Zero, but not by the relations in use: neither 0 nor a condition, but declined.
	for _, matrix := range []string{"[[log(4)-2*log(2),1],[0,1]]", "[[abs(x^2)^2-abs(x)^4,0],[0,1]]"} {
		if got, err := MatrixInverseExact(matrix); err == nil || !strings.Contains(err.Error(), "could not be decided") {
			t.Errorf("%s: %v, %v, want an undecided zero", matrix, got, err)
		}
	}
	var in *ExactInputError
	if _, err := MatrixInverseExact("[[1/(sin(t)^2+cos(t)^2-1),0],[0,1]]"); !errors.As(err, &in) {
		t.Errorf("a division by zero gives %v", err)
	}
	if _, err := MatrixCharpolyExact("[[sin(t),1],[2,3]]", "t"); !errors.As(err, &in) {
		t.Errorf("the variable t of the matrix gives %v", err)
	}
}

func TestMatrixOperationsWithFunctions(t *testing.T) {
	rref, err := MatrixRREFExact("[[sin(t),cos(t),1],[2*sin(t),2*cos(t),x]]")
	if err != nil || exRowsText(rref.Matrix) != "[[1, cos(t)/sin(t), 0], [0, 0, 1]]" || rref.Rank != 2 ||
		!slices.Equal(rref.Conditions, []string{"sin(t) != 0", "x - 2 != 0"}) {
		t.Errorf("rref: %+v, %v", rref, err)
	}
	null, err := MatrixNullspaceExact("[[1,sqrt(2)],[sqrt(2),2]]")
	if err != nil || exRowsText(null.Basis) != "[[-sqrt(2), 1]]" || null.Rank != 1 || null.Conditions != nil {
		t.Errorf("nullspace: %+v, %v", null, err)
	}
	poly, err := MatrixCharpolyExact("[[cos(t),-sin(t)],[sin(t),cos(t)]]", "")
	if err != nil || poly.Polynomial != "lambda^2 - 2*cos(t)*lambda + 1" || !slices.Equal(poly.Coefficients, []string{"1", "-2*cos(t)", "1"}) {
		t.Errorf("charpoly: %+v, %v", poly, err)
	}
	for _, tc := range []struct{ matrix, rhs, want, conditions string }{
		{"[[cos(t),-sin(t)],[sin(t),cos(t)]]", "[1,0]", "true [cos(t) -sin(t)] []", "[]"},
		{"[[1,2],[2,4]]", "[sin(t),2*sin(t)]", "true [sin(t) 0] [[-2 1]]", "[]"},
		{"[[1,2],[2,4]]", "[sin(t),cos(t)]", "false [] []", "[2*sin(t) - cos(t) != 0]"},
	} {
		got, err := LinearSolveExact(tc.matrix, tc.rhs)
		if err != nil {
			t.Errorf("linsolve %s, %s: %v", tc.matrix, tc.rhs, err)
			continue
		}
		if text := fmt.Sprint(got.Consistent, got.Particular, got.Basis); text != tc.want || fmt.Sprint(got.Conditions) != tc.conditions {
			t.Errorf("linsolve %s, %s: %s if %v, want %s if %s", tc.matrix, tc.rhs, text, got.Conditions, tc.want, tc.conditions)
		}
	}
}

func TestMatrixEigenvectorsWithFunctions(t *testing.T) {
	for _, tc := range []struct{ matrix, want string }{
		{"[[cos(t),-sin(t)],[sin(t),cos(t)]]", "-sin(t)*i + cos(t) 1 [[-i, 1]]; sin(t)*i + cos(t) 1 [[i, 1]]"},
		{"[[cos(t),sin(t)],[sin(t),-cos(t)]]", "-1 1 [[(cos(t) - 1)/sin(t), 1]]; 1 1 [[(cos(t) + 1)/sin(t), 1]]"},
		// The factors over Q(sqrt(2)), by the norm.
		{"[[sqrt(2),1],[1,sqrt(2)]]", "sqrt(2) - 1 1 [[-1, 1]]; sqrt(2) + 1 1 [[1, 1]]"},
		{"[[0,-i],[i,0]]", "-1 1 [[i, 1]]; 1 1 [[-i, 1]]"},
		{"[[sqrt(2),1],[0,sqrt(2)]]", "sqrt(2) 2 [[1, 0]]"},
	} {
		got, err := MatrixEigenvectorsExact(tc.matrix)
		if err != nil {
			t.Errorf("%s: %v", tc.matrix, err)
			continue
		}
		var parts []string
		for _, s := range got.Spaces {
			parts = append(parts, fmt.Sprint(s.Eigenvalue, " ", s.Multiplicity, " ", exRowsText(s.Basis)))
		}
		if text := strings.Join(parts, "; "); text != tc.want {
			t.Errorf("%s: %s, want %s", tc.matrix, text, tc.want)
		}
	}
}

// The operations over the tower agree with those over K on rational matrices.
func TestMatrixTowerAgreesWithRationalFunctions(t *testing.T) {
	r := rand.New(rand.NewSource(5))
	for k := 0; k < 25; k++ {
		n := 1 + r.Intn(4)
		text := randomMatrixText(r, n, n)
		rational, err := MatrixInverseExact(text)
		f, A, _, readErr := readFunctions(text, "")
		if readErr != nil {
			t.Fatal(readErr)
		}
		tower, towerErr := f.inverse(A)
		if (err == nil) != (towerErr == nil) || err == nil && exRowsText(rational.Matrix) != exRowsText(tower.Matrix) {
			t.Fatalf("%s: %v (%v) over K, %v (%v) over the tower", text, rational, err, tower, towerErr)
		}
	}
}

// Random matrices with functions as entries: at a point where the conditions hold, the product with the
// printed inverse is the identity.
func TestMatrixInverseWithFunctionsNumerically(t *testing.T) {
	r := rand.New(rand.NewSource(6))
	entries := []string{"0", "1", "-2", "x", "sin(t)", "cos(t)", "exp(t)", "sqrt(3)", "tan(t)", "sin(2*t)", "exp(-t/2)", "sqrt(x)", "log(x)"}
	inverted := 0
	point := exSamplePoint(map[string]bool{"t": true, "x": true}, 1)
	for k := 0; k < 30; k++ {
		rows := make([][]string, 2)
		for i := range rows {
			rows[i] = []string{entries[r.Intn(len(entries))], entries[r.Intn(len(entries))]}
		}
		text := exRowsText(rows)
		got, err := MatrixInverseExact(text)
		if err != nil {
			if !errors.Is(err, ErrExactSingular) {
				t.Errorf("%s: %v", text, err)
			}
			continue
		}
		inverted++
		for i := range rows {
			for j := range rows {
				check := fmt.Sprintf("(%s)*(%s) + (%s)*(%s)", rows[i][0], got.Matrix[0][j], rows[i][1], got.Matrix[1][j])
				if i == j {
					check += " - 1"
				}
				if nonzero, ok := exNonzeroAt(check, point); !ok || nonzero {
					t.Fatalf("%s: entry %d,%d of A*A^(-1) fails with %v", text, i, j, got.Matrix)
				}
			}
		}
	}
	if inverted < 15 {
		t.Errorf("only %d matrices had an inverse", inverted)
	}
}
