package polynomial

import (
	"fmt"
	"math/cmplx"
	"strings"
	"testing"
)

// exTestResidual is lhs - rhs of one equation at a point.
func exTestResidual(t *testing.T, equation string, point map[string]complex128) complex128 {
	t.Helper()
	sides := strings.SplitN(equation, "=", 2)
	v := exTestValue(t, sides[0], point)
	if len(sides) == 2 {
		v -= exTestValue(t, sides[1], point)
	}
	return v
}

// exTestSystem substitutes every solution into every equation at every test point, and
// requires the solutions to be pairwise different there (no duplicates).
func exTestSystem(t *testing.T, equations []string, got *SystemSolution) {
	t.Helper()
	name := strings.Join(equations, ", ")
	for _, p := range exTestPoints {
		var seen [][]complex128
		for _, sol := range got.Solutions {
			q := map[string]complex128{}
			for k, v := range p {
				q[k] = v
			}
			values := make([]complex128, len(sol))
			for j, text := range sol {
				values[j] = exTestValue(t, text, p)
			}
			for j, v := range values {
				q[got.Variables[j]] = v
			}
			for _, eq := range equations {
				if r := exTestResidual(t, eq, q); !exTestClose(r, 0) {
					t.Errorf("%s: %v leaves %v in %q at %v", name, sol, r, eq, p)
				}
			}
			for _, other := range seen {
				same := true
				for j := range other {
					same = same && exTestClose(other[j], values[j])
				}
				if same {
					t.Errorf("%s: the solution %v is listed twice", name, sol)
				}
			}
			seen = append(seen, values)
		}
	}
}

func exTestSolutionSet(solutions [][]string) string {
	rows := make([]string, len(solutions))
	for i, s := range solutions {
		rows[i] = "(" + strings.Join(s, ", ") + ")"
	}
	return strings.Join(rows, " ")
}

func TestSolveSystemLinear(t *testing.T) {
	for _, tc := range []struct {
		equations  []string
		vars       string
		consistent bool
		solutions  string // "" with consistent: infinitely many
		particular string
		basis      string
		conditions string
	}{
		{[]string{"x + y = 3", "x - y = 1"}, "x,y", true, "(2, 1)", "", "", ""},
		{[]string{"x + y = 3", "x - y = 1"}, "y,x", true, "(1, 2)", "", "", ""},
		{[]string{"x + y + z = 6", "y + z = 5", "z = 3"}, "x,y,z", true, "(1, 2, 3)", "", "", ""},
		{[]string{"2*x + y - z = 8", "-3*x - y + 2*z = -11", "-2*x + y + 2*z = -3"}, "x,y,z", true, "(2, 3, -1)", "", "", ""},
		// Equations need not be in normal form.
		{[]string{"2*(x + y) = x + 5", "y = x - 1"}, "x,y", true, "(7/3, 4/3)", "", "", ""},
		{[]string{"x + y - 3", "x - y - 1"}, "x,y", true, "(2, 1)", "", "", ""},
		// A symbolic coefficient: unique only where a != 1.
		{[]string{"a*x + y = 1", "x + y = 2"}, "x,y", true, "(-1/(a - 1), (2*a - 1)/(a - 1))", "", "", "a - 1 != 0"},
		{[]string{"x + y = a", "x - y = b"}, "x,y", true, "((a + b)/2, (a - b)/2)", "", "", ""},
		{[]string{"x/a = 1"}, "x", true, "(a)", "", "", "a != 0"},
		// No solution.
		{[]string{"x + y = 1", "x + y = 2"}, "x,y", false, "", "", "", ""},
		{[]string{"x + y = 3", "x - y = 1", "x = 5"}, "x,y", false, "", "", "", ""},
		{[]string{"0*x = 1"}, "x", false, "", "", "", ""},
		// Infinitely many.
		{[]string{"x + y = 1", "2*x + 2*y = 2"}, "x,y", true, "", "[1 0]", "[[-1 1]]", ""},
		{[]string{"x + y + z = 3"}, "x,y,z", true, "", "[3 0 0]", "[[-1 1 0] [-1 0 1]]", ""},
		{[]string{"x + y = 3", "x - y = 1"}, "x,y,z", true, "", "[2 1 0]", "[[0 0 1]]", ""},
		// Overdetermined and consistent.
		{[]string{"x + y = 3", "x - y = 1", "2*x = 4"}, "x,y", true, "(2, 1)", "", "", ""},
	} {
		name := strings.Join(tc.equations, ", ")
		got, err := SolveSystemStrings(tc.equations, strings.Split(tc.vars, ","))
		if err != nil {
			t.Errorf("%s: %v", name, err)
			continue
		}
		if got.Method != "linear" || got.Consistent != tc.consistent || strings.Join(got.Variables, ",") != tc.vars {
			t.Errorf("%s: method %q, consistent %v, variables %v", name, got.Method, got.Consistent, got.Variables)
			continue
		}
		exTestConditions(t, name, got.Conditions, tc.conditions)
		switch {
		case !tc.consistent:
			if got.Solutions == nil || len(got.Solutions) != 0 || got.Particular != nil || got.Basis != nil {
				t.Errorf("%s: an inconsistent system returned %+v", name, got)
			}
		case tc.solutions != "":
			if exTestSolutionSet(got.Solutions) != tc.solutions || got.Particular != nil {
				t.Errorf("%s: %s, want %s", name, exTestSolutionSet(got.Solutions), tc.solutions)
			}
			exTestSystem(t, tc.equations, got)
		default:
			if got.Solutions != nil || fmt.Sprint(got.Particular) != tc.particular || fmt.Sprint(got.Basis) != tc.basis {
				t.Errorf("%s: %v, %v + span %v, want %s + span %s", name, got.Solutions, got.Particular, got.Basis, tc.particular, tc.basis)
			}
			// Particular + s*basis solves the system for several s.
			for _, s := range []string{"0", "1", "-5/3"} {
				point := make([]string, len(got.Particular))
				for j := range point {
					point[j] = "(" + got.Particular[j] + ")"
					for _, b := range got.Basis {
						point[j] += " + (" + s + ")*(" + b[j] + ")"
					}
				}
				exTestSystem(t, tc.equations, &SystemSolution{Variables: got.Variables, Solutions: [][]string{point}})
			}
		}
	}
}

func TestSolveSystemPolynomial(t *testing.T) {
	for _, tc := range []struct {
		equations  []string
		vars       string
		solutions  string // "" : checked by substitution and count only
		count      int
		conditions string
	}{
		{[]string{"x^2 + y^2 = 2", "x = y"}, "x,y", "(-1, -1) (1, 1)", 2, ""},
		// Critical points of a two-variable function.
		{[]string{"2*x - 2*y = 0", "3*y^2 - 2*x - 1 = 0"}, "x,y", "(-1/3, -1/3) (1, 1)", 2, ""},
		{[]string{"x^2 = 1", "y^2 = 4"}, "x,y", "(-1, -2) (-1, 2) (1, -2) (1, 2)", 4, ""},
		{[]string{"x*y = 6", "x + y = 5"}, "x,y", "(2, 3) (3, 2)", 2, ""},
		{[]string{"x^2 - 1"}, "x", "(-1) (1)", 2, ""},
		{[]string{"x^2 = 4"}, "x", "(-2) (2)", 2, ""},
		// A repeated root and a repeated equation give each solution once.
		{[]string{"(x - 1)^2 = 0", "(x - 1)^2 = 0", "y = x"}, "x,y", "(1, 1)", 1, ""},
		{[]string{"x^2 = 1", "(x - 1)*(y - 2) = 0", "(y - 2)^2 = 0", "x = 1"}, "x,y", "(1, 2)", 1, ""},
		{[]string{"(x - 1)*(x - 2) = 0", "(x - 1)*(x - 3) = 0", "y^2 = x"}, "x,y", "(1, -1) (1, 1)", 2, ""},
		// Three unknowns.
		{[]string{"x + y + z = 6", "x*y*z = 6", "x*y + y*z + z*x = 11", "x - y = -1", "z = 3"}, "x,y,z", "(1, 2, 3)", 1, ""},
		{[]string{"x^2 = 1", "y = x + 1", "z = x*y"}, "x,y,z", "(-1, 0, 0) (1, 2, 2)", 2, ""},
		// Irrational and complex solutions.
		{[]string{"x^2 + y^2 = 1", "x + y = 0"}, "x,y", "", 2, ""},
		{[]string{"x^2 + y^2 = 1", "y = x^2"}, "x,y", "", 4, ""},
		{[]string{"x^2 = 2", "y^2 = 3"}, "x,y", "", 4, ""},
		{[]string{"x^2 = 2", "y^2 = 2", "z*(x - y) = 1"}, "x,y,z", "", 2, ""},
		{[]string{"x^2 + y = 0", "y^2 + x = 0"}, "x,y", "", 4, ""},
		{[]string{"x^2 + 1 = 0", "y = x"}, "x,y", "(-sqrt(-1), -sqrt(-1)) (sqrt(-1), sqrt(-1))", 2, ""},
		// Symbols: the list is complete only under the conditions.
		{[]string{"a*x - b*x*y = 0", "d*x*y - c*y = 0"}, "x,y", "(c/d, a/b) (0, 0)", 2, "a != 0; b != 0; c != 0; d != 0"},
		// At a = 2 or a = -2 the two listed solutions coincide; the list is still the solution set.
		{[]string{"x*y = 1", "x + y = a"}, "x,y", "", 2, ""},
		{[]string{"x^2 = a", "y = x*b"}, "x,y", "", 2, "b != 0"},
		{[]string{"x^2 = a^2", "y = x"}, "x,y", "(-a, -a) (a, a)", 2, ""},
	} {
		name := strings.Join(tc.equations, ", ")
		got, err := SolveSystemStrings(tc.equations, strings.Split(tc.vars, ","))
		if err != nil {
			t.Errorf("%s: %v", name, err)
			continue
		}
		if got.Method != "groebner" || !got.Consistent || len(got.Solutions) != tc.count || got.Particular != nil {
			t.Errorf("%s: method %q, consistent %v, %d solutions %v, want %d", name, got.Method, got.Consistent, len(got.Solutions), got.Solutions, tc.count)
		}
		if tc.solutions != "" {
			if exTestSolutionSet(got.Solutions) != tc.solutions {
				t.Errorf("%s: %s, want %s", name, exTestSolutionSet(got.Solutions), tc.solutions)
			}
		}
		exTestConditions(t, name, got.Conditions, tc.conditions)
		exTestSystem(t, tc.equations, got)
	}
}

// The order of the solutions is fixed: the same system gives the same list, and it does not
// depend on the order of the equations.
func TestSolveSystemOrderIsDeterministic(t *testing.T) {
	a, err := SolveSystemStrings([]string{"x^2 = 1", "y^2 = 4"}, []string{"x", "y"})
	if err != nil {
		t.Fatal(err)
	}
	for i := 0; i < 5; i++ {
		b, err := SolveSystemStrings([]string{"y^2 = 4", "x^2 = 1"}, []string{"x", "y"})
		if err != nil || exTestSolutionSet(b.Solutions) != exTestSolutionSet(a.Solutions) {
			t.Fatalf("run %d: %v %v, first %v", i, b, err, a.Solutions)
		}
	}
	if exTestSolutionSet(a.Solutions) != "(-1, -2) (-1, 2) (1, -2) (1, 2)" {
		t.Errorf("order: %s", exTestSolutionSet(a.Solutions))
	}
}

func TestSolveSystemInconsistentPolynomial(t *testing.T) {
	for _, tc := range []struct {
		equations  []string
		conditions string
	}{
		{[]string{"x^2 + y^2 = 1", "x^2 + y^2 = 2"}, ""},
		{[]string{"x*y = 1", "x = 0"}, ""},
		{[]string{"x^2 = 1", "x^2 = 4", "y = x"}, ""},
	} {
		name := strings.Join(tc.equations, ", ")
		got, err := SolveSystemStrings(tc.equations, []string{"x", "y"})
		if err != nil || got.Consistent || got.Solutions == nil || len(got.Solutions) != 0 {
			t.Errorf("%s: %+v %v", name, got, err)
			continue
		}
		exTestConditions(t, name, got.Conditions, tc.conditions)
	}
	// With a symbol the verdict holds only where the symbol does not make the system solvable:
	// a = 1, x = 2 has the solution x = 2 when a = 1.
	got, err := SolveSystemStrings([]string{"a = 1", "x = 2"}, []string{"x"})
	if err != nil || got.Consistent || strings.Join(got.Conditions, "; ") != "a - 1 != 0" {
		t.Errorf("a = 1, x = 2: %+v %v", got, err)
	}
}

// What cannot be solved completely is declined; no partial list of solutions is returned.
func TestSolveSystemDeclined(t *testing.T) {
	for _, tc := range []struct {
		name      string
		equations []string
		vars      string
	}{
		{"transcendental", []string{"sin(x) + y = 1", "x - y = 0"}, "x,y"},
		{"exponential", []string{"exp(x) = y", "x + y = 1"}, "x,y"},
		{"quintic with a symbol", []string{"x^5 - a*x - 1 = y", "y = 0"}, "x,y"},
	} {
		got, err := SolveSystemStrings(tc.equations, strings.Split(tc.vars, ","))
		exTestDeclined(t, tc.name, err)
		if got != nil {
			t.Errorf("%s: a declined system returned %+v", tc.name, got)
		}
	}
	for _, tc := range []struct {
		name      string
		equations []string
		vars      []string
	}{
		{"no equation", nil, []string{"x"}},
		{"no unknown", []string{"x = 1"}, nil},
		{"unknown twice", []string{"x = 1"}, []string{"x", "x"}},
	} {
		_, err := SolveSystemStrings(tc.equations, tc.vars)
		exTestInputError(t, tc.name, err)
	}
}

// One unknown with --vars: polynomial equations go through the system solver, and the
// answers agree with the one-unknown solver.
func TestSolveSystemSingleUnknownAgreesWithSolve(t *testing.T) {
	for _, eq := range []string{"x^2 - 5*x + 6 = 0", "x^3 = 8", "x^2 + x + 1 = 0", "2*x + 3 = 0", "x^4 - 5*x^2 + 4 = 0", "x^2 = 2"} {
		got, err := SolveSystemStrings([]string{eq}, []string{"x"})
		if err != nil {
			t.Errorf("%s: %v", eq, err)
			continue
		}
		single, err := SolveEquationString(eq, "x")
		if err != nil {
			t.Fatalf("%s: solve: %v", eq, err)
		}
		if len(got.Solutions) != len(single.Solutions) {
			t.Errorf("%s: %v, solve gives %v", eq, got.Solutions, single.Solutions)
			continue
		}
		exTestSystem(t, []string{eq}, got)
		for _, s := range single.Solutions {
			found := false
			for _, g := range got.Solutions {
				found = found || exTestClose(exTestValue(t, g[0], nil), exTestValue(t, s, nil))
			}
			if !found {
				t.Errorf("%s: %s is missing from %v", eq, s, got.Solutions)
			}
		}
	}
}

// Systems whose solutions are roots without radicals: each is put into the equations.
func TestSolveSystemRootNumbers(t *testing.T) {
	for _, tc := range []struct {
		equations [2][2]string
		count     int
	}{
		{[2][2]string{{"x^5 - x - 1", "y"}, {"y", "0"}}, 5},
		{[2][2]string{{"x^3 + y^3", "1"}, {"x^4 + y", "7"}}, 12},
		{[2][2]string{{"1/x + x^4", "1"}, {"x", "y"}}, 5},
		{[2][2]string{{"1/x + x^4", "y"}, {"y", "1"}}, 5},
	} {
		var equations []string
		for _, e := range tc.equations {
			equations = append(equations, e[0]+" = "+e[1])
		}
		got, err := SolveSystemStrings(equations, []string{"x", "y"})
		if err != nil || len(got.Solutions) != tc.count {
			t.Errorf("%v: %+v, %v, want %d solutions", equations, got, err, tc.count)
			continue
		}
		seen := map[complex128]bool{}
		for _, s := range got.Solutions {
			seen[answerValue(t, s[0])] = true
			for _, e := range tc.equations {
				residual, err := SubsExprString("("+e[0]+")-("+e[1]+")", map[string]string{"x": s[0], "y": s[1]})
				if err != nil {
					t.Fatal(err)
				}
				if z := answerValue(t, residual); cmplx.Abs(z) > 1e-8 {
					t.Errorf("%v: %v leaves %v in %v", equations, s, z, e)
				}
			}
		}
		if len(seen) != tc.count {
			t.Errorf("%v: %d different solutions, want %d", equations, len(seen), tc.count)
		}
	}
}
