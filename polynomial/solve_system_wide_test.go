package polynomial

import (
	"math"
	"math/cmplx"
	"strings"
	"testing"
)

// exTestWideText prints a solution set in one line: "(1/y, y) free y if y != 0; ...".
func exTestWideText(got *SystemSolution) string {
	rows := make([]string, len(got.Solutions))
	for i, s := range got.Solutions {
		rows[i] = "(" + strings.Join(s, ", ") + ")"
		if got.Free != nil && len(got.Free[i]) > 0 {
			rows[i] += " free " + strings.Join(got.Free[i], ",")
		}
		if got.SolutionConditions != nil && len(got.SolutionConditions[i]) > 0 {
			rows[i] += " if " + strings.Join(got.SolutionConditions[i], ", ")
		}
	}
	return strings.Join(rows, "; ")
}

// exTestWide solves a system, checks the shape of the result, and substitutes every solution into
// the equations for several values of its free unknowns, integer parameters and symbols.
func exTestWide(t *testing.T, equations []string, vars string) *SystemSolution {
	t.Helper()
	name := strings.Join(equations, ", ")
	got, err := SolveSystemStrings(equations, strings.Split(vars, ","))
	if err != nil {
		t.Errorf("%s: %v", name, err)
		return nil
	}
	if got.Consistent != (len(got.Solutions) > 0) || got.Solutions == nil {
		t.Errorf("%s: consistent %v with %v", name, got.Consistent, got.Solutions)
	}
	if got.Free != nil && len(got.Free) != len(got.Solutions) || got.SolutionConditions != nil && len(got.SolutionConditions) != len(got.Solutions) {
		t.Errorf("%s: free %v and conditions %v are not parallel to %v", name, got.Free, got.SolutionConditions, got.Solutions)
	}
	integer := map[string]bool{}
	for _, p := range got.Parameters {
		integer[p] = true
	}
	for i, row := range got.Solutions {
		names := identifiersIn(row...)
		for j, v := range got.Variables {
			free := got.Free != nil && sysContains(got.Free[i], v)
			if free != (row[j] == v) {
				t.Errorf("%s: %s = %s, free %v", name, v, row[j], got.Free)
			}
			if names[v] && !free {
				t.Errorf("%s: %v contains %s, which is not free", name, row, v)
			}
		}
		for k, p := range exTestPoints {
			point := map[string]complex128{"x": 1.31, "y": complex(0.83, 0.3), "z": -0.57, "w": 2.4, "l": 0.77, "n": 0.9}
			for s, v := range p {
				point[s] = v
			}
			for s := range integer {
				point[s] = complex(float64(3*k+len(s)+1), 0)
			}
			for j, v := range got.Variables {
				if row[j] != v {
					point[v+"_"] = exTestValue(t, row[j], point)
				}
			}
			for j, v := range got.Variables {
				if row[j] != v {
					point[v] = point[v+"_"]
				}
			}
			for _, eq := range equations {
				if r := exTestResidual(t, eq, point); !exTestClose(r, 0) {
					t.Errorf("%s: solution %v leaves %v in %q", name, row, r, eq)
				}
			}
		}
	}
	return got
}

// exTestCovers requires a known solution to be a member of the printed set.
func exTestCovers(t *testing.T, got *SystemSolution, point map[string]complex128) {
	t.Helper()
	for i, row := range got.Solutions {
		member := true
		for j, v := range got.Variables {
			ev, err := NewAnswerEvaluator(row[j], "")
			if err != nil {
				t.Fatal(err)
			}
			value := ev.Eval(point)
			if value.Err != "" {
				member = false
				break
			}
			re, _ := value.Re.Float64()
			im, _ := value.Im.Float64()
			member = member && cmplx.Abs(complex(re, im)-point[v]) < 1e-9
		}
		if member && got.SolutionConditions != nil {
			member = systemConditionsHold(got.SolutionConditions[i], point)
		}
		if member {
			return
		}
	}
	t.Errorf("%v is a solution, and %s does not contain it", point, exTestWideText(got))
}

// Denominators are cleared, and a solution at which one of them is zero is no solution.
func TestSolveSystemDenominators(t *testing.T) {
	for _, tc := range []struct {
		equations []string
		vars      string
		want      string
		conds     string
	}{
		{[]string{"1/x + y = 2", "x - y = 0"}, "x,y", "(1, 1)", ""},
		{[]string{"1/x = 3"}, "x", "(1/3)", ""},
		{[]string{"2/x + 3/y = 2", "4/x - 3/y = 1"}, "x,y", "(2, 3)", ""},
		{[]string{"x^(-2) = 4", "x*y = 1"}, "x,y", "(-1/2, -2); (1/2, 2)", ""},
		// A denominator removes some of the solutions, or all of them.
		{[]string{"(x^2-1)/(x-1) = 0"}, "x", "(-1)", ""},
		{[]string{"(x^2-1)/(x-1) = 2", "y = x"}, "x,y", "", ""},
		{[]string{"x/y = 0", "x = y"}, "x,y", "", ""},
		{[]string{"x*y/x = 0", "x = 0"}, "x,y", "", ""},
		// Divisors as written: x/x is 1 only where x != 0, and 1/(1/x) has no value at 0.
		{[]string{"x/x + y = 1", "x*(x-2) = 0"}, "x,y", "(2, 0)", ""},
		{[]string{"1/(1/x) + y = 1", "y = 1"}, "x,y", "", ""},
		// With a parameter, and with a free unknown.
		{[]string{"a/x = 1", "y = x"}, "x,y", "(a, a)", "a != 0"},
		{[]string{"y/x = 1"}, "x,y", "(y, y) free y if y != 0", ""},
		{[]string{"1/x + 1/y = 1"}, "x,y", "(y/(y - 1), y) free y if y != 0, y - 1 != 0", ""},
	} {
		got := exTestWide(t, tc.equations, tc.vars)
		if got == nil {
			continue
		}
		if text := exTestWideText(got); text != tc.want {
			t.Errorf("%v: %s, want %s", tc.equations, text, tc.want)
		}
		exTestConditions(t, strings.Join(tc.equations, ", "), got.Conditions, tc.conds)
	}
}

// Infinitely many solutions: every family is listed, none inside another, and no family where
// there are finitely many.
func TestSolveSystemFamilies(t *testing.T) {
	for _, tc := range []struct {
		equations []string
		vars      string
		want      string
		members   []map[string]complex128
	}{
		{[]string{"x*y = 0", "x^2 = 0"}, "x,y", "(0, y) free y", []map[string]complex128{{"x": 0, "y": 7}, {"x": 0, "y": 0}}},
		{[]string{"x*y = 0", "x^2*y = 0"}, "x,y", "(0, y) free y; (x, 0) free x", []map[string]complex128{{"x": 0, "y": 7}, {"x": -3, "y": 0}}},
		// The gradient of x^2*y^2, and of (x^2+y^2-1)^2: a curve of critical points and the origin.
		{[]string{"2*x*y^2 = 0", "2*x^2*y = 0"}, "x,y", "(0, y) free y; (x, 0) free x", nil},
		{[]string{"4*x*(x^2+y^2-1) = 0", "4*y*(x^2+y^2-1) = 0"}, "x,y", "(sqrt(1 - y^2), y) free y; (-sqrt(1 - y^2), y) free y; (0, 0)",
			[]map[string]complex128{{"x": 0.6, "y": 0.8}, {"x": -0.6, "y": -0.8}, {"x": 1, "y": 0}, {"x": 0, "y": 0}}},
		// Families of two dimensions beside one of dimension one.
		{[]string{"x*(y - 1) = 0", "x*(z - 2) = 0"}, "x,y,z", "(0, y, z) free y,z; (x, 1, 2) free x",
			[]map[string]complex128{{"x": 0, "y": 5, "z": 4}, {"x": 5, "y": 1, "z": 2}, {"x": 0, "y": 1, "z": 2}}},
		{[]string{"x*y*z = 0"}, "x,y,z", "(0, y, z) free y,z; (x, 0, z) free x,z; (x, y, 0) free x,y", nil},
		// The formula of the main family has no value at y = 0, where there are more solutions.
		{[]string{"x*y = z", "z*y = 0"}, "x,y,z", "(x, 0, 0) free x; (0, y, 0) free y", []map[string]complex128{{"x": 3, "y": 0, "z": 0}, {"x": 0, "y": 3, "z": 0}}},
		{[]string{"x*y = 1"}, "x,y", "(1/y, y) free y if y != 0", []map[string]complex128{{"x": 2, "y": 0.5}}},
		{[]string{"x*y = z"}, "x,y,z", "(z/y, y, z) free y,z if y != 0; (x, 0, 0) free x", []map[string]complex128{{"x": 3, "y": 0, "z": 0}, {"x": 2, "y": 3, "z": 6}, {"x": 0, "y": 5, "z": 0}}},
		{[]string{"x^3 = y^2"}, "y,x", "(sqrt(x^3), x) free x; (-sqrt(x^3), x) free x", []map[string]complex128{{"x": 4, "y": 8}, {"x": 4, "y": -8}, {"x": 0, "y": 0}}},
	} {
		got := exTestWide(t, tc.equations, tc.vars)
		if got == nil {
			continue
		}
		if text := exTestWideText(got); text != tc.want {
			t.Errorf("%v: %s, want %s", tc.equations, text, tc.want)
		}
		for _, p := range tc.members {
			exTestCovers(t, got, p)
		}
	}
	// With parameters the families hold under conditions, as every other result.
	got := exTestWide(t, []string{"a*x*y = 0"}, "x,y")
	if got != nil {
		exTestConditions(t, "a*x*y", got.Conditions, "a != 0")
	}
	// Finitely many solutions have no "free".
	if got = exTestWide(t, []string{"x^2 + y^2 = 2", "x = y"}, "x,y"); got != nil && (got.Free != nil || got.SolutionConditions != nil) {
		t.Errorf("a finite list has free %v and conditions %v", got.Free, got.SolutionConditions)
	}
}

// Equations that are polynomial in functions of the unknowns.
func TestSolveSystemFunctions(t *testing.T) {
	for _, tc := range []struct {
		equations []string
		vars      string
		want      string
		params    string
	}{
		// Lagrange multipliers with roots.
		{[]string{"1/(2*sqrt(x)) = l", "1/(2*sqrt(y)) = l", "x + y = 1"}, "x,y,l", "(1/2, 1/2, sqrt(1/2))", ""},
		{[]string{"1/2*x^(-1/2)*y^(1/2) = l", "1/2*x^(1/2)*y^(-1/2) = l", "x + y = 10"}, "x,y,l", "(5, 5, 1/2)", ""},
		{[]string{"x/sqrt(x^2+y^2) = l", "y/sqrt(x^2+y^2) = 2*l", "x + 2*y = 5"}, "x,y,l", "(1, 2, 1/5*sqrt(5))", ""},
		// Only the principal root counts: sqrt(x+1) = x - 1 has the root 0 of its square as well.
		{[]string{"sqrt(x+1) = x - 1", "y = x"}, "x,y", "(3, 3)", ""},
		{[]string{"sqrt(x) + sqrt(y) = 3", "x - y = 3"}, "x,y", "(4, 1)", ""},
		{[]string{"sqrt(x) = -2", "y = 1"}, "x,y", "", ""},
		{[]string{"x^(1/3) = 2", "y = x"}, "x,y", "(8, 8)", ""},
		{[]string{"sqrt(x^2+y^2) = 5", "x = 3"}, "x,y", "(3, -4); (3, 4)", ""},
		{[]string{"y = sqrt(x)"}, "x,y", "(x, sqrt(x)) free x", ""},
		// Constant roots.
		{[]string{"sqrt(2)*x + y = 1", "x - y = 0"}, "x,y", "(sqrt(2) - 1, sqrt(2) - 1)", ""},
		// Exponentials and logarithms.
		{[]string{"exp(x) = y"}, "x,y", "(x, exp(x)) free x", ""},
		{[]string{"x*exp(x) = 0", "y = exp(x)"}, "x,y", "(0, 1)", ""},
		{[]string{"exp(x)*y = 0", "exp(x)*(y + 1) = 0"}, "x,y", "", ""},
		{[]string{"exp(x)*(2*x + x^2) = 0", "y = x"}, "x,y", "(-2, -2); (0, 0)", ""},
		{[]string{"exp(x) + exp(y) = 3", "exp(x)*exp(y) = 2"}, "x,y", "(2*i*n*pi + log(2), 2*i*k*pi); (2*i*n*pi, 2*i*k*pi + log(2))", "n k"},
		{[]string{"y = log(x)"}, "x,y", "(x, log(x)) free x if x != 0", ""},
		// Circular functions.
		{[]string{"sin(x) = 0", "y = 1"}, "x,y", "(2*n*pi, 1); (2*n*pi + pi, 1)", "n"},
		{[]string{"sin(x)/x = 0", "y = 1"}, "x,y", "(2*n*pi, 1) if n != 0; (2*n*pi + pi, 1)", "n"},
		{[]string{"sin(x) = 1/2", "cos(x) = sqrt(3)/2"}, "x", "(2*n*pi + 1/6*pi)", "n"},
		{[]string{"sin(x) + cos(x) = 1", "y = sin(x)"}, "x,y", "(2*n*pi + 1/2*pi, 1); (2*n*pi, 0)", "n"},
		{[]string{"tan(x) = 1", "y = x"}, "x,y", "(n*pi + 1/4*pi, n*pi + 1/4*pi)", "n"},
		{[]string{"sin(x + y) = 0"}, "x,y", "(2*n*pi - y, y) free y; (2*n*pi + pi - y, y) free y", "n"},
		// The integer parameters avoid the names of the input.
		{[]string{"sin(x) = 0", "y = n*k"}, "x,y", "(2*m*pi, k*n); (2*m*pi + pi, k*n)", "m"},
	} {
		got := exTestWide(t, tc.equations, tc.vars)
		if got == nil {
			continue
		}
		if text := exTestWideText(got); text != tc.want {
			t.Errorf("%v: %s, want %s", tc.equations, text, tc.want)
		}
		if strings.Join(got.Parameters, " ") != tc.params {
			t.Errorf("%v: parameters %q, want %q", tc.equations, got.Parameters, tc.params)
		}
	}
}

// All 8 classes of solutions of cos(x)*sin(y) = sin(x)*cos(y) = 0 are there.
func TestSolveSystemFunctionsComplete(t *testing.T) {
	got := exTestWide(t, []string{"cos(x)*sin(y) = 0", "sin(x)*cos(y) = 0"}, "x,y")
	if got == nil {
		return
	}
	for j := 0; j < 4; j++ {
		for k := 0; k < 4; k++ {
			if (j+k)%2 != 0 {
				continue
			}
			x, y := float64(j)*math.Pi/2, float64(k)*math.Pi/2
			covered := false
			for n := -1.0; n <= 1; n++ {
				for m := -1.0; m <= 1; m++ {
					for _, row := range got.Solutions {
						p := map[string]complex128{"n": complex(n, 0), "k": complex(m, 0)}
						covered = covered || exTestClose(exTestValue(t, row[0], p), complex(x, 0)) && exTestClose(exTestValue(t, row[1], p), complex(y, 0))
					}
				}
			}
			if !covered {
				t.Errorf("(%g, %g) is missing in %s", x, y, exTestWideText(got))
			}
		}
	}
}

// Declined, with the reason: no list is printed that is not known to be complete.
func TestSolveSystemWideDeclined(t *testing.T) {
	for _, tc := range []struct {
		equations []string
		vars      string
		reason    string
	}{
		{[]string{"exp(x) = y", "x + y = 1"}, "x,y", "the equations tie x to exp(x)"},
		{[]string{"sin(x) + y = 1", "x - y = 0"}, "x,y", "the equations tie x to sin(x)"},
		{[]string{"sqrt(x) = a", "y = 1"}, "x,y", "the branch of sqrt(a^2) depends on the symbols in it"},
		{[]string{"sqrt(x^2) = x", "y = 1"}, "x,y", "the branch of"},
		{[]string{"abs(x) = 1", "y = 1"}, "x,y", "the function abs"},
		{[]string{"x^y = 2", "y = 1"}, "x,y", "an exponent that is not a rational number"},
		{[]string{"(sin(1)^2+cos(1)^2-1)*x + y = 1", "x*y = 2"}, "x,y", "(1)"},
		{[]string{"1/x + a*x^4 = y", "y = 1"}, "x,y", "no exact expression"},
	} {
		got, err := SolveSystemStrings(tc.equations, strings.Split(tc.vars, ","))
		exTestDeclined(t, strings.Join(tc.equations, ", "), err)
		if err != nil && !strings.Contains(err.Error(), tc.reason) {
			t.Errorf("%v: %v, want %q", tc.equations, err, tc.reason)
		}
		if err != nil && strings.Contains(err.Error(), "solveP") || got != nil {
			t.Errorf("%v: %v %v", tc.equations, got, err)
		}
	}
	// Why exp(x) = y, x + y = 1 is declined: x = 0, y = 1 is not its only complex solution.
	z := complex(1.85, 4.87) // near 1 - W_{-1}(e), with W_{-1} a branch of the Lambert function
	for k := 0; k < 50; k++ {
		z -= (cmplx.Exp(z) + z - 1) / (cmplx.Exp(z) + 1)
	}
	if r := cmplx.Exp(z) + z - 1; cmplx.Abs(r) > 1e-13 || cmplx.Abs(z) < 1 {
		t.Errorf("expected a second solution of exp(x) + x = 1 away from 0, got %v with residual %v", z, r)
	}
	// Division by zero is a mistake in the input.
	_, err := SolveSystemStrings([]string{"1/0 + x = 1", "y = 1"}, []string{"x", "y"})
	exTestInputError(t, "division by zero", err)
}

// The work limits end a system that is out of reach.
func TestSolveSystemWorkLimit(t *testing.T) {
	if testing.Short() {
		t.Skip("runs into the work limit")
	}
	_, err := SolveSystemStrings([]string{"(sqrt(x)+sqrt(y)-sqrt(z)-2)*(sqrt(y)+1) = 0"}, []string{"x", "y", "z"})
	exTestDeclined(t, "three square roots", err)
}
