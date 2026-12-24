package polynomial

import (
	"math/cmplx"
	"regexp"
	"slices"
	"strings"
	"testing"
)

// y'(t) was read as y' times t: the primes became diff(y(t), t), and the "(t)" left behind an
// implicit factor. So y'(t) = y(t) was solved as t*y' = y, with the answer t*C1, and the check by
// substitution passed because it used the same reading. The residuals here are therefore written by
// hand: y0, y1, ... stand for the solution and its derivatives.

var dsNotationAtom = regexp.MustCompile(`\b([a-z])([0-9])\b`)

// checkDSolveNotation substitutes the solutions, by function name, in the residual.
func checkDSolveNotation(t *testing.T, label, residual string, solutions map[string]string) {
	t.Helper()
	text := dsNotationAtom.ReplaceAllStringFunc(residual, func(atom string) string {
		d, ok := solutions[atom[:1]]
		if !ok {
			t.Fatalf("%s: no solution for %s", label, atom)
		}
		for range atom[1] - '0' {
			var err error
			if d, err = DiffExprString(d, "t"); err != nil {
				t.Fatalf("%s: %v", label, err)
			}
		}
		return "(" + d + ")"
	})
	for _, at := range []complex128{0.37, 1.43, 2.61} {
		point := map[string]complex128{"t": at, "a": 0.7, "b": 1.9, "C1": 1.3, "C2": 0.6, "C3": -0.8}
		value, ok := dsolveNumericValue(text, "t", point)
		if !ok || cmplx.Abs(value) > 1e-9 {
			t.Errorf("%s: the residual %s of %v is %v (%v) at t = %v", label, residual, solutions, value, ok, at)
		}
	}
}

func readDSolveConditions(t *testing.T, texts []string) []ODECondition {
	t.Helper()
	var out []ODECondition
	for _, text := range texts {
		c, err := ParseODEConditionString(text, "y")
		if err != nil {
			t.Fatal(err)
		}
		out = append(out, c)
	}
	return out
}

func TestDSolveArgumentNotation(t *testing.T) {
	for _, tc := range []struct {
		plain      string
		written    []string // the same equation
		residual   string
		conditions []string
		constants  int
	}{
		{"y' = y", []string{"y'(t) = y(t)", "y'(t) = y", "y' = y(t)", "y' (t) = y (t)", "y'( t )=y( t )", "y'((t)) = y((t))",
			"y'(t) - y(t)", "diff(y(t), t) = y", "diff(y, t) = y(t)"}, "y1 - y0", nil, 1},
		{"y' = -2*y", []string{"y'(t) = -2*y(t)", "y'(t) + 2*y = 0"}, "y1 + 2*y0", []string{"y(0) = 1"}, 0},
		{"2*y' = 3*y", []string{"2*y'(t) = 3*y(t)", "2 y'(t) = 3 y(t)"}, "2*y1 - 3*y0", nil, 1},
		{"y' + a*y = b", []string{"y'(t) + a*y(t) = b"}, "y1 + a*y0 - b", nil, 1},
		// A factor t that is written stays a factor.
		{"t*y' = y", []string{"t*y'(t) = y(t)", "t y'(t) = y(t)", "y'(t)*t = y", "y'(t) t = y"}, "t*y1 - y0", nil, 1},
		{"y'*(t + 1) = y", []string{"y'(t)*(t + 1) = y(t)", "(t + 1)*y'(t) = y", "y'(t)(t + 1) = y(t)"}, "(t + 1)*y1 - y0", nil, 1},
		{"y'' + y = 0", []string{"y''(t) + y(t) = 0", "y''(t) + y = 0", "y'' + y(t) = 0", "diff(y(t), t, 2) + y = 0"}, "y2 + y0", nil, 2},
		{"y'' + y = 0", []string{"y''(t) + y(t) = 0", "y'' + y(t) = 0"}, "y2 + y0", []string{"y(0) = 1", "y'(0) = 2"}, 0},
		{"y'' + y' = 0", []string{"y''(t) + y'(t) = 0", "diff(y(t), t, 2) + y'(t) = 0", "y'' + y'(t) = 0", "y''(t) + y' = 0"}, "y2 + y1", nil, 2},
		{"y'' + 3*y' + 2*y = exp(t)", []string{"y''(t) + 3*y'(t) + 2*y(t) = exp(t)", "y''(t) + 3*y' + 2*y(t) = exp(t)"}, "y2 + 3*y1 + 2*y0 - exp(t)", nil, 2},
		{"y''' + y' = sin(t)", []string{"y'''(t) + y'(t) = sin(t)", "y'''(t) + y' = sin(t)"}, "y3 + y1 - sin(t)", nil, 3},
		{"t^2*y'' - 5*t*y' + 9*y = 0", []string{"t^2*y''(t) - 5*t*y'(t) + 9*y(t) = 0"}, "t^2*y2 - 5*t*y1 + 9*y0", nil, 2},
		{"y' = t*y^2", []string{"y'(t) = t*y(t)^2", "y'(t) = t*y^2"}, "y1 - t*y0^2", nil, 1},
		{"y*y' = t", []string{"y(t)*y'(t) = t", "y'(t)y(t) = t"}, "y0*y1 - t", nil, 1},
		{"y' + y/t = y^2", []string{"y'(t) + y(t)/t = y(t)^2"}, "y1 + y0/t - y0^2", nil, 1},
	} {
		conditions := readDSolveConditions(t, tc.conditions)
		plain, err := DSolveExplicitString(tc.plain, "y", "t", conditions)
		if err != nil {
			t.Errorf("%s: %v", tc.plain, err)
			continue
		}
		for _, equation := range append([]string{tc.plain}, tc.written...) {
			got, err := DSolveExplicitString(equation, "y", "t", conditions)
			if err != nil {
				t.Errorf("%s: %v", equation, err)
				continue
			}
			if !slices.Equal(got.Solutions, plain.Solutions) || got.Type != plain.Type || got.Order != plain.Order || len(got.Constants) != tc.constants {
				t.Errorf("%s: %+v; %s gives %+v, and %d constants are wanted", equation, got, tc.plain, plain, tc.constants)
			}
			for _, solution := range append(slices.Clone(got.Solutions), got.Singular...) {
				checkDSolveNotation(t, equation, tc.residual, map[string]string{"y": solution})
				for _, c := range conditions {
					d := solution
					for range c.Order {
						if d, err = DiffExprString(d, "t"); err != nil {
							t.Fatal(err)
						}
					}
					value, ok := dsolveNumericValue("("+d+")-("+c.Value+")", "t", map[string]complex128{"t": 0})
					if !ok || cmplx.Abs(value) > 1e-9 {
						t.Errorf("%s: %s misses the condition %+v by %v", equation, solution, c, value)
					}
				}
			}
		}
	}
}

// A right-hand side by cases, substituted on each interval.
func TestDSolveArgumentNotationCases(t *testing.T) {
	const cases = "piecewise(1, t < 1, exp(1-t))"
	for _, equation := range []string{"y' + y = piecewise(1, t < 1, 0)", "y'(t) + y(t) = piecewise(1, t < 1, 0)"} {
		got, err := DSolveExplicitString(equation, "y", "t", nil)
		if err != nil || len(got.Solutions) != 1 || strings.Count(got.Solutions[0], cases) != 1 {
			t.Errorf("%s: %+v, %v; want a term %s", equation, got, err, cases)
			continue
		}
		for residual, value := range map[string]string{"y1 + y0 - 1": "1", "y1 + y0": "exp(1-t)"} {
			checkDSolveNotation(t, equation, residual, map[string]string{"y": strings.Replace(got.Solutions[0], cases, value, 1)})
		}
	}
}

func TestDSolveArgumentNotationSystems(t *testing.T) {
	for _, tc := range []struct {
		plain      []string
		written    [][]string
		residuals  []string
		conditions []string
	}{
		{[]string{"x' = y", "y' = -x"}, [][]string{{"x'(t) = y(t)", "y'(t) = -x(t)"}, {"x' = y(t)", "y'(t) = -x"}, {"x'(t) = y", "diff(y(t), t) = -x(t)"}},
			[]string{"x1 - y0", "y1 + x0"}, nil},
		{[]string{"x' = 3*x - 4*y", "y' = x - y"}, [][]string{{"x'(t) = 3*x(t) - 4*y(t)", "y'(t) = x(t) - y(t)"}},
			[]string{"x1 - 3*x0 + 4*y0", "y1 - x0 + y0"}, []string{"x(0) = 1", "y(0) = 0"}},
		{[]string{"x' = y + t", "y' = x + exp(t)"}, [][]string{{"x'(t) = y(t) + t", "y'(t) = x(t) + exp(t)"}},
			[]string{"x1 - y0 - t", "y1 - x0 - exp(t)"}, nil},
		{[]string{"x' = a*y", "y' = -a*x"}, [][]string{{"x'(t) = a*y(t)", "y'(t) = -a*x(t)"}},
			[]string{"x1 - a*y0", "y1 + a*x0"}, nil},
	} {
		names := []string{"x", "y"}
		plain, err := DSolveLinearSystemString(tc.plain, names, "t", tc.conditions)
		if err != nil {
			t.Errorf("%v: %v", tc.plain, err)
			continue
		}
		for _, equations := range append([][]string{tc.plain}, tc.written...) {
			label := strings.Join(equations, "; ")
			got, err := DSolveLinearSystemString(equations, names, "t", tc.conditions)
			if err != nil {
				t.Errorf("%s: %v", label, err)
				continue
			}
			if !slices.Equal(got.Solutions, plain.Solutions) || len(got.Constants) != 2-len(tc.conditions) {
				t.Errorf("%s: %+v; without arguments %+v", label, got, plain)
			}
			for _, residual := range tc.residuals {
				checkDSolveNotation(t, label, residual, map[string]string{"x": got.Solutions[0], "y": got.Solutions[1]})
			}
		}
	}
}

// An unknown function at anything but the variable is declined, by every reader. y' = y'(0) gave
// y = C1, and the report of dsolve took y(0) for a known constant.
func TestDSolveDeclinesOtherArguments(t *testing.T) {
	for _, tc := range []struct{ equation, at string }{
		{"y' = y(0)", "at 0"},
		{"y'(t) = y(t - 1)", "at t-1"},
		{"y' = y(2*t)", "at 2*t"},
		{"y'(0) = y", "at 0"},
		{"y' = y'(0)", "at 0"},
		{"y'(t - 1) = y(t)", "at t-1"},
		{"y' (t + 1) = y", "at t+1"},
		{"y''(t) + y'(t/2) = 0", "at t/2"},
		{"y'(s) = y(s)", "at s"},
		{"y' = t*exp(y(0))", "at 0"},
		{"y' = y + diff(y(0), t)", "at 0"},
		{"y' = y(y(t))", "at y(t)"},
		{"y'(y'(t)) = t", "at diff(y(t), t)"},
		{"y' = piecewise(y(0), t < 1, 0)", "at 0"},
		{"y'(t, 1) = y", "at t, 1"},
		{"y'() = y", ""},
	} {
		want := "y is evaluated at something other than t"
		if tc.at != "" {
			want += ": " + tc.at
		}
		if err := CheckODEString(tc.equation, "y", "t"); err != nil {
			t.Errorf("%s: CheckODEString gives the input error %v", tc.equation, err)
		}
		got, err := DSolveExplicitString(tc.equation, "y", "t", nil)
		if err == nil || !strings.Contains(err.Error(), want) {
			t.Errorf("%s: %+v, %v; want the reason %q", tc.equation, got, err, want)
		}
		if got, err := DSolveWithKnownSolutionString(tc.equation, "y", "t", "t", nil); err == nil || !strings.Contains(err.Error(), want) {
			t.Errorf("%s with a known solution: %+v, %v", tc.equation, got, err)
		}
		for _, solve := range []func(string) (string, error){
			func(ode string) (string, error) { return DSolveString(ode, "y", "t") },
			func(ode string) (string, error) { return ODEClassifyString(ode, "y", "t") },
		} {
			report, err := solve(tc.equation)
			fields := dsolveReportFields(report)
			if err != nil || fields["type"] != "unsupported" || fields["solution"] != "unsupported" || !strings.Contains(report, want) {
				t.Errorf("%s: report %s, %v", tc.equation, report, err)
			}
		}
		if got, err := DSolveLinearSystemString([]string{"x' = y", tc.equation}, []string{"x", "y"}, "t", nil); err == nil ||
			!strings.Contains(err.Error(), "equation 2: "+want) {
			t.Errorf("%s in a system: %+v, %v", tc.equation, got, err)
		}
	}
	// A parenthesis that does not close is still an input error.
	if err := CheckODEString("y'(t = y", "y", "t"); err == nil {
		t.Error("y'(t = y was read")
	}
}

// The report of the REPL command reads the same notations, also with the function given as y(t).
func TestDSolveReportArgumentNotation(t *testing.T) {
	for plain, written := range map[string]string{
		"y' = y":               "y'(t) = y(t)",
		"y'' + y = 0":          "y''(t) + y(t) = 0",
		"y''' - y' = exp(2*t)": "y'''(t) - y'(t) = exp(2*t)",
		"y'' - 3*y' + 2*y - 1": "y''(t) - 3*y'(t) + 2*y(t) - 1",
	} {
		for _, solve := range []func(ode, y string) (string, error){
			func(ode, y string) (string, error) { return DSolveString(ode, y, "t") },
			func(ode, y string) (string, error) { return ODEClassifyString(ode, y, "t") },
		} {
			want, err := solve(plain, "y")
			if err != nil {
				t.Fatal(err)
			}
			for _, y := range []string{"y", "y(t)"} {
				if got, err := solve(written, y); err != nil || got != want {
					t.Errorf("%s for %s: %s, %v; want %s", written, y, got, err, want)
				}
			}
		}
	}
}
