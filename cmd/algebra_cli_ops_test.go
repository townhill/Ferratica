package cmd

import (
	"encoding/json"
	"math/big"
	"math/cmplx"
	"strings"
	"testing"
)

// Tests of ztrans, dsolve and the factorint of large integers, in the style of
// algebra_cli_test.go: the program is run as a client runs it, and every result is checked
// against something computed another way.

// algebraAgreesAt is algebraAgrees at the given points.
func algebraAgreesAt(t *testing.T, got, want string, points []map[string]complex128) {
	t.Helper()
	for _, p := range points {
		g, w := algebraValue(t, got, p), algebraValue(t, want, p)
		if cmplx.Abs(g-w) > 1e-9*(1+cmplx.Abs(w)) {
			t.Errorf("%q = %v but %q = %v at %v", got, g, want, w, p)
		}
	}
}

// requireUnsupported runs a command that must decline: status "unsupported", a one-line reason,
// an empty result and exit status 0.
func requireUnsupported(t *testing.T, args ...string) algebraOutput {
	t.Helper()
	run := runAlgebraJSON(t, append(args, "--output", "json")...)
	if run.err != nil || run.obj.Status != "unsupported" || run.obj.Error == "" || run.obj.Result != "" ||
		strings.Contains(run.obj.Error, "\n") {
		t.Errorf("%v: want status unsupported with a reason and exit 0, got %s (%v)", args, run.raw, run.err)
	}
	return run.obj
}

func requireInputError(t *testing.T, args ...string) {
	t.Helper()
	run := runAlgebraJSON(t, append(args, "--output", "json")...)
	if run.err == nil || run.obj.Status != "error" || run.obj.Error == "" || strings.Contains(run.obj.Error, "\n") {
		t.Errorf("%v: want status error and an error return, got %s (%v)", args, run.raw, run.err)
	}
	if strings.Contains(run.raw, "Usage:") {
		t.Errorf("%v: usage text on stdout", args)
	}
}

// The transform pairs of the task, each against its textbook closed form.
func TestAlgebraCLIZTransformClosedForms(t *testing.T) {
	points := []map[string]complex128{
		{"z": 2.5, "a": 0.61, "b": -0.47, "c": 1.3},
		{"z": 3.7, "a": 1.9, "b": 0.33, "c": -0.4},
		{"z": complex(-2.2, 3.1), "a": -0.8, "b": 1.1, "c": 0.7},
	}
	for _, tc := range []struct{ f, want string }{
		{"n", "z/(z-1)^2"}, // the casbench case
		{"1", "z/(z-1)"},
		{"c", "c*z/(z-1)"},
		{"n^2", "z*(z+1)/(z-1)^3"},
		{"n^3", "z*(z^2+4*z+1)/(z-1)^4"},
		{"a^n", "z/(z-a)"},
		{"n*a^n", "a*z/(z-a)^2"},
		{"n^2*a^n", "a*z*(z+a)/(z-a)^3"},
		{"sin(b*n)", "z*sin(b)/(z^2-2*z*cos(b)+1)"},
		{"cos(b*n)", "z*(z-cos(b))/(z^2-2*z*cos(b)+1)"},
		{"a^n*sin(b*n)", "a*z*sin(b)/(z^2-2*a*z*cos(b)+a^2)"},
		{"a^n*cos(b*n)", "z*(z-a*cos(b))/(z^2-2*a*z*cos(b)+a^2)"},
		{"3*n^2 - 2*a^n + c*cos(b*n)", "3*z*(z+1)/(z-1)^3 - 2*z/(z-a) + c*z*(z-cos(b))/(z^2-2*z*cos(b)+1)"},
		{"exp(-a*n)", "z/(z-exp(-a))"},
		{"2^(n+1)", "2*z/(z-2)"},
		{"1/3^n", "z/(z-1/3)"},
	} {
		got := runAlgebraOK(t, "ztrans", tc.f, "n", "z", "--output", "json")
		if strings.Contains(got.Result, "ztrans") || strings.Contains(got.Result, "sum(") {
			t.Errorf("ztrans %q: unevaluated result %s", tc.f, got.Result)
		}
		algebraAgreesAt(t, got.Result, tc.want, points)
	}
}

// Every supported shape against the definition itself: the partial sums of f(n) * z^(-n), at
// points outside the largest pole.
func TestAlgebraCLIZTransformAgainstSeries(t *testing.T) {
	params := map[string]complex128{"a": 0.61, "b": -0.47, "c": 1.3}
	for _, f := range []string{
		"n", "n^4", "(n+1)^2", "7", "2^n", "n^3*2^n", "a^n", "n^2*a^n/5",
		"sin(b*n)", "cos(b*n)", "n*sin(3*n)", "n^2*cos(b*n)", "2^n*cos(n/2)",
		"sin(n)^2", "sin(n)*cos(2*n)", "cos(n)^3", "sin(2*n+1)", "cos(b*n-c)",
		"exp(-2*n)*n", "cosh(n/3)", "sinh(n/2+1)", "(n+1)^2/3^n", "n^2*2^n*cos(b*n+1)",
		"a*n^2 + b*n + c", "3*n + 2 - 2^n/3", "(2^n + 3^n)^2/100^n", "n*(n-1)*(n-2)/6",
		"2^(3*n-1)/9^n", "exp(a*n+b)", "(-1)^n*n",
	} {
		got := runAlgebraOK(t, "ztrans", f, "n", "z", "--output", "json")
		for _, z := range []complex128{12.5, complex(-9.3, 7.1)} {
			point := map[string]complex128{"z": z}
			for name, v := range params {
				point[name] = v
			}
			want, zPower := complex128(0), complex128(1)
			for n := 0; n < 400; n++ {
				point["n"] = complex(float64(n), 0)
				term := algebraValue(t, f, point) * zPower
				want += term
				zPower /= z
				if n > 20 && cmplx.Abs(term) < 1e-18*cmplx.Abs(want) {
					break
				}
			}
			delete(point, "n")
			if g := algebraValue(t, got.Result, point); cmplx.Abs(g-want) > 1e-9*(1+cmplx.Abs(want)) {
				t.Errorf("ztrans %q = %s is %v at z = %v, but the series sums to %v", f, got.Result, g, z, want)
			}
		}
	}
}

func TestAlgebraCLIZTransformDeclinesAndErrors(t *testing.T) {
	for _, f := range []string{"1/n", "sqrt(n)", "f(n)", "n^n", "sin(n^2)", "log(n+1)", "1/(n+1)", "n^(1/2)*2^n", "a^(n^2)", "tan(n)"} {
		requireUnsupported(t, "ztrans", f, "n", "z")
	}
	requireInputError(t, "ztrans", "(n+", "n", "z")
	requireInputError(t, "ztrans", "n", "n", "n")
	requireInputError(t, "ztrans", "z*n", "n", "z")
	requireInputError(t, "ztrans", "n", "2*n", "z")
	requireInputError(t, "ztrans", "n", "n")

	got := runAlgebraOK(t, "ztrans", "--output", "json", "--", "-n", "n", "z")
	algebraAgreesAt(t, got.Result, "-z/(z-1)^2", []map[string]complex128{{"z": 2.5}, {"z": 3.7}})
	if got := runAlgebraOK(t, "ztrans", "n - n", "n", "z", "--output", "json"); got.Result != "0" {
		t.Errorf("ztrans of 0: %s", got.Result)
	}
}

// iztrans, checked through the other direction: ztrans of each answer must give the transform back,
// at points outside the largest pole. (The root-sum answers of degree >= 3 factors are not in the
// forward class; polynomial/z_transform_inverse_test.go checks those against the inversion
// integral.)
func TestAlgebraCLIInverseZTransform(t *testing.T) {
	points := []map[string]complex128{
		{"z": 5.5, "a": 0.61, "b": -0.47},
		{"z": complex(-4.2, 3.1), "a": 1.3, "b": 0.33},
	}
	for _, tc := range []struct{ f, want string }{
		{"z/(z-2)", "2^n"},
		{"z/(z-a)", "a^n"},
		{"z*(z+1)/(z-1)^3", "n^2"}, // Debnath Example 12.5.6
		{"(3*z^2-z)/((z-1)*(z-2)^2)", "2+(5/2*n-2)*2^n"},
		{"1", "kroneckerdelta(n)"},
		{"1/(z-1)", "1-kroneckerdelta(n)"},
		{"1/z^3", "kroneckerdelta(n-3)"},
		{"z*sin(b)/(z^2-2*z*cos(b)+1)", "sin(b*n)"},
		{"z/(z^2+1)", "sin(pi/2*n)"},
		{"(z^2+z)/(z^2+2*z+3)", "sqrt(3)^n*cos(acos(-1/3*sqrt(3))*n)"},
		{"z/(z^2-z-1)", ""},
		{"z/((z-a)*(z-b))", ""},
	} {
		got := runAlgebraOK(t, "iztrans", tc.f, "z", "n", "--output", "json")
		if tc.want != "" && got.Result != tc.want {
			t.Errorf("iztrans %q = %q, want %q", tc.f, got.Result, tc.want)
		}
		back := runAlgebraOK(t, "ztrans", got.Result, "n", "z", "--output", "json")
		algebraAgreesAt(t, back.Result, tc.f, points)
	}
	got := runAlgebraOK(t, "iztrans", "z/(z^3-z-1)", "z", "n", "--output", "json")
	if !strings.HasPrefix(got.Result, "Σ_{r: r^3-r-1 = 0}") {
		t.Errorf("iztrans of an irreducible cubic: %s", got.Result)
	}
	if got := runAlgebraOK(t, "iztrans", "w/(w-3)", "w", "k", "--output", "json"); got.Result != "3^k" {
		t.Errorf("iztrans in w and k: %s", got.Result)
	}
}

func TestAlgebraCLIInverseZTransformDeclinesAndErrors(t *testing.T) {
	for _, f := range []string{"z^2/(z-1)", "z^3/(z-1)^2", "exp(1/z)", "(1+1/z)^m", "sqrt(z)", "z/(z-sin(pi))^2"} {
		requireUnsupported(t, "iztrans", f, "z", "n")
	}
	requireInputError(t, "iztrans", "(z+", "z", "n")
	requireInputError(t, "iztrans", "z/(z-1)", "z", "z")
	requireInputError(t, "iztrans", "z/(z-n)", "z", "n")
	requireInputError(t, "iztrans", "z/(z-1)", "2*z", "n")
	requireInputError(t, "iztrans", "z/(z-1)", "z")
}

func TestAlgebraCLIDSolveInitialValueProblems(t *testing.T) {
	points := []map[string]complex128{
		{"t": 0.37, "x": 0.37, "a": 0.61, "b": -0.47},
		{"t": 1.13, "x": 1.13, "a": 1.9, "b": 0.33},
		{"t": 2.4, "x": 0.8, "a": -0.8, "b": 1.1},
	}
	for _, tc := range []struct {
		ode, variable string
		ic            []string
		want, family  string
	}{
		// the casbench case
		{"y' = -2*y", "t", []string{"y(0) = 1"}, "exp(-2*t)", "first_order_linear"},
		{"y' + y/x = x^2", "x", []string{"y(1) = 2"}, "x^3/4 + 7/(4*x)", "first_order_linear"},
		{"y' = cos(x)*y", "x", []string{"y(0) = 2"}, "2*exp(sin(x))", "first_order_linear"},
		{"diff(y(x), x) + y(x) = x", "x", []string{"y(0) = 1"}, "x - 1 + 2*exp(-x)", "first_order_linear"},
		{"y' = a*y", "t", []string{"y(0) = b"}, "b*exp(a*t)", "first_order_linear"},
		{"y' = x*y^2", "x", []string{"y(0) = 1"}, "1/(1 - x^2/2)", "separable_first_order"},
		{"y' = y^2 + 1", "x", []string{"y(0) = 0"}, "tan(x)", "separable_first_order"},
		{"y' = exp(-y)", "x", []string{"y(0) = 0"}, "log(x + 1)", "separable_first_order"},
		// The condition picks the branch of y^2 = x^2 + 4.
		{"y' = x/y", "x", []string{"y(0) = -2"}, "-sqrt(x^2 + 4)", "separable_first_order"},
		{"y' = x/y", "x", []string{"y(0) = 2"}, "sqrt(x^2 + 4)", "separable_first_order"},
		{"y' = y*(1-y)", "x", []string{"y(0) = 1/2"}, "1/(1 + exp(-x))", "bernoulli_first_order"},
		{"y'' + y = 0", "t", []string{"y(0) = 1", "y'(0) = 0"}, "cos(t)", "constant_coefficient_linear"},
		{"y'' + 3*y' + 2*y = exp(t)", "t", []string{"y(0) = 0", "y'(0) = 0"},
			"exp(t)/6 - exp(-t)/2 + exp(-2*t)/3", "constant_coefficient_linear"},
		{"y'' + 2*y' + y = 0", "x", []string{"y(0) = a", "y'(0) = b"}, "(a + (a+b)*x)*exp(-x)", "constant_coefficient_linear"},
		{"y'' - 4*y = x", "x", []string{"y(0) = 1", "y'(0) = 0"}, "(9/16)*exp(2*x) + (7/16)*exp(-2*x) - x/4", "constant_coefficient_linear"},
		// Boundary values work the same way.
		{"y'' = 0", "x", []string{"y(0) = 1", "y(1) = 3"}, "2*x + 1", "constant_coefficient_linear"},
	} {
		args := []string{"dsolve", tc.ode, "y", tc.variable, "--output", "json"}
		for _, c := range tc.ic {
			args = append(args, "--ic", c)
		}
		run := runAlgebraJSON(t, args...)
		if run.err != nil || run.obj.Status != "ok" {
			t.Errorf("%v: status %q, error %q, %v", args, run.obj.Status, run.obj.Error, run.err)
			continue
		}
		got := run.obj
		if strings.Contains(got.Result, "=") || strings.Contains(got.Result, "y") {
			t.Errorf("%v: the result is not an expression in %s alone: %s", args, tc.variable, got.Result)
		}
		if got.Family != tc.family || len(got.Solutions) != 1 || got.Solutions[0] != got.Result {
			t.Errorf("%v: family %q, solutions %q, result %q", args, got.Family, got.Solutions, got.Result)
		}
		if got.Constants == nil || len(got.Constants) != 0 {
			t.Errorf("%v: constants = %v, want an empty list", args, got.Constants)
		}
		algebraAgreesAt(t, got.Result, tc.want, points)
	}
}

func TestAlgebraCLIDSolveGeneralSolution(t *testing.T) {
	points := []map[string]complex128{
		{"t": 0.37, "x": 0.37, "C1": 0.9, "C2": -1.4},
		{"t": 1.13, "x": 2.2, "C1": -0.3, "C2": 0.75},
	}
	// The arbitrary constants are named, and the general solution equals the expected one with
	// the same constants (the solver's normalisation: C1 multiplies the first basis function).
	for _, tc := range []struct {
		ode, variable, want string
		constants           []string
	}{
		{"y' = -2*y", "t", "C1*exp(-2*t)", []string{"C1"}},
		{"y'' + y = 0", "t", "C1*cos(t) + C2*sin(t)", []string{"C1", "C2"}},
		{"y'' = 0", "x", "C1 + C2*x", []string{"C1", "C2"}},
		{"y'' - y = 0", "x", "C1*exp(x) + C2*exp(-x)", []string{"C1", "C2"}},
		{"y' = y^2 + 1", "x", "tan(x + C1)", []string{"C1"}},
	} {
		got := runAlgebraOK(t, "dsolve", tc.ode, "y", tc.variable, "--output", "json")
		if strings.Join(got.Constants, ",") != strings.Join(tc.constants, ",") {
			t.Errorf("dsolve %q: constants %v, want %v", tc.ode, got.Constants, tc.constants)
		}
		algebraAgreesAt(t, got.Result, tc.want, points)
	}
	// y'' + y = 0 is printed in sin and cos, not in tan(t/2), which has poles the solution lacks.
	if got := runAlgebraOK(t, "dsolve", "y'' + y = 0", "y", "t", "--output", "json"); strings.Contains(got.Result, "tan") {
		t.Errorf("y'' + y = 0: %s", got.Result)
	}

	// Two branches: both are listed, and the result is the list.
	got := runAlgebraOK(t, "dsolve", "y' = x/y", "y", "x", "--output", "json")
	if len(got.Solutions) != 2 || got.Result != "["+strings.Join(got.Solutions, ", ")+"]" ||
		strings.Join(got.Constants, ",") != "C1" {
		t.Fatalf("y' = x/y: %+v", got)
	}
	for _, s := range got.Solutions {
		// y*y' = x for each branch: y^2 - x^2 is constant.
		at := func(x complex128) complex128 {
			v := algebraValue(t, s, map[string]complex128{"x": x, "C1": 0.9})
			return v*v - x*x
		}
		if d := at(0.4) - at(1.7); cmplx.Abs(d) > 1e-9 {
			t.Errorf("y' = x/y: the branch %s does not keep y^2 - x^2 constant (%v)", s, d)
		}
	}
}

// runAlgebraText runs the program with text output and returns what it printed on stdout.
func runAlgebraText(t *testing.T, args ...string) (string, error) {
	t.Helper()
	resetCommandFlags()
	t.Cleanup(func() { rootCmd.SetArgs(nil); resetCommandFlags() })
	rootCmd.SetArgs(args)
	var runErr error
	out := captureStdoutRepl(t, func() { runErr = rootCmd.Execute() })
	return out, runErr
}

// TestAlgebraCLIDSolveTextOutput: text output prints each solution as the equation y(t) = ..., one line
// per branch, in the names of the command line (Ferratica-w7ilj); --output json keeps the bare
// right-hand side in "result".
func TestAlgebraCLIDSolveTextOutput(t *testing.T) {
	out, err := runAlgebraText(t, "dsolve", "diff(y(x),x)=x", "y", "x")
	if err != nil || out != "y(x) = C1 + (1/2)*x^2\n" {
		t.Fatalf("dsolve diff(y(x),x)=x: output %q (%v), want %q", out, err, "y(x) = C1 + (1/2)*x^2\n")
	}

	points := []map[string]complex128{{"t": 0.37, "s": 0.37, "x": 0.37, "C1": 0.9}, {"t": 1.13, "s": 1.13, "x": 2.2, "C1": -0.3}}
	for _, tc := range []struct {
		args          []string
		lhs, solution string
	}{
		{[]string{"dsolve", "y' = -2*y", "y", "t", "--ic", "y(0) = 1"}, "y(t) = ", "exp(-2*t)"},
		{[]string{"dsolve", "u' = u", "u", "s"}, "u(s) = ", "C1*exp(s)"},
		{[]string{"dsolve", "diff(f(x), x, 2) + f(x) = 0", "f", "x", "--ic", "f(0) = 1", "--ic", "f'(0) = 0"}, "f(x) = ", "cos(x)"},
		{[]string{"dsolve", "--", "-y' = 2*y", "y", "t", "--ic", "y(0) = 1"}, "y(t) = ", "exp(-2*t)"},
	} {
		out, err := runAlgebraText(t, tc.args...)
		line := strings.TrimSuffix(out, "\n")
		if err != nil || strings.Contains(line, "\n") || !strings.HasPrefix(line, tc.lhs) {
			t.Errorf("%q: output %q (%v), want one line starting %q", tc.args, out, err, tc.lhs)
			continue
		}
		algebraAgreesAt(t, strings.TrimPrefix(line, tc.lhs), tc.solution, points)
	}

	// Two branches: one equation per line, in the order of "solutions".
	out, err = runAlgebraText(t, "dsolve", "y' = x/y", "y", "x")
	got := runAlgebraOK(t, "dsolve", "y' = x/y", "y", "x", "--output", "json")
	want := "y(x) = " + strings.Join(got.Solutions, "\ny(x) = ") + "\n"
	if err != nil || len(got.Solutions) != 2 || out != want {
		t.Errorf("y' = x/y: output %q (%v), want %q", out, err, want)
	}
	if strings.Contains(got.Result, "y(x)") {
		t.Errorf("y' = x/y: the JSON result carries the left-hand side: %q", got.Result)
	}

	// A declined equation prints the reason, not an equation.
	if out, err = runAlgebraText(t, "dsolve", "y' = sin(x*y)", "y", "x"); err != nil || !strings.HasPrefix(out, "unsupported: ") {
		t.Errorf("y' = sin(x*y): output %q (%v), want the unsupported line", out, err)
	}
}

// TestAlgebraCLIDSolveHigherOrder: constant-coefficient linear equations of any order. The JSON
// keeps "family" and gains the integer "order"; "constants" lists what is left after --ic.
func TestAlgebraCLIDSolveHigherOrder(t *testing.T) {
	for _, tc := range []struct {
		args      []string
		result    string
		order     int
		constants string
	}{
		{[]string{"12*y''' - 5*y'' - 6*y' - y = 0"}, "C1*exp(t) + C2*exp(-1/4*t) + C3*exp(-1/3*t)", 3, "C1,C2,C3"},
		{[]string{"y'''' - 2*y'' + y = 0"}, "C1*exp(t) + C2*t*exp(t) + C3*exp(-t) + C4*t*exp(-t)", 4, "C1,C2,C3,C4"},
		{[]string{"y''' + y' = sin(t)"}, "C1 + C2*cos(t) + C3*sin(t) - 1/2*t*sin(t)", 3, "C1,C2,C3"},
		{[]string{"y''' + y' = 0", "--ic", "y(0) = 1", "--ic", "y'(0) = 2", "--ic", "y''(0) = 3"}, "4 - 3*cos(t) + 2*sin(t)", 3, ""},
		{[]string{"y''' + y' = 0", "--ic", "y(0) = 1", "--ic", "y'(0) = 2"}, "C2*(-1 + cos(t)) + 1 + 2*sin(t)", 3, "C2"},
		{[]string{"y'''' - y = 0", "--ic", "y(0) = 1", "--ic", "y'(0) = 0", "--ic", "y''(0) = 0", "--ic", "y'''(0) = 0"}, "1/2*cos(t) + 1/4*exp(t) + 1/4*exp(-t)", 4, ""},
		// Orders one and two carry the field as well.
		{[]string{"16*y'' + 8*y' + 145*y = 0"}, "C1*(exp(-1/4*t)*cos(3*t)) + C2*(exp(-1/4*t)*sin(3*t))", 2, "C1,C2"},
	} {
		args := append(append([]string{"dsolve", tc.args[0], "y", "t"}, tc.args[1:]...), "--output", "json")
		got := runAlgebraOK(t, args...)
		if got.Result != tc.result || got.Family != "constant_coefficient_linear" || got.Order == nil || *got.Order != tc.order ||
			strings.Join(got.Constants, ",") != tc.constants || len(got.Solutions) != 1 {
			t.Errorf("%v: %+v, want %q of order %d with constants %q", tc.args, got, tc.result, tc.order, tc.constants)
		}
	}
	// Declined, with the reason: an irreducible quintic, inconsistent conditions, a condition
	// at a pole of the forcing function, a parameter that changes the root structure.
	for _, tc := range []struct {
		args   []string
		reason string
	}{
		{[]string{"y''''' - y' - y = 0"}, "r^5 - r - 1"},
		{[]string{"y''' + y' = 0", "--ic", "y(0) = 1", "--ic", "y'(0) = 2", "--ic", "y''(0) = 3", "--ic", "y'''(0) = 5"}, "inconsistent"},
		{[]string{"y'' + y = sec(t)", "--ic", "y(pi/2) = 1"}, "not defined at t = pi/2"},
		{[]string{"y''' - a^3*y = 0"}, "parameters"},
		{[]string{"t*y''' + y = 0"}, "variable-coefficient"},
	} {
		got := requireUnsupported(t, append([]string{"dsolve", tc.args[0], "y", "t"}, tc.args[1:]...)...)
		if !strings.Contains(got.Error, tc.reason) {
			t.Errorf("%v: reason %q, want it to mention %q", tc.args, got.Error, tc.reason)
		}
	}
	requireInputError(t, "dsolve", "y''' + y' = 0", "y", "t", "--ic", "y(0 = 1")
	requireInputError(t, "dsolve", "y''' + y' = 0", "y", "t", "--ic", "y''(0)")
}

// TestAlgebraCLIDSolveBernoulliSingular: y = 0 solves every Bernoulli equation with a positive
// exponent and is in no member of the family, so it is reported next to it; the division by the
// coefficient of y' is reported as a condition.
func TestAlgebraCLIDSolveBernoulliSingular(t *testing.T) {
	got := runAlgebraOK(t, "dsolve", "t*y' + y = t^2*y^2", "y", "t", "--output", "json")
	if got.Result != "1/(t*C1 - t^2)" || got.Family != "bernoulli_first_order" || got.Order == nil || *got.Order != 1 ||
		strings.Join(got.Singular, ",") != "0" || strings.Join(got.Conditions, ",") != "t != 0" || strings.Join(got.Constants, ",") != "C1" {
		t.Errorf("t*y' + y = t^2*y^2: %+v", got)
	}
	out, err := runAlgebraText(t, "dsolve", "t*y' + y = t^2*y^2", "y", "t")
	if err != nil || out != "y(t) = 1/(t*C1 - t^2)\ny(t) = 0\n" {
		t.Errorf("t*y' + y = t^2*y^2: text %q (%v)", out, err)
	}
	// An equation that is not Bernoulli has neither field.
	got = runAlgebraOK(t, "dsolve", "y' = -2*y", "y", "t", "--output", "json")
	if len(got.Singular) != 0 || len(got.Conditions) != 0 {
		t.Errorf("y' = -2*y: %+v", got)
	}
}

// TestAlgebraCLIDSolveReadableForms: the three results of the task that were correct but hard to
// read, or not real.
func TestAlgebraCLIDSolveReadableForms(t *testing.T) {
	for _, tc := range []struct {
		args []string
		want string
	}{
		{[]string{"y'' + 9*y = sec(3*t)", "y"}, "C1*cos(3*t) + C2*sin(3*t) + 1/3*t*sin(3*t) - 1/18*cos(3*t)*log(1+tan(3*t)^2)"},
		{[]string{"4*y'' - y = t - 2 - 5*cos(t) - exp(-t/2)", "y"}, "C1*exp(1/2*t) + C2*exp(-1/2*t) - t + 2 + cos(t) + 1/4*t*exp(-1/2*t)"},
		{[]string{"v' = 32 - v", "v", "--ic", "v(0) = 0"}, "32 - 32*exp(-t)"},
	} {
		args := append(append([]string{"dsolve", tc.args[0], tc.args[1], "t"}, tc.args[2:]...), "--output", "json")
		if got := runAlgebraOK(t, args...); got.Result != tc.want {
			t.Errorf("%v: %q, want %q", tc.args, got.Result, tc.want)
		}
	}
}

func TestAlgebraCLIDSolveDeclinesAndErrors(t *testing.T) {
	// Outside the solver's classes.
	requireUnsupported(t, "dsolve", "y' = sin(x*y)", "y", "x")
	requireUnsupported(t, "dsolve", "y''''' - y' - y = 0", "y", "x")
	requireUnsupported(t, "dsolve", "x^2*y'' + x*y' + (x^2 + x - 1)*y = 0", "y", "x")
	requireUnsupported(t, "dsolve", "y = 2*t", "y", "t")
	// More conditions than constants, and no solution satisfies both.
	requireUnsupported(t, "dsolve", "y' = -2*y", "y", "t", "--ic", "y(0) = 1", "--ic", "y'(0) = 5")
	// The name of the arbitrary constant is taken.
	requireUnsupported(t, "dsolve", "y' = C1*y", "y", "t")

	requireInputError(t, "dsolve", "y' = ", "y", "t")
	requireInputError(t, "dsolve", "y' = -2*y", "y")
	requireInputError(t, "dsolve", "y' = -2*y", "y", "y")
	requireInputError(t, "dsolve", "y' = -2*y", "2*y", "t")
	requireInputError(t, "dsolve", "y' = -2*y", "y", "t", "--ic", "y0 = 1")
	requireInputError(t, "dsolve", "y' = -2*y", "y", "t", "--ic", "y(0) = ")
	requireInputError(t, "dsolve", "y' = -2*y", "y", "t", "--ic", "z(0) = 1")

	// An equation that starts with a minus sign goes after "--"; flags may follow it.
	got := runAlgebraOK(t, "dsolve", "--", "-y' = 2*y", "y", "t", "--ic", "y(0) = 1", "--output", "json")
	algebraAgreesAt(t, got.Result, "exp(-2*t)", []map[string]complex128{{"t": 0.4}, {"t": 1.9}})
}

func TestAlgebraCLIFactorIntLarge(t *testing.T) {
	check := func(n string, wantFactors int) algebraOutput {
		t.Helper()
		got := runAlgebraOK(t, "factorint", n, "--output", "json")
		want, _ := new(big.Int).SetString(n, 10)
		product := big.NewInt(1)
		for _, f := range got.Factors {
			p, ok := new(big.Int).SetString(f.Factor, 10)
			if !ok || !p.ProbablyPrime(30) || f.Multiplicity < 1 {
				t.Errorf("factorint %s: %s^%d is not a prime power", n, f.Factor, f.Multiplicity)
				continue
			}
			product.Mul(product, new(big.Int).Exp(p, big.NewInt(int64(f.Multiplicity)), nil))
		}
		if product.Cmp(want) != 0 || len(got.Factors) != wantFactors {
			t.Errorf("factorint %s: %s (%d factors, want %d) multiplies to %s", n, got.Result, len(got.Factors), wantFactors, product)
		}
		return got
	}
	// The casbench case: two 30-digit primes.
	got := check("632459103267572196107100983820469021721602147490918660274601", 2)
	for _, f := range got.Factors {
		if len(f.Factor) != 30 || f.Multiplicity != 1 {
			t.Errorf("want two 30-digit primes with multiplicity 1, got %+v", got.Factors)
		}
	}
	if got.Result != "650655447295098801102272374367*972033825117160941379425504503" {
		t.Errorf("factorint of the 60-digit semiprime: %s", got.Result)
	}
	check("1526094649202880168693102734171198844361", 2)             // 40 digits
	check("42866249790045153141908859380646574632594686170399", 2)   // 50 digits
	check("1000000028000000294000001372000002401", 1)                // 1000000007^4
	check("10000000000000000000000000000000000000121", 1)            // a prime
	check("8867485461754882722948397465902006035871450334080000", 9) // 2^10 3^7 5^4 7 11 13 10007 1000003 p30

	requireUnsupported(t, "factorint", "0")
	requireInputError(t, "factorint", "12*(")
}

func TestAlgebraCLINewOperationsHelp(t *testing.T) {
	for name, example := range map[string]string{
		"ztrans":    `ferratica ztrans "n" n z`,
		"iztrans":   `ferratica iztrans "z/(z-2)" z n`,
		"dsolve":    `ferratica dsolve "y' = -2*y" y t --ic "y(0) = 1" --output json`,
		"factorint": `ferratica factorint 632459103267572196107100983820469021721602147490918660274601`,
	} {
		c, _, err := rootCmd.Find([]string{name})
		if err != nil || c == rootCmd {
			t.Errorf("no %s subcommand: %v", name, err)
			continue
		}
		if !strings.Contains(c.Long, example) {
			t.Errorf("%s --help lacks the example %q", name, example)
		}
		if !strings.Contains(rootCmd.Long, name) {
			t.Errorf("the root help does not list %s", name)
		}
	}
	c, _, _ := rootCmd.Find([]string{"dsolve"})
	if c.Flags().Lookup("ic") == nil {
		t.Error("dsolve has no --ic flag")
	}
}

// dsolve beyond constant coefficients: Euler-Cauchy equations, reduction of order with
// --known, a general quartic factor, and linear systems with --vars.
func TestAlgebraCLIDSolveExtensions(t *testing.T) {
	for _, tc := range []struct {
		args           []string
		result, family string
		order          int
	}{
		{[]string{"t^2*y'' - 5*t*y' + 9*y = 0"}, "C1*t^3 + C2*t^3*log(t)", "euler_cauchy_linear", 2},
		{[]string{"t^3*y''' - 3*t^2*y'' + 6*t*y' - 6*y = t^4*log(t)"}, "C1*t^3 + C2*t^2 + C3*t + 1/6*t^4*log(t) - 11/36*t^4", "euler_cauchy_linear", 3},
		{[]string{"t^3*y''' - 3*t^2*y'' + 6*t*y' - 6*y = 0", "--ic", "y(1) = 2", "--ic", "y'(1) = 1", "--ic", "y''(1) = -4"}, "-t^3 + t^2 + 2*t", "euler_cauchy_linear", 3},
		{[]string{"(t^2 - t)*y'' - t*y' + y = 0", "--known", "t"}, "t*C1 + (log(t)*t + 1)*C2", "reduction_of_order", 2},
		{[]string{"y'''' + 4*y''' + 6*y'' + 4*y' + 5*y = 0"}, "C1*cos(t) + C2*sin(t) + C3*exp(-2*t)*cos(t) + C4*exp(-2*t)*sin(t)", "constant_coefficient_linear", 4},
	} {
		args := append(append([]string{"dsolve", tc.args[0], "y", "t"}, tc.args[1:]...), "--output", "json")
		got := runAlgebraOK(t, args...)
		if got.Result != tc.result || got.Family != tc.family || got.Order == nil || *got.Order != tc.order {
			t.Errorf("%v: %+v, want %q in %s of order %d", tc.args, got, tc.result, tc.family, tc.order)
		}
		if tc.family == "euler_cauchy_linear" && strings.Join(got.Conditions, ",") != "t > 0" {
			t.Errorf("%v: conditions %v, want t > 0", tc.args, got.Conditions)
		}
	}
	got := requireUnsupported(t, "dsolve", "(t^2 - t)*y'' - t*y' + y = 0", "y", "t", "--known", "t^2")
	if !strings.Contains(got.Error, "could not be confirmed as a solution") {
		t.Errorf("--known t^2: reason %q", got.Error)
	}

	// A system: text output is one line per function, and JSON holds one object.
	text, err := runAlgebraText(t, "dsolve", "x' = -3*x + y", "y' = x - 3*y", "t", "--vars", "x,y")
	if want := "x(t) = C1*exp(-2*t) - C2*exp(-4*t)\ny(t) = C1*exp(-2*t) + C2*exp(-4*t)"; err != nil || strings.TrimSpace(text) != want {
		t.Errorf("system text output %q, %v; want %q", text, err, want)
	}
	raw, err := runAlgebraText(t, "dsolve", "x' = -y", "y' = x", "t", "--vars", "x,y", "--ic", "x(0) = 1", "--ic", "y(0) = 0", "--output", "json")
	var system struct {
		Status    string              `json:"status"`
		Solutions []map[string]string `json:"solutions"`
		Variables []string            `json:"variables"`
		Constants []string            `json:"constants"`
		Family    string              `json:"family"`
	}
	if err != nil || json.Unmarshal([]byte(raw), &system) != nil {
		t.Fatalf("system JSON output %q, %v", raw, err)
	}
	if system.Status != "ok" || len(system.Solutions) != 1 || system.Solutions[0]["x"] != "cos(t)" || system.Solutions[0]["y"] != "sin(t)" ||
		strings.Join(system.Variables, ",") != "x,y" || len(system.Constants) != 0 || system.Family != "linear_system_constant_coefficients" {
		t.Errorf("system JSON %+v", system)
	}
	if !strings.Contains(raw, `"solutions":[{"x":"cos(t)","y":"sin(t)"}]`) {
		t.Errorf("the functions are not in the order of --vars: %s", raw)
	}
	raw, _ = runAlgebraText(t, "dsolve", "x' = x*y", "y' = x", "t", "--vars", "x,y", "--output", "json")
	if !strings.Contains(raw, `"status":"unsupported"`) || !strings.Contains(raw, "not linear") {
		t.Errorf("a nonlinear system: %s", raw)
	}
	requireInputError(t, "dsolve", "y' = y", "y")
	requireInputError(t, "dsolve", "x' = y", "t", "--vars", "")
}

// TestAlgebraCLITransformVariableClash: `laplace "s*t" t s` read s*t as a function of t with the
// parameter s and printed s/s^2 as 1/s, and `laplace t t t` printed 1/t^2. A transform variable
// that the function contains, or that is the function's own variable, is an input error, as it
// is for hilbert, ztrans and iztrans.
func TestAlgebraCLITransformVariableClash(t *testing.T) {
	requireInputError(t, "laplace", "s*t", "t", "s")
	requireInputError(t, "laplace", "exp(-s*t)", "t", "s")
	requireInputError(t, "laplace", "t", "t", "t")
	requireInputError(t, "ilaplace", "t*(1/(s^2+1))", "s", "t")
	requireInputError(t, "ilaplace", "1/s", "s", "s")
	for _, tc := range []struct {
		args []string
		want string
	}{
		{[]string{"laplace", "a*t", "t", "s"}, "a/s^2"},
		{[]string{"laplace", "s*t", "t", "p"}, "s/p^2"},
		{[]string{"ilaplace", "t*(1/(s^2+1))", "s", "x"}, "t*sin(x)"},
		{[]string{"ilaplace", "a*(1/(s^2+1))", "s", "t"}, "a*sin(t)"},
	} {
		if got := runAlgebraOK(t, append(tc.args, "--output", "json")...); got.Result != tc.want {
			t.Errorf("%v = %q, want %q", tc.args, got.Result, tc.want)
		}
	}
}
