package polynomial

import (
	"fmt"
	"strings"
	"testing"
)

func TestLaplaceSolveODEString_FirstOrderStep(t *testing.T) {
	got, err := LaplaceSolveODEString("[1,1]", "1", "[0]", "t", "s", "y")
	if err != nil {
		t.Fatalf("LaplaceSolveODEString returned error: %v", err)
	}
	for _, want := range []string{
		"equation = diff(y(t), t) + y(t) = 1",
		"forcing_transform = (1)/(s)",
		"transform_solution =",
		"impulse_kernel = exp((-1)*t)",
		"solution =",
		"exp((-1)*t)",
	} {
		if !strings.Contains(got, want) {
			t.Fatalf("expected first-order Laplace ODE output to contain %q, got %q", want, got)
		}
	}
}

func TestTransferFunctionString_Direct(t *testing.T) {
	got, err := TransferFunctionString("s", "[1]", "[1,3,2]")
	if err != nil {
		t.Fatalf("TransferFunctionString direct returned error: %v", err)
	}
	for _, want := range []string{
		"numerator = 1",
		"denominator =",
		"transfer_function =",
		"s^2",
		"3*s",
		"2",
		"characteristic =",
	} {
		if !strings.Contains(got, want) {
			t.Fatalf("expected direct transfer-function output to contain %q, got %q", want, got)
		}
	}
}

func TestTransferFunctionString_Feedback(t *testing.T) {
	got, err := TransferFunctionString("s", "[1]", "[1,1]", "[1]", "[1]")
	if err != nil {
		t.Fatalf("TransferFunctionString feedback returned error: %v", err)
	}
	for _, want := range []string{
		"forward_path =",
		"feedback_path =",
		"transfer_function =",
		"characteristic =",
		"s + 2",
	} {
		if !strings.Contains(got, want) {
			t.Fatalf("expected feedback transfer-function output to contain %q, got %q", want, got)
		}
	}
}

// The transform variable is a symbol the answer adds. For y' + y = s, y(0) = 0, the transform of
// the forcing s was taken to be s/s = 1, and the solution came out as exp(-t), which does not
// contain s and does not vanish at 0. The solution is s*(1 - exp(-t)).
func TestLaplaceSolveODEString_TransformVariableIsUnused(t *testing.T) {
	got, err := LaplaceSolveODEString("[1,1]", "s", "[0]", "t", "", "")
	if err != nil {
		t.Fatalf("LaplaceSolveODEString returned error: %v", err)
	}
	for key, want := range map[string]string{
		"equation":           "diff(y(t), t) + y(t) = s",
		"characteristic":     "s1 + 1",
		"forcing_transform":  "(s)/(s1)",
		"transform_solution": "(s)/(s1)/(s1 + 1)",
	} {
		if line := answerLine(t, got, key); line != want {
			t.Errorf("%s = %q, want %q", key, line, want)
		}
	}
	solution := answerLine(t, got, "solution")
	args := intCallArgs(t, solution)
	if len(args) != 4 || !strings.HasPrefix(solution, "int(") || args[2] != "0" || args[3] != "t" {
		t.Fatalf("solution = %q, want one integral from 0 to t", solution)
	}
	for _, at := range []float64{0.4, 1.3, 2.5} {
		point := map[string]complex128{"s": complex(0.7, 0.3), "t": complex(at, 0)}
		value := midpointIntegral(t, args[0], args[1], at, 1, point)
		if want := exTestValue(t, "s*(1 - exp(-t))", point); !testNear(value, want, 1e-6) {
			t.Errorf("solution %q is %v at %v, want s*(1 - exp(-t)) = %v", solution, value, point, want)
		}
	}

	// Variations: s in a coefficient, and in an initial value.
	got, err = LaplaceSolveODEString("[1,s]", "1", "[0]", "t", "", "")
	if err != nil {
		t.Fatalf("LaplaceSolveODEString with the coefficient s: %v", err)
	}
	if line := answerLine(t, got, "transform_solution"); line != "(1)/(s1)/(s + s1)" {
		t.Errorf("coefficient s: transform_solution = %q, want (1)/(s1)/(s + s1)", line)
	}
	got, err = LaplaceSolveODEString("[1,1]", "1", "[s]", "t", "", "")
	if err != nil {
		t.Fatalf("LaplaceSolveODEString with the initial value s: %v", err)
	}
	// Y = (1/s1 + y(0))/(s1 + 1) with y(0) = s
	point := map[string]complex128{"s": complex(0.7, 0.3), "s1": complex(1.9, -0.4)}
	if g, w := exTestValue(t, answerLine(t, got, "transform_solution"), point), exTestValue(t, "(1/s1 + s)/(s1 + 1)", point); !exTestClose(g, w) {
		t.Errorf("initial value s: transform_solution = %q is %v at %v, want %v", answerLine(t, got, "transform_solution"), g, point, w)
	}

	// Without a clash the variable is s, as before.
	got, err = LaplaceSolveODEString("[1,1]", "1", "[0]", "t", "", "")
	if err != nil || answerLine(t, got, "transform_solution") != "(1)/(s)/(s + 1)" || answerLine(t, got, "solution") != "1 - (exp((-1)*t))" {
		t.Errorf("LaplaceSolveODEString([1,1], 1, [0]) = %q, %v", got, err)
	}
}

func TestLaplaceSolveODEString_NamesOfTheAnswer(t *testing.T) {
	// The unknown is y, or y1 when the input uses y.
	got, err := LaplaceSolveODEString("[1,1]", "y", "[0]", "t", "", "")
	if err != nil || answerLine(t, got, "equation") != "diff(y1(t), t) + y1(t) = y" {
		t.Errorf("forcing y: %q, %v, want the unknown y1", got, err)
	}
	// The integration variable of the convolution is tau, or sigma when the forcing uses tau.
	got, err = LaplaceSolveODEString("[1,3,2]", "tau*exp(t)*f(t)", "[0,0]", "t", "", "")
	if want := "int((tau*exp(sigma)*f(sigma))*(exp(sigma - t) - exp(2*(sigma - t))), sigma, 0, t)"; err != nil || answerLine(t, got, "solution") != want {
		t.Errorf("forcing with tau: %q, %v, want solution = %q", got, err, want)
	}

	// A name that is given and occurs in the input, or names the time variable, is an error.
	for _, tc := range []struct {
		forcing, transformVar, depName, want string
	}{
		{"s", "s", "", "already uses s, so it cannot also be the transform variable"},
		{"1", "t", "", "already uses t, so it cannot also be the transform variable"},
		{"y", "s", "y", "already uses y, so it cannot also be the name of the unknown function"},
		{"1", "s", "s", "already uses s, so it cannot also be the name of the unknown function"},
		{"1", "s+1", "", "is not a variable name"},
	} {
		got, err := LaplaceSolveODEString("[1,1]", tc.forcing, "[0]", "t", tc.transformVar, tc.depName)
		if err == nil || !strings.Contains(err.Error(), tc.want) {
			t.Errorf("LaplaceSolveODEString([1,1], %s, [0], t, %q, %q) = %q, %v, want an error that contains %q", tc.forcing, tc.transformVar, tc.depName, got, err, tc.want)
		}
	}
	// Names that are free are used as given.
	got, err = LaplaceSolveODEString("[1,1]", "s", "[0]", "t", "p", "z")
	if err != nil || answerLine(t, got, "equation") != "diff(z(t), t) + z(t) = s" || answerLine(t, got, "forcing_transform") != "(s)/(p)" {
		t.Errorf("LaplaceSolveODEString with p and z = %q, %v", got, err)
	}
}

// transfer_function([s], [1,3,2]) was declined, and a coefficient list may well hold a
// parameter called s or t. The transform variable and the time variable of the step response
// are the first names the coefficients leave unused.
func TestTransferFunctionString_VariablesAvoidTheCoefficients(t *testing.T) {
	for _, lists := range [][]string{
		{"[P]", "[1,3,2]"},
		{"[1]", "[1,P,2]"},
		{"[1,P]", "[P,3,2]"},
		{"[1]", "[1,1]", "[1]", "[1,P]"},
		{"[P]", "[1,2]", "[1,P]", "[3]"},
	} {
		with := func(name string) []string {
			out := make([]string, len(lists))
			for k, list := range lists {
				out[k] = strings.ReplaceAll(list, "P", name)
			}
			return out
		}
		control, err := TransferFunctionString("", with("a")...)
		if err != nil {
			t.Errorf("transfer_function%v with the parameter a: %v", lists, err)
			continue
		}
		clash, err := TransferFunctionString("", with("s")...)
		if err != nil {
			t.Errorf("transfer_function%v with the parameter s: %v", lists, err)
			continue
		}
		for _, key := range []string{"transfer_function", "characteristic"} {
			sameValueUnderRenaming(t, fmt.Sprint(lists, " ", key), answerLine(t, control, key), [2]string{"a", "s"},
				answerLine(t, clash, key), [2]string{"s", "s1"})
		}
		if got, err := TransferFunctionString("s", with("s")...); err == nil {
			t.Errorf("transfer_function%v with the parameter s and the variable s: got %q, want an error", lists, got)
		}
		// A parameter called t is a parameter, not the time of the step response.
		timed, err := TransferFunctionString("", with("t")...)
		if err != nil {
			t.Errorf("transfer_function%v with the parameter t: %v", lists, err)
			continue
		}
		sameValueUnderRenaming(t, fmt.Sprint(lists, " with t"), answerLine(t, control, "transfer_function"), [2]string{"a", "s"},
			answerLine(t, timed, "transfer_function"), [2]string{"t", "s"})
	}

	// The step response is in t, or in t1 when t is taken: here by the transform variable.
	plain, err := TransferFunctionString("", "[1]", "[1,3,2]")
	if err != nil {
		t.Fatal(err)
	}
	named, err := TransferFunctionString("s", "[1]", "[1,3,2]")
	if err != nil || named != plain {
		t.Errorf("transfer_function([1], [1,3,2]): %q (%v) with s given, %q without", named, err, plain)
	}
	inT, err := TransferFunctionString("t", "[1]", "[1,3,2]")
	if err != nil {
		t.Fatal(err)
	}
	if got := answerLine(t, inT, "transfer_function"); got != "1/(t^2 + 3*t + 2)" {
		t.Errorf("transfer_function([1], [1,3,2], t): transfer_function = %q", got)
	}
	want, got := answerLine(t, plain, "unit_step_response"), answerLine(t, inT, "unit_step_response")
	if identifiersIn(got)["t"] || !identifiersIn(got)["t1"] {
		t.Errorf("transfer_function([1], [1,3,2], t): the step response %q is not in t1", got)
	}
	for _, at := range []complex128{0.3, 1.7} {
		if a, b := exTestValue(t, want, map[string]complex128{"t": at}), exTestValue(t, got, map[string]complex128{"t1": at}); !exTestClose(a, b) {
			t.Errorf("step response at %v: %q is %v, %q is %v", at, want, a, got, b)
		}
	}
}
