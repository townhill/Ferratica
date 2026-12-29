package cmd

import (
	"reflect"
	"strings"
	"testing"
)

func TestSolveRealInequalityCLI(t *testing.T) {
	for _, c := range []struct {
		condition, result string
	}{
		{"exp(x) > 2", "x > log(2)"},
		{"log(x) < 1", "0 < x < e"},
		{"sqrt(x) < x-2", "x > 4"},
		{"abs(x-1) < 2", "-1 < x < 3"},
		{"x^2 < 4", "-2 < x < 2"},
		{"(x-1)/(x+2) > 0", "x < -2 or x > 1"},
	} {
		if got := runAlgebraOK(t, "solve", "--output", "json", c.condition, "x"); got.Result != c.result || len(got.Parameters) != 0 {
			t.Errorf("%s: %q, want %q", c.condition, got.Result, c.result)
		}
	}
	got := runAlgebraOK(t, "solve", "--output", "json", "sin(x) > 1/2", "x")
	if len(got.Solutions) != 1 || !reflect.DeepEqual(got.Parameters, []string{"n"}) || !strings.Contains(got.Solutions[0], " < x < ") || !strings.Contains(got.Solutions[0], "n") {
		t.Errorf("sin(x) > 1/2: %q with %q", got.Solutions, got.Parameters)
	}
	got = runAlgebraOK(t, "solve", "--output", "json", "exp(x) > x+2", "x")
	if len(got.Solutions) != 2 || !strings.HasPrefix(got.Solutions[0], "x < ") || !strings.HasPrefix(got.Solutions[1], "x > ") ||
		!strings.Contains(got.Solutions[0], "lambertw(") || !strings.Contains(got.Solutions[1], "lambertw(-1, ") {
		t.Errorf("exp(x) > x+2: %q", got.Solutions)
	}
	if run := runAlgebraJSON(t, "solve", "--output", "json", "log(x) < 1", "x"); !strings.Contains(run.raw, `"solutions_latex":["0 < x < `) {
		t.Errorf("log(x) < 1: %s, want the interval in LaTeX", run.raw)
	}
	requireUnsupported(t, "solve", "x > cos(x)", "x")
	requireUnsupported(t, "solve", "x*sin(x) > 0", "x")
}
