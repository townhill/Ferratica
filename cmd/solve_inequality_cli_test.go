package cmd

import (
	"reflect"
	"strings"
	"testing"
)

func TestSolveInequalityCLI(t *testing.T) {
	for _, c := range []struct {
		args      []string
		result    string
		solutions []string
	}{
		{[]string{"solve", "--output", "json", "s-11*s^2/10 > 0", "(9-11*s)*s/(10*(s-1)) > 0", "s"}, "9/11 < s < 10/11", []string{"9/11 < s < 10/11"}},
		{[]string{"solve", "--output", "json", "--vars", "x", "x^2 > 1"}, "x < -1 or x > 1", []string{"x < -1", "x > 1"}},
	} {
		if got := runAlgebraOK(t, c.args...); got.Result != c.result {
			t.Errorf("%v: %q, want %q", c.args, got.Result, c.result)
		} else if list := got.Solutions; !reflect.DeepEqual(list, c.solutions) {
			t.Errorf("%v: solutions %q, want %q", c.args, list, c.solutions)
		}
	}
	for condition, want := range map[string]string{
		"x^2-x < 0":  `"solutions_latex":["0 < x < 1"]`,
		"x^2-4 >= 0": `"solutions_latex":["x \\le -2","x \\ge 2"]`,
	} {
		if run := runAlgebraJSON(t, "solve", "--output", "json", condition, "x"); !strings.Contains(run.raw, want) {
			t.Errorf("%s: %s, want %s", condition, run.raw, want)
		}
	}
	if got := runAlgebraOK(t, "solve", "--output", "json", "x^2 < 0", "x"); got.Result != "no solution" {
		t.Errorf("x^2 < 0: %q", got.Result)
	}
	for _, args := range [][]string{
		{"solve", "--output", "json", "a*x^3 > 1", "x"}, // a*x > 1 is solved by cases (solve_inequality_cases_cli_test.go)
		{"solve", "--output", "json", "x > 1", "x", "--assume", "x > 3"},
	} {
		requireUnsupported(t, args...)
	}
}
