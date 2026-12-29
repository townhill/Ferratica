package cmd

import (
	"reflect"
	"strings"
	"testing"
)

func TestSolveInequalitiesInSeveralUnknownsCLI(t *testing.T) {
	for _, c := range []struct {
		args      []string
		result    string
		solutions []string
		latex     string
	}{
		{[]string{"x^2+y^2<1", "x+y>1", "--vars", "x,y"}, "0 < x < 1 and 1 - x < y < sqrt(1 - x^2)",
			[]string{"0 < x < 1 and 1 - x < y < sqrt(1 - x^2)"}, `\\text{ and }`},
		{[]string{"x^2+y^2>=2*x*y", "--vars", "x,y"}, "x real and y real", []string{"x real and y real"}, `\\mathbb{R}`},
		{[]string{"x > 1", "y > 1", "--vars", "x,y"}, "x > 1 and y > 1", []string{"x > 1 and y > 1"}, `x > 1 \\text{ and } y > 1`},
		{[]string{"x^2+y^2<0", "--vars", "x,y"}, "no solution", nil, `\\text{no solution}`},
	} {
		args := append([]string{"solve", "--output", "json"}, c.args...)
		got := runAlgebraOK(t, args...)
		if got.Result != c.result || !reflect.DeepEqual(got.Solutions, c.solutions) && len(got.Solutions)+len(c.solutions) > 0 {
			t.Errorf("%v: %q, %q, want %q, %q", c.args, got.Result, got.Solutions, c.result, c.solutions)
		}
		if run := runAlgebraJSON(t, args...); !strings.Contains(run.raw, c.latex) {
			t.Errorf("%v: %s, want %s", c.args, run.raw, c.latex)
		}
	}
	requireUnsupported(t, "solve", "--output", "json", "a*x+y > 1", "--vars", "x,y")
	requireUnsupported(t, "solve", "--output", "json", "x+y > 1", "--vars", "x,y", "--assume", "x > 3")
}
