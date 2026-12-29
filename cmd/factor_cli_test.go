package cmd

import (
	"strings"
	"testing"
	"time"
)

// TestFactorTimeLimit: a hard polynomial is an answer after --time-limit, on its own and in a list.
func TestFactorTimeLimit(t *testing.T) {
	hard := "(x^4+y^3*z+w^2*x+1+z^4)*(x^4*y+w^4+x+y+3)"
	for _, input := range []string{hard, "[x^2-1, " + hard + "]"} {
		started := time.Now()
		run := runAlgebraJSON(t, "factor", input, "--time-limit", "200ms", "--output", "json")
		if run.err != nil || run.obj.Status != "unsupported" || !strings.Contains(run.obj.Error, "stopped at the time limit of 200ms (--time-limit") {
			t.Errorf("%s: %s (%v)", input, run.raw, run.err)
		}
		if took := time.Since(started); took > 10*time.Second {
			t.Errorf("%s took %s", input, took)
		}
	}
	if got := runAlgebraOK(t, "factor", "[x^2-1, x^2-4]", "--time-limit", "0", "--output", "json"); got.Result != "[(x + 1)*(x - 1), (x + 2)*(x - 2)]" {
		t.Errorf("no limit: %s", got.Result)
	}
}

// TestFactorFunctionsCLI: functions and roots of numbers in factor and expand, with the unit and LaTeX of a root.
func TestFactorFunctionsCLI(t *testing.T) {
	got := runAlgebraOK(t, "factor", "sqrt(2)*sin(x)^2-2*sqrt(2)", "--output", "json")
	if got.Result != "sqrt(2)*(sin(x) + sqrt(2))*(sin(x) - sqrt(2))" || got.Unit != "sqrt(2)" {
		t.Errorf("factor: %+v", got)
	}
	if got = runAlgebraOK(t, "expand", "(x+sqrt(2))^2", "--output", "json"); got.Result != "x^2 + 2*x*sqrt(2) + 2" {
		t.Errorf("expand: %+v", got)
	}
}
