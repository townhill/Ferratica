package cmd

import (
	"strings"
	"testing"
)

// solve stops at --time-limit in each of its forms, with a reason that is not a verdict.
func TestSolveTimeLimit(t *testing.T) {
	for _, args := range [][]string{
		{"solve", "x^4+x+1 = 0", "x"},
		{"solve", "x^2+y^2 = 2", "x = y", "--vars", "x,y"},
		{"solve", "x^2 >= 2", "x"},
	} {
		stopped := runLinalgJSON(t, append(args, "--time-limit", "1ns")...)
		if stopped.obj.Status != "unsupported" || !strings.Contains(stopped.obj.Error, "time limit of 1ns") || !strings.Contains(stopped.obj.Error, "not a verdict") {
			t.Errorf("%v: %s", args, stopped.raw)
		}
		without := runLinalgJSON(t, append(args, "--time-limit", "0")...)
		if without.obj.Status != "ok" {
			t.Errorf("%v without a limit: %s", args, without.raw)
		}
	}
}

func TestSolveSystemWithFunctionsInJSON(t *testing.T) {
	run := runLinalgJSON(t, "solve", "(sin(1)^2+cos(1)^2-1)*x + y = 1", "(cos(2)-2*cos(1)^2+2)*x - y = 2", "--vars", "x,y")
	if run.obj.Status != "ok" || !strings.Contains(run.raw, `"solutions":[{"x":"3","y":"1"}]`) || !strings.Contains(run.raw, `"method":"linear"`) {
		t.Errorf("%s", run.raw)
	}
}
