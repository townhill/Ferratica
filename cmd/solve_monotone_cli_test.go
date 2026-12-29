package cmd

import (
	"reflect"
	"strings"
	"testing"
)

func TestSolveMonotoneCLI(t *testing.T) {
	got := runAlgebraOK(t, "solve", "--output", "json", "2^x+3^x = 13", "x", "--assume", "x real")
	if !reflect.DeepEqual(got.Solutions, []string{"2"}) || got.Result != "[2]" {
		t.Errorf("2^x+3^x = 13 for real x: %q, result %q", got.Solutions, got.Result)
	}
	got = runAlgebraOK(t, "solve", "--output", "json", "2^x+3^x = 13", "x", "--assume", "x > 0")
	if !reflect.DeepEqual(got.Solutions, []string{"2"}) {
		t.Errorf("2^x+3^x = 13 for x > 0: %q", got.Solutions)
	}
	got = runAlgebraOK(t, "solve", "--output", "json", "2^x+3^x = 13", "x", "--assume", "x < 0")
	if len(got.Solutions) != 0 {
		t.Errorf("2^x+3^x = 13 for x < 0: %q, want no solution", got.Solutions)
	}
	// Without the assumption the complex solutions are missing, and the equation stays unsupported.
	requireUnsupported(t, "solve", "2^x+3^x = 13", "x")
	requireUnsupported(t, "solve", "2^x+3^x = 13", "x", "--assume", "a > 0")
	if out := requireUnsupported(t, "solve", "2^x+3^x = 7", "x", "--assume", "x real"); !strings.Contains(out.Error, "nsolve") {
		t.Errorf("2^x+3^x = 7 for real x: the reason %q does not name nsolve", out.Error)
	}
}
