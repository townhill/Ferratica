package cmd

import (
	"reflect"
	"strings"
	"testing"
)

// solve with Lambert's function, over the complex numbers and for a real unknown.

func TestSolveLambertCLI(t *testing.T) {
	got := runAlgebraOK(t, "solve", "--output", "json", "x*exp(x) = 3", "x")
	if !reflect.DeepEqual(got.Solutions, []string{"lambertw(n, 3)"}) || !reflect.DeepEqual(got.Parameters, []string{"n"}) || got.Result != "[lambertw(n, 3)]" {
		t.Errorf("x*exp(x) = 3: %q with %q, result %q", got.Solutions, got.Parameters, got.Result)
	}
	got = runAlgebraOK(t, "solve", "--output", "json", "x*log(x) = 2", "x")
	if !reflect.DeepEqual(got.Solutions, []string{"exp(lambertw(2))"}) || len(got.Parameters) != 0 {
		t.Errorf("x*log(x) = 2: %q with %q", got.Solutions, got.Parameters)
	}
	got = runAlgebraOK(t, "solve", "--output", "json", "x*exp(x) = a", "x")
	if len(got.Solutions) != 2 || !reflect.DeepEqual(got.Conditions, []string{"a != 0", "a = 0"}) || got.Solutions[1] != "0" {
		t.Errorf("x*exp(x) = a: %q under %q", got.Solutions, got.Conditions)
	}
	for _, equation := range []string{"x+exp(x) = 2", "2^x = 3*x", "x^x = 2"} {
		got := runAlgebraOK(t, "solve", "--output", "json", equation, "x")
		if len(got.Solutions) != 1 || len(got.Parameters) != 1 || !strings.Contains(got.Solutions[0], "lambertw(") {
			t.Errorf("%s: %q with %q", equation, got.Solutions, got.Parameters)
		}
	}
	// The real solutions, with the rational ones as numbers.
	got = runAlgebraOK(t, "solve", "--output", "json", "2^x = x^2", "x", "--assume", "x real")
	if len(got.Solutions) != 3 || got.Solutions[1] != "2" || got.Solutions[2] != "4" || len(got.Parameters) != 0 {
		t.Errorf("2^x = x^2 for real x: %q", got.Solutions)
	}
	got = runAlgebraOK(t, "solve", "--output", "json", "x*exp(x) = 3", "x", "--assume", "x real")
	if !reflect.DeepEqual(got.Solutions, []string{"lambertw(3)"}) || len(got.Parameters) != 0 {
		t.Errorf("x*exp(x) = 3 for real x: %q", got.Solutions)
	}
	got = runAlgebraOK(t, "solve", "--output", "json", "x*exp(x) = -1", "x", "--assume", "x real")
	if len(got.Solutions) != 0 {
		t.Errorf("x*exp(x) = -1 for real x: %q, want no solution", got.Solutions)
	}
	got = runAlgebraOK(t, "solve", "--output", "json", "2^x = 3*x", "x", "--assume", "x > 1")
	if len(got.Solutions) != 1 || !strings.Contains(got.Solutions[0], "lambertw(-1, ") {
		t.Errorf("2^x = 3*x for x > 1: %q, want the branch -1 alone", got.Solutions)
	}
	requireUnsupported(t, "solve", "x = cos(x)", "x")
	requireUnsupported(t, "solve", "a*x*exp(x) = 1", "x")
}
