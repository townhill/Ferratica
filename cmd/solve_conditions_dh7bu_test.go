package cmd

import (
	"strings"
	"testing"
)

// Ferratica-dh7bu: a general solution that leaves out members prints them beside the
// family and lists them in "conditions"; a result without any has no "conditions".
func TestAlgebraCLISolveConditions(t *testing.T) {
	got := runAlgebraOK(t, "solve", "sin(x)/x = 0", "x", "--output", "json")
	if got.Result != "[2*n*pi (n != 0), 2*n*pi + pi]" {
		t.Errorf("sin(x)/x = 0: result %q", got.Result)
	}
	if strings.Join(got.Solutions, ",") != "2*n*pi,2*n*pi + pi" || strings.Join(got.Conditions, ",") != "n != 0," ||
		strings.Join(got.Parameters, ",") != "n" {
		t.Errorf("sin(x)/x = 0: solutions %q, conditions %q, parameters %q", got.Solutions, got.Conditions, got.Parameters)
	}
	// Every solution is an expression evalf reads; the condition is not part of it.
	for _, sol := range got.Solutions {
		algebraValue(t, sol, map[string]complex128{"n": 1})
	}

	got = runAlgebraOK(t, "solve", "cot(x) = 0", "x", "--output", "json")
	if got.Result != "[n*pi + 1/2*pi]" || got.Conditions != nil {
		t.Errorf("cot(x) = 0: result %q, conditions %q", got.Result, got.Conditions)
	}
	got = runAlgebraOK(t, "solve", "sin(x)/(x - 5*pi) = 0", "x", "--output", "json")
	if got.Result != "[2*n*pi, 2*n*pi + pi (n != 2)]" {
		t.Errorf("sin(x)/(x - 5*pi) = 0: result %q", got.Result)
	}
}

// The conditions on symbols are listed in the same way, and an assumption that settles one removes it.
func TestAlgebraCLISolveConditionsOnSymbols(t *testing.T) {
	got := runAlgebraOK(t, "solve", "a*x^2 = a*b", "x", "--output", "json")
	if len(got.Solutions) != 2 || strings.Join(got.Conditions, ",") != "a != 0,a != 0" {
		t.Errorf("a*x^2 = a*b: %q with %q", got.Solutions, got.Conditions)
	}
	got = runAlgebraOK(t, "solve", "1/x = a", "x", "--output", "json")
	if got.Result != "[1/a (a != 0)]" || strings.Join(got.Conditions, ",") != "a != 0" {
		t.Errorf("1/x = a: result %q, conditions %q", got.Result, got.Conditions)
	}
	got = runAlgebraOK(t, "solve", "1/x = a", "x", "--assume", "a > 0", "--output", "json")
	if got.Result != "[1/a]" || got.Conditions != nil {
		t.Errorf("1/x = a for a > 0: result %q, conditions %q", got.Result, got.Conditions)
	}
}
