package cmd

import (
	"reflect"
	"strings"
	"testing"
)

func TestSolveInequalityCasesCLI(t *testing.T) {
	run := runAlgebraJSON(t, "solve", "--output", "json", "a*x > 1", "x")
	if run.err != nil || run.obj.Status != "ok" {
		t.Fatalf("a*x > 1: %s (%v)", run.raw, run.err)
	}
	if run.obj.Result != "x > 1/a if a > 0; x < 1/a if a < 0; no solution if a = 0" || run.obj.Solutions != nil {
		t.Errorf("a*x > 1: result %q, solutions %q", run.obj.Result, run.obj.Solutions)
	}
	for _, want := range []string{
		`"solution_cases":[{"condition":"a > 0","solutions":["x > 1/a"],"result":"x > 1/a"`,
		`{"condition":"a < 0","solutions":["x < 1/a"],"result":"x < 1/a"`,
		`{"condition":"a = 0","solutions":[],"result":"no solution"`,
		`\\emptyset`, `\\begin{cases}`, `\\text{if } a > 0`, `"condition_latex":"a = 0"`,
	} {
		if !strings.Contains(run.raw, want) {
			t.Errorf("a*x > 1: %s, want %s in it", run.raw, want)
		}
	}
	run = runAlgebraJSON(t, "solve", "--output", "json", "x^2 > 2*x+a", "x")
	if run.err != nil || run.obj.Status != "ok" {
		t.Fatalf("x^2 > 2*x+a: %s (%v)", run.raw, run.err)
	}
	for _, want := range []string{
		`{"condition":"a + 1 \u003c 0","solutions":["x real"]`,
		`{"condition":"a + 1 = 0","solutions":["x \u003c 1","x \u003e 1"]`,
		`{"condition":"a + 1 \u003e 0","solutions":[`,
	} {
		if !strings.Contains(run.raw, want) && !strings.Contains(run.raw, strings.NewReplacer(`\u003c`, "<", `\u003e`, ">").Replace(want)) {
			t.Errorf("x^2 > 2*x+a: %s, want %s in it", run.raw, want)
		}
	}
	// An assumption that decides the cases leaves the one solution in "solutions".
	got := runAlgebraOK(t, "solve", "--output", "json", "x^2+b*x+c > 0", "x", "--assume", "b^2 < 4*c")
	if !reflect.DeepEqual(got.Solutions, []string{"x real"}) || got.Result != "x real" {
		t.Errorf("x^2+b*x+c > 0 under b^2 < 4*c: %q, result %q", got.Solutions, got.Result)
	}
	run = runAlgebraJSON(t, "solve", "--output", "json", "x^2+b*x+c > 0", "x", "--assume", "b^2 < 4*c")
	if strings.Contains(run.raw, "solution_cases") {
		t.Errorf("x^2+b*x+c > 0 under b^2 < 4*c: %s has cases", run.raw)
	}
	got = runAlgebraOK(t, "solve", "--output", "json", "a*x > 1", "x", "--assume", "a > 0")
	if !reflect.DeepEqual(got.Solutions, []string{"x > 1/a"}) {
		t.Errorf("a*x > 1 under a > 0: %q", got.Solutions)
	}
	requireUnsupported(t, "solve", "a*exp(x) > 1", "x")
	requireUnsupported(t, "solve", "x/a > 1", "x")
}
