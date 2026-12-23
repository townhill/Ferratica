package cmd

import (
	"strings"
	"testing"
	"time"
)

// These used up the memory; the time limit is far above what they need now.
func TestLimitCLIAbsoluteValueAtInfinity(t *testing.T) {
	for expr, want := range map[string]string{
		"abs((2+k)*(-1+x)/(1+k))": "abs(x - 1)",
		"abs((1+2*k)*(1+6*k)*(5+6*k)*(558731543+545140134*k)/(10939058860032000*(1+k)^3*(13591409+545140134*k)))": "1/151931373056000",
	} {
		run := runAlgebraJSON(t, "limit", expr, "k", "oo", "--output", "json")
		if run.err != nil || run.obj.Status != "ok" || run.obj.Result != want {
			t.Errorf("%s: want %s, got %s", expr, want, run.raw)
		}
	}
}

func TestLimitCLIRootsAtInfinity(t *testing.T) {
	for _, tc := range []struct{ expr, point, want string }{
		{"sqrt(x)/(sqrt(x)+1)", "oo", "1"},
		{"sqrt(x^2+1)/x", "-oo", "-1"},
		{"sqrt(x^2+x)-x", "oo", "1/2"},
		{"sqrt(x^2+x)-x", "-oo", "oo"},
	} {
		run := runAlgebraJSON(t, "limit", tc.expr, "x", "--output", "json", "--", tc.point)
		if run.err != nil || run.obj.Status != "ok" || run.obj.Result != tc.want {
			t.Errorf("%+v: got %s", tc, run.raw)
		}
	}
	run := runAlgebraJSON(t, "limit", "sqrt(a*x^2+1)/x", "x", "oo", "--output", "json")
	if run.err != nil || run.obj.Status != "unsupported" || run.obj.Result != "" || !strings.Contains(run.obj.Error, "a != 0") {
		t.Errorf("a condition on a symbol: %s", run.raw)
	}
}

func TestLimitCLITimeLimit(t *testing.T) {
	run := runAlgebraJSON(t, "limit", "sin(x)/x", "x", "0", "--time-limit", "1ns", "--output", "json")
	if run.err != nil || run.obj.Status != "unsupported" || run.obj.Result != "" ||
		!strings.Contains(run.obj.Error, "time limit of 1ns") || !strings.Contains(run.obj.Error, "not a verdict") {
		t.Errorf("stopped: %s", run.raw)
	}
	for _, limit := range []string{"0", "1m"} {
		run := runAlgebraJSON(t, "limit", "abs(x)/x", "x", "0", "--time-limit", limit, "--output", "json")
		if run.err != nil || run.obj.Status != "ok" || run.obj.Result != "undefined" {
			t.Errorf("--time-limit %s: %s", limit, run.raw)
		}
		checkLimitFields(t, run.raw, "", "-1", "1")
	}
}

func TestWithinMemoryBound(t *testing.T) {
	stop := make(chan struct{})
	defer close(stop)
	got, err := withinMemoryBound(1, func() (*string, error) { <-stop; return nil, nil })
	if got != nil || err == nil || !strings.Contains(err.Error(), "memory bound") || !strings.Contains(err.Error(), "not a verdict") {
		t.Errorf("above the bound: %v, %v", got, err)
	}
	value := "1"
	got, err = withinMemoryBound(1<<40, func() (*string, error) { time.Sleep(50 * time.Millisecond); return &value, nil })
	if err != nil || got != &value {
		t.Errorf("below the bound: %v, %v", got, err)
	}
	if _, err := withinMemoryBound(1<<40, func() (*string, error) { panic("boom") }); err == nil || !strings.Contains(err.Error(), "internal error") {
		t.Errorf("a panic in the computation: %v", err)
	}
}
