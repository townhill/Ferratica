package cmd

import (
	"strings"
	"testing"
	"time"
)

// Sums of sines and cosines of several angles stay as they are, and quickly: the forms with half angles
// that the simplifier finds for them are long.
func TestSimplifySumsOfUnrelatedAngles(t *testing.T) {
	for _, expr := range []string{
		"sin(x+t)-sin(x)*cos(t)+sin(3*x)",
		"sin(x+t)-sin(x)*cos(t)+sin(3*x)+cos(2*x)",
		"sin(x+t)-sin(x)*cos(t)+sin(3*x)+cos(3*x)",
		"sin(1/2*x)*sin(y)+sin(3*x)^2",
	} {
		run := runAlgebraJSON(t, "simplify", expr, "--output", "json")
		algebraAgreesAt(t, run.obj.Result, expr, []map[string]complex128{{"x": 0.7, "y": 1.9, "t": 0.31}, {"x": -2.3, "y": 0.4, "t": 5.1}})
		if run.obj.Status != "ok" || strings.Contains(run.obj.Result, "tan(") || len(run.obj.Result) > len(expr)+12 || strings.Contains(run.raw, "time_limit_reached") {
			t.Errorf("%s: %s", expr, run.raw)
		}
	}
}

func TestSimplifyTimeLimit(t *testing.T) {
	// the normal of a Klein bottle, in small
	expr := "(cos(x)*(2+cos(x/2)*sin(y)-sin(x/2)*sin(2*y)))^2+(sin(x)*(2+cos(x/2)*sin(y)-sin(x/2)*sin(2*y))*cos(x/2))^2"
	start := time.Now()
	run := runAlgebraJSON(t, "simplify", expr, "--time-limit", "1ns", "--output", "json")
	if time.Since(start) > 5*time.Second {
		t.Errorf("the limit held for %v", time.Since(start))
	}
	if run.obj.Status != "ok" || !strings.Contains(run.raw, `"time_limit_reached":true`) {
		t.Errorf("%s", run.raw)
	}
	algebraAgreesAt(t, run.obj.Result, expr, []map[string]complex128{{"x": 0.7, "y": 1.9}})
	list := runAlgebraJSON(t, "simplify", "[2+3, "+expr+"]", "--time-limit", "1ns", "--output", "json")
	if list.obj.Status != "ok" || !strings.Contains(list.raw, `"time_limit_reached":true`) {
		t.Errorf("%s", list.raw)
	}
	if run := runAlgebraJSON(t, "simplify", "x+x", "--time-limit", "0", "--output", "json"); run.obj.Result != "2*x" || strings.Contains(run.raw, "time_limit_reached") {
		t.Errorf("%s", run.raw)
	}
}
