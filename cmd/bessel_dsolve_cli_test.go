package cmd

import (
	"encoding/json"
	"math"
	"strconv"
	"strings"
	"testing"
)

// Equations that Bessel functions solve, at the command line.

type besselODEOutput struct {
	Status, Result, Error string
	Conditions, Constants []string
}

func runBesselODE(t *testing.T, args ...string) besselODEOutput {
	t.Helper()
	run := runAlgebraJSON(t, append([]string{"dsolve", "--output", "json"}, args...)...)
	var out besselODEOutput
	if err := json.Unmarshal([]byte(run.raw), &out); err != nil {
		t.Fatalf("%v: %v\n%s", args, err, run.raw)
	}
	return out
}

func TestBesselDSolveCLI(t *testing.T) {
	for _, tc := range []struct{ ode, result, conditions string }{
		{"x^2*y''+x*y'+x^2*y=0", "C1*besselj(0, x) + C2*bessely(0, x)", "x > 0"},
		{"x^2*y''+x*y'+(x^2-n^2)*y=0", "C1*besselj(n, x) + C2*bessely(n, x)", "x > 0"},
		{"x^2*y''+x*y'+(k^2*x^2-4)*y=0", "C1*besselj(2, k*x) + C2*bessely(2, k*x)", "x > 0, k != 0"},
		{"x^2*y''+x*y'-(x^2+1)*y=0", "C1*besseli(1, x) + C2*besselk(1, x)", "x > 0"},
		// multiples, and the general form
		{"y''+y'/x+y=0", "C1*besselj(0, x) + C2*bessely(0, x)", "x > 0"},
		{"(1+x)*(x^2*y''+x*y'+(x^2-9)*y)=0", "C1*besselj(3, x) + C2*bessely(3, x)", "x > 0"},
		{"x^2*y''+x*y'+(9*x^2-2)*y=0", "C1*besselj(sqrt(2), 3*x) + C2*bessely(sqrt(2), 3*x)", "x > 0"},
		{"x^2*y''+x*y'-(k^2*x^2+n^2)*y=0", "C1*besseli(n, k*x) + C2*besselk(n, k*x)", "x > 0, k != 0"},
		{"x^2*y''+x*y'+(k*x^2-n^2)*y=0", "C1*besselj(n, sqrt(k)*x) + C2*bessely(n, sqrt(k)*x)", "x > 0, k != 0"},
		{"x*y''-y'+x*y=0", "C1*x*besselj(1, x) + C2*x*bessely(1, x)", "x > 0"},
		{"x^2*y''+2*x*y'+(x^2-2)*y=0", "C1*besselj(3/2, x)/sqrt(x) + C2*bessely(3/2, x)/sqrt(x)", "x > 0"},
		{"y''-x*y=0", "C1*sqrt(x)*besseli(1/3, 2*x^(3/2)/3) + C2*sqrt(x)*besselk(1/3, 2*x^(3/2)/3)", "x > 0"},
	} {
		out := runBesselODE(t, tc.ode, "y", "x")
		if out.Status != "ok" || out.Result != tc.result || strings.Join(out.Conditions, ", ") != tc.conditions || strings.Join(out.Constants, ",") != "C1,C2" {
			t.Errorf("%s: %+v", tc.ode, out)
		}
	}
	for _, ode := range []string{"x*y''+y'+x*y=x", "x^2*y''+x*y'+(x^2+4)*y=0", "x^2*y''+x*y'+(x^2+x)*y=0"} {
		if out := runBesselODE(t, ode, "y", "x"); out.Status != "unsupported" || out.Error == "" {
			t.Errorf("%s: %+v", ode, out)
		}
	}
}

// TestBesselDSolveConditions compares the solution of an initial value problem with ndsolve.
func TestBesselDSolveConditions(t *testing.T) {
	for _, tc := range []struct {
		ode, start, value, slope string
		at                       float64
		want                     float64
	}{
		{"x^2*y''+x*y'+x^2*y=0", "1", "1", "0", 10, -0.263312655},
		{"x^2*y''+x*y'-(x^2+1)*y=0", "2", "1/2", "3", 3, math.NaN()},
		{"x^2*y''+x*y'+(4*x^2-9)*y=0", "1", "0", "1", 7, math.NaN()},
		{"y''-x*y=0", "1", "1", "2", 2, math.NaN()},
		{"x^2*y''+2*x*y'+(x^2-2)*y=0", "1", "1", "2", 6, math.NaN()},
		{"x*y''+y=0", "4", "1", "-1", 9, math.NaN()},
	} {
		conditions := []string{"--ic", "y(" + tc.start + ")=" + tc.value, "--ic", "y'(" + tc.start + ")=" + tc.slope}
		out := runBesselODE(t, append([]string{tc.ode, "y", "x"}, conditions...)...)
		if out.Status != "ok" || len(out.Constants) != 0 {
			t.Errorf("%s: %+v", tc.ode, out)
			continue
		}
		value := func(x float64) float64 {
			return real(algebraValue(t, out.Result, map[string]complex128{"x": complex(x, 0)}))
		}
		if got := value(tc.at); !math.IsNaN(tc.want) && math.Abs(got-tc.want) > 1e-9 {
			t.Errorf("%s: y(%v) = %v, want %v", tc.ode, tc.at, got, tc.want)
		}
		if got, want := value(tc.at), besselODENumeric(tc.ode, tc.start, tc.value, tc.slope, tc.at, t); math.Abs(got-want) > 1e-7*(1+math.Abs(want)) {
			t.Errorf("%s: y(%v) = %v from %s, numerically %v", tc.ode, tc.at, got, out.Result, want)
		}
	}
	for _, point := range []string{"0", "-1"} {
		if out := runBesselODE(t, "x^2*y''+x*y'+x^2*y=0", "y", "x", "--ic", "y("+point+")=1", "--ic", "y'("+point+")=0"); out.Status != "unsupported" || out.Error == "" {
			t.Errorf("conditions at %s: %+v", point, out)
		}
	}
}

// besselODENumeric is y(at) from ndsolve.
func besselODENumeric(ode, start, value, slope string, at float64, t *testing.T) float64 {
	t.Helper()
	run := runAlgebraJSON(t, "ndsolve", ode, "y", "x", start, strconv.FormatFloat(at, 'g', -1, 64),
		"--ic", "y("+start+")="+value, "--ic", "y'("+start+")="+slope, "--tolerance", "1e-11", "--output", "json")
	var out struct {
		Values map[string][]float64
	}
	if err := json.Unmarshal([]byte(run.raw), &out); err != nil || len(out.Values["y"]) == 0 {
		t.Fatalf("%s: %v\n%s", ode, err, run.raw)
	}
	return out.Values["y"][len(out.Values["y"])-1]
}
