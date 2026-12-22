package cmd

import (
	"math"
	"strings"
	"testing"
)

func TestNIntegrateCLI(t *testing.T) {
	cases := []struct {
		args []string
		want float64
	}{
		{[]string{"nintegrate", "exp(-x^2)", "x", "0", "1"}, 0.7468241328124271},
		{[]string{"nint", "exp(-x^2)", "x", "0", "1"}, 0.7468241328124271}, // the alias
		{[]string{"nintegrate", "sin(x)/x", "x", "0", "1"}, 0.9460830703671830},
		{[]string{"nintegrate", "cos(x)", "x", "0", "pi/2"}, 1},
		// A negative bound after "--", flags after it.
		{[]string{"nintegrate", "exp(x)", "x", "--", "-1", "1"}, math.E - 1/math.E},
		{[]string{"nintegrate", "--", "-x^2", "x", "-1", "2"}, -3},
		{[]string{"nintegrate", "Si(x)", "x", "0", "1"}, 0.9460830703671830 + math.Cos(1) - 1},
	}
	for _, c := range cases {
		out, run := runNumericJSON(t, c.args...)
		if run.err != nil || out.Status != "ok" || out.Command != "nintegrate" {
			t.Errorf("%v: %s (%v)", c.args, run.raw, run.err)
			continue
		}
		if out.Value == nil || out.ErrorEstimate == nil || out.Evaluations == nil || out.Method != "adaptive-gauss-kronrod-7-15" {
			t.Errorf("%v: missing fields: %s", c.args, run.raw)
			continue
		}
		// The printed value is the computed one rounded to the digits its estimate supports, so it
		// is within ten estimates of the exact integral.
		if diff := math.Abs(*out.Value - c.want); diff > 10**out.ErrorEstimate {
			t.Errorf("%v: got %v, want %v, estimate %v", c.args, *out.Value, c.want, *out.ErrorEstimate)
		}
		if *out.ErrorEstimate <= 0 || *out.ErrorEstimate > 1e-11 || *out.Evaluations < 15 {
			t.Errorf("%v: estimate %v, %d evaluations", c.args, *out.ErrorEstimate, *out.Evaluations)
		}
		if parseFloatText(t, out.Result) != *out.Value {
			t.Errorf("%v: result %q and value %v differ", c.args, out.Result, *out.Value)
		}
		// No digit beyond what the estimate supports, and never more than a float64 carries.
		digits := len(strings.TrimLeft(strings.NewReplacer("-", "", ".", "").Replace(strings.SplitN(out.Result, "e", 2)[0]), "0"))
		if allowed := int(math.Ceil(math.Log10(math.Abs(*out.Value) / *out.ErrorEstimate))) + 1; digits > 17 || digits > allowed {
			t.Errorf("%v: %q has %d digits, the estimate %v supports %d", c.args, out.Result, digits, *out.ErrorEstimate, allowed)
		}
		if out.Iterations != nil || out.Residual != nil || out.Converged != nil || out.Roots != nil || out.Solutions != nil {
			t.Errorf("%v: fields of nsolve in the output: %s", c.args, run.raw)
		}
	}

	// exp(-x^2)*cos(x^3) from 0 to pi^(1/3): the engine's own check of this value is
	// TestNIntegrateAgainstSimpson in polynomial.
	out, run := runNumericJSON(t, "nintegrate", "exp(-x^2)*cos(x^3)", "x", "0", "pi^(1/3)")
	if run.err != nil || out.Status != "ok" || out.Value == nil || math.Abs(*out.Value-0.7015656956329421) > 1e-13 {
		t.Errorf("exp(-x^2)*cos(x^3): %s (%v)", run.raw, run.err)
	}
	if got := runNumericText(t, "nintegrate", "x^2", "x", "0", "3"); parseFloatText(t, got) != 9 {
		t.Errorf("text output: %q", got)
	}
}

// A divergent integral, a complex-valued integrand and a computation past its time limit are declined: status
// "unsupported", a reason, and no number anywhere in the object.
func TestNIntegrateCLIDeclinesAndErrors(t *testing.T) {
	for _, args := range [][]string{
		{"nintegrate", "1/x", "x", "--", "-1", "1"},
		{"nintegrate", "1/x", "x", "--", "-1", "2"},
		{"nintegrate", "1/x", "x", "0", "1"},
		{"nintegrate", "tan(x)", "x", "0", "2"},
		{"nintegrate", "1/(x-1/3)^2", "x", "0", "1"},
		{"nintegrate", "sqrt(x)", "x", "--", "-1", "1"},
		{"nintegrate", "sin(x)/x", "x", "0", "oo"},
		{"nintegrate", "1/(x+y)^2", "x", "0", "1", "y", "0", "1"},
		{"nintegrate", "sqrt(x-y)", "x", "0", "1", "y", "0", "1"},
		{"nintegrate", "sin(10^6*x*y*z)", "x", "0", "1", "y", "0", "1", "z", "0", "1", "--time-limit", "50ms"},
		{"nintegrate", "exp(x)", "x", "0", "1", "--time-limit", "1ns"},
	} {
		out, run := runNumericJSON(t, args...)
		if run.err != nil || out.Status != "unsupported" || out.Error == "" || out.Result != "" || out.Value != nil || out.ErrorEstimate != nil || out.Evaluations != nil || out.Method != "" {
			t.Errorf("%v: want it declined without a number, got %s (%v)", args, run.raw, run.err)
		}
	}
	for _, args := range [][]string{
		{"nintegrate", "x^2", "x", "0"},
		{"nintegrate", "x^2", "2*x", "0", "1"},
		{"nintegrate", "x^(", "x", "0", "1"},
		{"nintegrate", "a*x", "x", "0", "1"},
		{"nintegrate", "x", "x", "a", "1"},
		{"nintegrate", "x", "x", "0", "1+"},
		{"nintegrate", "x*y", "x", "0", "1", "y"},
		{"nintegrate", "x*y", "x", "0", "1", "y", "0", "x"},
		{"nintegrate", "x*y", "x", "0", "1", "x", "0", "1"},
	} {
		out, run := runNumericJSON(t, args...)
		if run.err == nil || out.Status != "error" || out.Error == "" || strings.Contains(run.raw, "Usage:") {
			t.Errorf("%v: want status error, got %s (%v)", args, run.raw, run.err)
		}
	}
}

// Several variables and infinite bounds, with the fields of one variable.
func TestNIntegrateCLIMultiple(t *testing.T) {
	const transformed, iterated = "transformed-adaptive-gauss-kronrod-10-21", "iterated-adaptive-gauss-kronrod-10-21"
	for _, c := range []struct {
		method string
		want   float64
		args   []string
	}{
		{transformed, math.Sqrt(math.Pi), []string{"exp(-x^2)", "x", "--", "-oo", "oo"}},
		{iterated, 15.5091557700046, []string{"exp(sin(x*y))", "x", "0", "pi", "y", "0", "pi"}},
		{iterated, 0.8, []string{"3*x^2+y^3", "y", "0", "x", "x", "0", "1"}},
		{iterated, 0.25, []string{"x*y*exp(-x^2-y^2)", "x", "0", "oo", "y", "0", "oo"}},
		{iterated, 4 * math.Pi / 3, []string{"1", "z", "--", "-sqrt(1-x^2-y^2)", "sqrt(1-x^2-y^2)", "y", "-sqrt(1-x^2)", "sqrt(1-x^2)", "x", "-1", "1"}},
	} {
		out, run := runNumericJSON(t, append([]string{"nintegrate"}, c.args...)...)
		if run.err != nil || out.Status != "ok" || out.Value == nil || out.ErrorEstimate == nil || out.Evaluations == nil {
			t.Errorf("%v: %s (%v)", c.args, run.raw, run.err)
			continue
		}
		if math.Abs(*out.Value-c.want) > 10**out.ErrorEstimate || *out.ErrorEstimate > 1e-7 || out.Method != c.method {
			t.Errorf("%v: want %v by %s, got %s", c.args, c.want, c.method, run.raw)
		}
		if parseFloatText(t, out.Result) != *out.Value {
			t.Errorf("%v: result %q and value %v differ", c.args, out.Result, *out.Value)
		}
	}
}

func TestNIntegrateCLIHelp(t *testing.T) {
	help := runNumericText(t, "nintegrate", "--help")
	for _, want := range []string{"nint", "float64", "256-bit", "error_estimate", "evaluations", "--time-limit", "1/x on -1..1"} {
		if !strings.Contains(help, want) {
			t.Errorf("nintegrate --help does not mention %q", want)
		}
	}
}

func TestNumericValueText(t *testing.T) {
	for _, c := range []struct {
		value, estimate float64
		want            string
	}{
		{0.7468241328124271, 8.3e-15, "0.746824132812427"},
		{0.7468241328124271, 1e-18, "0.7468241328124271"},
		{0.7468241328124271, 0, "0.7468241328124271"},
		{1.9999999999998, 1.9e-12, "1.9999999999998"},
		{123.456789, 0.02, "123.46"},
		{3e-17, 5e-17, "3e-17"},
		{0, 1e-14, "0"},
	} {
		if got := numericValueText(c.value, c.estimate); got != c.want {
			t.Errorf("numericValueText(%v, %v) = %q, want %q", c.value, c.estimate, got, c.want)
		}
	}
	for _, c := range []struct {
		estimate float64
		want     string
	}{{8.31e-15, "8.4e-15"}, {8.3e-15, "8.3e-15"}, {1.11e-14, "1.2e-14"}, {9.96e-13, "1.0e-12"}, {0, "0"}} {
		if got := errorEstimateText(c.estimate); got != c.want {
			t.Errorf("errorEstimateText(%v) = %q, want %q", c.estimate, got, c.want)
		}
	}
}
