package cmd

import (
	"encoding/json"
	"math"
	"strconv"
	"strings"
	"testing"
)

// Integrals with Bessel functions at the command line.

func besselIntegrate(t *testing.T, expr string) integrateJSON {
	t.Helper()
	run := runAlgebraJSON(t, "integrate", expr, "x", "--output", "json")
	var out integrateJSON
	if err := json.Unmarshal([]byte(run.raw), &out); err != nil {
		t.Fatalf("%s: %v\n%s", expr, err, run.raw)
	}
	return out
}

func TestBesselIntegrateCLI(t *testing.T) {
	for _, tc := range []struct{ expr, answer, conditions string }{
		{"besselj(1,x)", "-besselj(0, x)", ""},
		{"x*besselj(0,x)", "x*besselj(1, x)", ""},
		{"x^3*besselj(2,x)", "x^3*besselj(3, x)", ""},
		{"x*besselj(0,k*x)", "x*besselj(1, k*x)/k", "k != 0"},
		{"x*besselj(0,k*x)^2", "(x^2*(besselj(0, k*x)^2 + besselj(1, k*x)^2))/2", ""},
		{"[x*besselj(0,k*x),x]", "[x*besselj(1, k*x)/k, (1/2)*x^2]", "k != 0"},
	} {
		out := besselIntegrate(t, tc.expr)
		if out.Status != "antiderivative" || out.Answer != tc.answer || !out.Verified || strings.Join(out.Conditions, ", ") != tc.conditions ||
			out.Semantics != "certified_special_function" || len(out.Conditions) != len(out.ConditionsLaTeX) {
			t.Errorf("%s: %+v", tc.expr, out)
		}
	}
	// Parameters with the names that the integrator gives to its own symbols.
	for _, tc := range []struct{ expr, answer string }{
		{"besselConstant*x*besselj(0,2)", "(besselConstant*besselj(0, 2))/2*x^2"},
		{"besselConstant1*x*besselj(0,2)", "(besselConstant1*besselj(0, 2))/2*x^2"},
		{"besselConstant*x*besselj(0,2)*besselj(0,x)", ""},
		{"besselConstant1*x*besselj(0,2)*bessely(1,3)", ""},
		{"besselArgument*besselj(1,2*x+3)", "-besselArgument*besselj(0, 2*x+3)/2"},
	} {
		out := besselIntegrate(t, tc.expr)
		if out.Status != "antiderivative" || !out.Verified || tc.answer != "" && out.Answer != tc.answer {
			t.Errorf("%s: %+v", tc.expr, out)
		}
		if name := tc.expr[:strings.Index(tc.expr, "*")]; !strings.Contains(out.Answer, name) {
			t.Errorf("%s: the parameter is not in %s", tc.expr, out.Answer)
		}
	}
	if out := besselIntegrate(t, "besselj(0,2)*x"); out.Status != "antiderivative" || out.Semantics != "proved_elementary" {
		t.Errorf("a constant factor: %+v", out)
	}
	for _, expr := range []string{"besselj(0,x)", "sin(x)*besselj(0,x)", "besselj(x,1)"} {
		if out := besselIntegrate(t, expr); out.Status != "unsupported" || out.Answer != "" || !strings.Contains(out.Error, "no antiderivative was found") {
			t.Errorf("%s: %+v", expr, out)
		}
	}
	if out := besselIntegrate(t, "besselj(1,x)*("); out.Status != "error" {
		t.Errorf("input that cannot be read: %+v", out)
	}
}

func TestBesselDefintCLI(t *testing.T) {
	for _, tc := range []struct {
		expr, lower, upper, result string
		value                      float64 // of the task, or 0
	}{
		{"x*besselj(0,x)", "0", "1", "besselj(1, 1)", 0.440050585745},
		{"besselj(1,x)", "0", "1", "1 - besselj(0, 1)", 0.234802313442},
		{"x*besselj(0,besselj_zero(0,1)*x)^2", "0", "1", "", 0},
		{"x*bessely(0,x)", "0", "1", "2/pi + bessely(1, 1)", 0},
		{"x^2*bessely(1,x)", "0", "2", "", 0}, {"x^3*besselk(2,x)", "0", "3", "", 0},
		{"x*besselk(0,x)", "0", "1", "1 - besselk(1, 1)", 0}, {"x*besseli(0,x)", "0", "2", "2*besseli(1, 2)", 0},
		{"x^3*besselj(0,2*x)", "0", "3", "", 0}, {"besselj(1,sqrt(x))/sqrt(x)", "0", "4", "", 0}, {"besselj(2,x)/x", "0", "3", "", 0},
		{"x*besselj(2,x)^2", "0", "5", "", 0}, {"bessely(1,x)", "1", "3", "", 0}, {"besselj(1,x)+x", "-1", "2", "", 0},
		{"besselj(3/2,x)*x^(-1/2)", "1", "4", "", 0},
	} {
		out := runDefint(t, "--", tc.expr, "x", tc.lower, tc.upper)
		if out.Status != "ok" || out.Value == nil || tc.result != "" && out.Result != tc.result {
			t.Errorf("%s from %s to %s: %+v", tc.expr, tc.lower, tc.upper, out)
			continue
		}
		got, _ := strconv.ParseFloat(out.Value.Re, 64)
		if tc.value != 0 && math.Abs(got-tc.value) > 1e-11 {
			t.Errorf("%s: %v, want %v", tc.expr, got, tc.value)
		}
		run := runAlgebraJSON(t, "nintegrate", "--output", "json", "--", tc.expr, "x", tc.lower, tc.upper)
		var numeric struct{ Value any }
		if err := json.Unmarshal([]byte(run.raw), &numeric); err != nil {
			t.Fatalf("%v\n%s", err, run.raw)
		}
		want, isNumber := numeric.Value.(float64)
		if !isNumber || math.Abs(got-want) > 1e-9*(1+math.Abs(want)) {
			t.Errorf("%s from %s to %s: %v, nintegrate has %v", tc.expr, tc.lower, tc.upper, got, numeric.Value)
		}
	}
	for _, tc := range [][4]string{
		{"besselj(1,x)", "0", "oo", "1"}, {"x*besselk(0,x)", "0", "oo", "1"}, {"besselk(1,x)", "1", "oo", "besselk(0, 1)"},
		{"besselk(1,x)", "0", "1", "oo"}, {"besselj(1,x)", "0", "a", "1 - besselj(0, a)"}, {"x*besselj(0,k*x)", "0", "1", "besselj(1, k)/k"},
	} {
		if out := runDefint(t, tc[0], "x", tc[1], tc[2]); out.Status != "ok" || out.Result != tc[3] {
			t.Errorf("%v: %+v", tc, out)
		}
	}
	for _, tc := range [][3]string{{"besselj(0,x)", "0", "1"}, {"x*besselj(0,x)", "0", "oo"}, {"besselj(0,sin(x))", "0", "1"}} {
		if out := runDefint(t, tc[0], "x", tc[1], tc[2]); out.Status != "unsupported" || out.Error == "" || out.Result != "" {
			t.Errorf("%v: %+v", tc, out)
		}
	}
}
