package cmd

import (
	"encoding/json"
	"math"
	"strings"
	"testing"
)

func TestImpulseCommands(t *testing.T) {
	for _, c := range []struct {
		want, condition string
		args            []string
	}{
		{"heaviside(t - 1)*sin(t - 1)", "", []string{"dsolve", "x''+x=dirac(t-1)", "x", "t", "--ic", "x(0)=0", "--ic", "x'(0)=0"}},
		{"heaviside(t - a)*sin(t - a)", "", []string{"dsolve", "x''+x=dirac(t-a)", "x", "t", "--ic", "x(0)=0", "--ic", "x'(0)=0", "--assume", "a > 0"}},
		{"2*heaviside(t)*exp(-(1/2)*t)*sin((1/2)*sqrt(3)*t)/sqrt(3)", "conditions just before t = 0",
			[]string{"dsolve", "x''+x'+x=dirac(t)", "x", "t", "--ic", "x(0)=0", "--ic", "x'(0)=0"}},
		{"exp(-s*a)", "", []string{"laplace", "dirac(t-a)", "t", "s", "--assume", "a > 0"}},
		{"1", "", []string{"defint", "dirac(x)", "x", "--", "-1", "1"}},
		{"cos(1)", "", []string{"defint", "dirac(x-1)*cos(x)", "x", "0", "2"}},
		{"dirac(t - 1)", "", []string{"ilaplace", "exp(-s)", "s", "t"}},
	} {
		out := runAlgebraOK(t, append([]string{"--output", "json"}, c.args...)...)
		if out.Result != c.want {
			t.Errorf("%q: %s, want %s", c.args, out.Result, c.want)
		}
		if c.condition != "" && (len(out.Conditions) != 1 || out.Conditions[0] != c.condition) || c.condition == "" && len(out.Conditions) != 0 {
			t.Errorf("%q: conditions %q, want %q", c.args, out.Conditions, c.condition)
		}
	}
	for _, args := range [][]string{
		{"defint", "dirac(x)", "x", "0", "1"},
		{"laplace", "dirac(t-a)", "t", "s"},
		{"dsolve", "x''+y''=y", "x''+y''=x", "t", "--vars", "x,y"},
	} {
		if run := runAlgebraJSON(t, append([]string{"--output", "json"}, args...)...); run.obj.Status != "unsupported" || run.obj.Error == "" {
			t.Errorf("%q: %+v", args, run.obj)
		}
	}
}

// An impulse that integrate cannot use is declined; the input was read.
func TestIntegrateDeclinesImpulses(t *testing.T) {
	for _, expr := range []string{"dirac(x)/x", "dirac(x)^2", "dirac(x)*heaviside(x)", "sin(dirac(x))", "dirac(x)*bessely(0,x)"} {
		run := runAlgebraJSON(t, "integrate", expr, "x", "--output", "json")
		var out integrateJSON
		if err := json.Unmarshal([]byte(run.raw), &out); err != nil || out.Status != "unsupported" || out.Answer != "" || out.Error == "" {
			t.Errorf("%s: %v %s", expr, err, run.raw)
		}
	}
}

// TestImpulsesWithBesselFunctions: Bessel functions as factors of an impulse, and equations of Bessel
// functions that an impulse drives.
func TestImpulsesWithBesselFunctions(t *testing.T) {
	for _, c := range []struct{ expr, lower, upper, want string }{
		{"dirac(x-1)*besselj(0,x)", "0", "2", "besselj(0, 1)"},
		{"dirac(x)*besselj(0,x)", "-1", "1", "1"},
	} {
		if out := runAlgebraOK(t, "--output", "json", "defint", c.expr, "x", "--", c.lower, c.upper); out.Result != c.want {
			t.Errorf("%s: %s, want %s", c.expr, out.Result, c.want)
		}
	}
	// a*y''+... = dirac(x-p) at rest before p: y is 0 up to p, and y'(p) = 1/a(p) just after it, so
	// beyond p it is the solution of the equation without the impulse with these values.
	for _, c := range []struct{ left, p, slope string }{
		{"x^2*y''+x*y'+x^2*y", "2", "1/4"},
		{"x^2*y''+x*y'-(x^2+1)*y", "2", "1/4"},
		{"y''-x*y", "1", "1"},
	} {
		out := runBesselODE(t, c.left+"=dirac(x-"+c.p+")", "y", "x", "--ic", "y(1/2)=0", "--ic", "y'(1/2)=0")
		if out.Status != "ok" || len(out.Conditions) == 0 || out.Conditions[0] != "x > 0" {
			t.Errorf("%s: %+v", c.left, out)
			continue
		}
		step := "heaviside(x - " + c.p + ")"
		if !strings.Contains(out.Result, step) {
			t.Errorf("%s: no step in %s", c.left, out.Result)
		}
		value := func(x float64, side string) float64 { // side is the value of the step at x
			return real(algebraValue(t, strings.ReplaceAll(out.Result, step, side), map[string]complex128{"x": complex(x, 0)}))
		}
		if got := value(0.75, "0"); math.Abs(got) > 1e-12 {
			t.Errorf("%s: y(0.75) = %v before the impulse", c.left, got)
		}
		if got, want := value(3, "1"), besselODENumeric(c.left+"=0", c.p, "0", c.slope, 3, t); math.Abs(got-want) > 1e-7*(1+math.Abs(want)) {
			t.Errorf("%s: y(3) = %v from %s, numerically %v", c.left, got, out.Result, want)
		}
	}
	for _, args := range [][]string{
		{"defint", "dirac(x)*bessely(0,x)", "x", "--", "-1", "1"},
		{"dsolve", "x^2*y''+x*y'+x^2*y=dirac(x)", "y", "x"},
		{"dsolve", "x^2*y''+x*y'+x^2*y=dirac(x+1)", "y", "x"},
	} {
		if run := runAlgebraJSON(t, append([]string{"--output", "json"}, args...)...); run.obj.Status != "unsupported" || run.obj.Error == "" {
			t.Errorf("%q: %+v", args, run.obj)
		}
	}
}
