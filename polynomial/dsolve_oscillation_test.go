package polynomial

import (
	"math"
	"testing"
	"time"
)

func TestDSolveOscillations(t *testing.T) {
	atRest := []ODECondition{{0, "0", "0"}, {1, "0", "0"}}
	for _, c := range []struct {
		ode        string
		conditions []ODECondition
		want       string
	}{
		{"x''+2^2*x=cos(t)", nil, "C1*cos(2*t) + C2*sin(2*t) + 1/3*cos(t)"},
		{"x''+2^2*x=0", nil, "C1*cos(2*t) + C2*sin(2*t)"},
		{"x''+3599*x=2*cos(59*t)", nil, "C1*cos(sqrt(3599)*t) + C2*sin(sqrt(3599)*t) + 1/59*cos(59*t)"},
		{"x''+400*x=2*cos(19*t)", nil, "C1*cos(20*t) + C2*sin(20*t) + 2/39*cos(19*t)"},
		{"x''+3600*x=2*cos(59*t)", nil, "C1*cos(60*t) + C2*sin(60*t) + 2/119*cos(59*t)"},
		{"x''+3600*x=2*cos(60*t)", nil, "C1*cos(60*t) + C2*sin(60*t) + 1/60*t*sin(60*t)"}, // resonance, as before
		{"x''+6000^2*x=2*cos(5991.62*t)", atRest, "5000/251224439*cos(299581/50*t) - 5000/251224439*cos(6000*t)"},
		{"x''+3600*x=sin(60*t)*cos(59*t)", nil, "C1*cos(60*t) + C2*sin(60*t) + 1/7198*sin(t) - 1/21122*sin(119*t)"},
		{"x''+12*x=0", nil, "C1*cos(2*sqrt(3)*t) + C2*sin(2*sqrt(3)*t)"},
		{"x''+x'+x=0", nil, "C1*exp((-1/2)*t)*cos(sqrt(3)/2*t) + C2*exp((-1/2)*t)*sin(sqrt(3)/2*t)"}, // as before
	} {
		start := time.Now()
		got, err := DSolveExplicitString(c.ode, "x", "t", c.conditions)
		if err != nil {
			t.Errorf("%s: %v", c.ode, err)
			continue
		}
		if took := time.Since(start); took > 5*time.Second { // well under a second on its own
			t.Errorf("%s took %v", c.ode, took)
		}
		if len(got.Solutions) != 1 {
			t.Errorf("%s: %q", c.ode, got.Solutions)
			continue
		}
		if plainForm(got.Solutions[0]) != plainForm(c.want) {
			t.Errorf("%s = %q; want %q", c.ode, got.Solutions[0], c.want)
		}
		dsolveResidualAt(t, c.ode, "x", "t", got.Solutions[0], map[string]string{"C1": "3/7", "C2": "-5/4"})
	}
	// The amplitude of the book's 6.14 is 2/(6000^2 - 5991.62^2).
	if want := 2 / (6000.0*6000 - 5991.62*5991.62); math.Abs(5000.0/251224439-want) > 1e-15 {
		t.Errorf("5000/251224439 is not %g", want)
	}
}
