package polynomial

import (
	"math"
	"strings"
	"testing"
)

func TestDSolveUnknownFunctions(t *testing.T) {
	from0 := []ODECondition{{0, "0", "y0"}}
	for _, c := range []struct {
		ode        string
		conditions []ODECondition
		want       string
	}{
		{"y'+p(t)*y=q(t)", nil, "exp(-int(p(t), t))*(C1 + int(q(t)*exp(int(p(t), t)), t))"},
		{"y'+p(t)*y=0", nil, "C1*exp(-int(p(t), t))"},
		{"y'+t*y=q(t)", nil, "exp(-1/2*t^2)*(C1 + int(q(t)*exp(1/2*t^2), t))"},
		{"y'=q(t)", nil, "C1 + int(q(t), t)"},
		{"t*y'+y=q(t)", nil, "(1/t)*(C1 + int(q(t), t))"},
		{"y'+p(t)*y=q(t)", from0, "exp(-int(p(s), s, 0, t))*(y0 + int(q(tau)*exp(int(p(s), s, 0, tau)), tau, 0, t))"},
		{"y'+p(t)*y=0", from0, "y0*exp(-int(p(s), s, 0, t))"},
		{"y'+t*y=q(t)", from0, "exp(-1/2*t^2)*(y0 + int(q(tau)*exp(1/2*tau^2), tau, 0, t))"},
		{"y'+t*y=q(t)", []ODECondition{{0, "0", "0"}}, "exp(-1/2*t^2)*int(q(tau)*exp(1/2*tau^2), tau, 0, t)"},
		{"y'+s*y=q(t)*tau", from0, "exp(-s*t)*(y0 + int(tau*q(sigma)*exp(s*sigma), sigma, 0, t))"}, // names in use
	} {
		got, err := DSolveExplicitString(c.ode, "y", "t", c.conditions)
		if err != nil {
			t.Errorf("%s: %v", c.ode, err)
			continue
		}
		if len(got.Solutions) != 1 || got.Solutions[0] != c.want {
			t.Errorf("%s %v = %q; want %q", c.ode, c.conditions, got.Solutions, c.want)
		}
	}
}

func TestDSolveUnknownFunctionsDeclines(t *testing.T) {
	for _, c := range []struct {
		ode, reason string
		conditions  []ODECondition
	}{
		{"t*y'+y=q(t)", "singular", []ODECondition{{0, "0", "1"}}},
		{"y'+p(t)*y=q(t)", "only a condition on y itself", []ODECondition{{1, "0", "1"}}},
		{"y'+p(t)*y=q(t)", "1 arbitrary constant", []ODECondition{{0, "0", "1"}, {0, "1", "1"}}},
		{"y'+p(t)*y^2=q(t)", "", nil},
		{"y''+p(t)*y=0", "", nil},
	} {
		got, err := DSolveExplicitString(c.ode, "y", "t", c.conditions)
		if err == nil || !strings.Contains(err.Error(), c.reason) {
			t.Errorf("%s: %+v, %v", c.ode, got, err)
		}
	}
}

// The check of a solution with integrals rejects a wrong one.
func TestDSolveIntegralSolutionIsChecked(t *testing.T) {
	residual, dep, err := dsolveResidual("y'+p(t)*y=q(t)", "y", "t")
	if err != nil {
		t.Fatal(err)
	}
	for solution, valid := range map[string]bool{
		"exp(-int(p(t), t))*(C1 + int(q(t)*exp(int(p(t), t)), t))": true,
		"exp(int(p(t), t))*(C1 + int(q(t)*exp(int(p(t), t)), t))":  false,
		"exp(-int(p(t), t))*(C1 + int(q(t), t))":                   false,
	} {
		if err := dsolveCheckIntegralSolution(residual, dep, "t", solution, nil); (err == nil) != valid {
			t.Errorf("%s: %v", solution, err)
		}
	}
}

// With p = 1/(1+t^2) and q = cos(t) in place of the names, the solution agrees with a numerical one.
func TestDSolveUnknownFunctionsNumerically(t *testing.T) {
	p, q := func(t float64) float64 { return 1 / (1 + t*t) }, math.Cos
	simpson := func(f func(float64) float64, b float64) float64 {
		const n = 200
		sum := f(0) + f(b)
		for i := 1; i < n; i++ {
			sum += float64(2+2*(i%2)) * f(b*float64(i)/n)
		}
		return sum * b / (3 * n)
	}
	const y0 = 0.7
	formula := func(t float64) float64 { // the sixth row above
		return math.Exp(-simpson(p, t)) * (y0 + simpson(func(tau float64) float64 { return q(tau) * math.Exp(simpson(p, tau)) }, t))
	}
	x, y, h := 0.0, y0, 1e-3
	slope := func(x, y float64) float64 { return q(x) - p(x)*y }
	for range 1500 {
		k1 := slope(x, y)
		k2 := slope(x+h/2, y+h/2*k1)
		k3 := slope(x+h/2, y+h/2*k2)
		k4 := slope(x+h, y+h*k3)
		x, y = x+h, y+h/6*(k1+2*k2+2*k3+k4)
	}
	if d := math.Abs(formula(x) - y); d > 1e-8 {
		t.Errorf("differs by %g", d)
	}
}
