package polynomial

import (
	"math"
	"slices"
	"strings"
	"testing"
)

func TestDSolveImplicitSolutions(t *testing.T) {
	at := func(point, value string) []ODECondition { return []ODECondition{{0, point, value}} }
	for _, c := range []struct {
		ode, variable string
		conditions    []ODECondition
		want          string
		singular      []string
	}{
		{"y'=t^2/(1+y^4)", "t", nil, "1/5*y^5 + y = 1/3*t^3 + C1", nil},
		{"2*x*y+(x^2+cos(y))*y'=0", "x", nil, "sin(y) + y*x^2 = C1", nil},
		{"cos(x)+2*x*exp(y)+(sin(y)+x^2*exp(y)-1)*y'=0", "x", nil, "sin(x) - cos(y) + exp(y)*x^2 - y = C1", nil},
		{"y'=t^2/(1+y^4)", "t", at("0", "1"), "1/5*y^5 + y = 1/3*t^3 + 6/5", nil},
		{"y'=t^2/(1+y^4)", "t", at("0", "y0"), "1/5*y^5 + y = 1/3*t^3 + 1/5*y0^5 + y0", nil},
		{"2*x*y+(x^2+cos(y))*y'=0", "x", at("1", "0"), "sin(y) + y*x^2 = 0", nil},
		{"y'=t/(y+exp(y))", "t", nil, "exp(y) + 1/2*y^2 = 1/2*t^2 + C1", nil},
		{"y'=t*y/(1+y*exp(y))", "t", nil, "exp(y) + log(y) = 1/2*t^2 + C1", []string{"0"}},
	} {
		got, err := DSolveExplicitString(c.ode, "y", c.variable, c.conditions)
		if err != nil {
			t.Errorf("%s: %v", c.ode, err)
			continue
		}
		if got.Implicit != c.want || len(got.Solutions) != 0 || !slices.Equal(got.Singular, c.singular) {
			t.Errorf("%s %v: implicit %q, solutions %q, singular %q; want %q, none, %q", c.ode, c.conditions, got.Implicit, got.Solutions, got.Singular, c.want, c.singular)
		}
		if open := strings.Contains(got.Implicit, "C1"); open != (len(got.Constants) == 1) {
			t.Errorf("%s: constants %q of %q", c.ode, got.Constants, got.Implicit)
		}
	}
}

// Along a numerical solution of the equation the implicit solution keeps its constant.
func TestDSolveImplicitAlongASolution(t *testing.T) {
	for _, c := range []struct {
		ode   string
		slope func(x, y float64) float64
		side  func(x, y float64) float64 // the implicit solution as G(x, y) = C1
	}{
		{"y'=t^2/(1+y^4)", func(x, y float64) float64 { return x * x / (1 + math.Pow(y, 4)) },
			func(x, y float64) float64 { return math.Pow(y, 5)/5 + y - x*x*x/3 }},
		{"2*x*y+(x^2+cos(y))*y'=0", func(x, y float64) float64 { return -2 * x * y / (x*x + math.Cos(y)) },
			func(x, y float64) float64 { return math.Sin(y) + y*x*x }},
		{"cos(x)+2*x*exp(y)+(sin(y)+x^2*exp(y)-1)*y'=0",
			func(x, y float64) float64 {
				return -(math.Cos(x) + 2*x*math.Exp(y)) / (math.Sin(y) + x*x*math.Exp(y) - 1)
			},
			func(x, y float64) float64 { return math.Sin(x) - math.Cos(y) + math.Exp(y)*x*x - y }},
	} {
		x, y, h := 0.0, -1.0, 1e-3
		start := c.side(x, y)
		for range 400 { // Runge-Kutta
			k1 := c.slope(x, y)
			k2 := c.slope(x+h/2, y+h/2*k1)
			k3 := c.slope(x+h/2, y+h/2*k2)
			k4 := c.slope(x+h, y+h*k3)
			x, y = x+h, y+h/6*(k1+2*k2+2*k3+k4)
		}
		if d := math.Abs(c.side(x, y) - start); d > 1e-9 {
			t.Errorf("%s: the constant drifts by %g", c.ode, d)
		}
	}
}

// An equation that does not follow from the differential equation is not printed.
func TestDSolveImplicitIsChecked(t *testing.T) {
	residual, dep, err := dsolveResidual("y'=t^2/(1+y^4)", "y", "t")
	if err != nil {
		t.Fatal(err)
	}
	for _, wrong := range []string{"1/5*y^5 + y = 1/2*t^3 + C1", "1/5*y^5 - y = 1/3*t^3 + C1", "int(1/y, y) = t + C1", "y^5 = C1*t"} {
		if got, err := dsolveImplicitSolution(residual, dep, "t", wrong, nil); err == nil {
			t.Errorf("%s was accepted as %s", wrong, got)
		}
	}
	for _, conditions := range [][]ODECondition{{{1, "0", "1"}}, {{0, "0", "1"}, {0, "1", "1"}}} {
		if got, err := DSolveExplicitString("y'=t^2/(1+y^4)", "y", "t", conditions); err == nil {
			t.Errorf("%v: %+v", conditions, got)
		}
	}
}

// A condition gives the constant only when a solution of the equation passes through its point.
func TestDSolveImplicitConditionPoint(t *testing.T) {
	for _, c := range []struct{ ode, variable, point, value, want, declined string }{
		{"(y^4+y^2)*y'=1", "t", "0", "1", "1/5*y^5 - t + 1/3*y^3 = 8/15", ""},
		{"(y^4+y^2)*y'=1", "t", "0", "y0", "1/5*y^5 - t + 1/3*y^3 = 1/5*y0^5 + 1/3*y0^3", ""},
		{"(y^4+y^2+a)*y'=1", "t", "0", "0", "y*a - t + 1/5*y^5 + 1/3*y^3 = 0", ""},
		{"(y^4+y^2)*y'=1", "t", "0", "0", "", "no differentiable solution"}, // the equation reads 0 = 1 there
		{"y'=1/(y^4+y^2)", "t", "2", "0", "", "no differentiable solution"},
		{"(y^4+y^2)*y'=t", "t", "0", "0", "", "was not decided"},
		{"2*x*y+(x^2+cos(y))*y'=0", "x", "0", "pi/2", "", "was not decided"},
		{"(1+y^4)*y'=1/sqrt(t)", "t", "0", "0", "", "not defined at"},
	} {
		got, err := DSolveExplicitString(c.ode, "y", c.variable, []ODECondition{{0, c.point, c.value}})
		switch {
		case c.declined != "":
			if err == nil || !strings.Contains(err.Error(), c.declined) {
				t.Errorf("%s, y(%s) = %s: %+v, error %v; want one with %q", c.ode, c.point, c.value, got, err, c.declined)
			}
		case err != nil:
			t.Errorf("%s, y(%s) = %s: %v", c.ode, c.point, c.value, err)
		case got.Implicit != c.want:
			t.Errorf("%s, y(%s) = %s: %q, want %q", c.ode, c.point, c.value, got.Implicit, c.want)
		}
	}
}
