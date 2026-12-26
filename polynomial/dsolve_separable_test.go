package polynomial

import (
	"math"
	"math/cmplx"
	"slices"
	"testing"
)

// dsolveResidualAt puts y = solution into the equation at a few points, with the numbers of bind for the
// constants.
func dsolveResidualAt(t *testing.T, ode, y, variable, solution string, bind map[string]string) {
	t.Helper()
	residual, dep, err := dsolveResidual(ode, y, variable)
	if err != nil {
		t.Fatal(err)
	}
	if solution, err = SubsExprString(solution, bind); err != nil {
		t.Fatal(err)
	}
	if err := dsolveCheckSolution(residual, dep, variable, solution, nil); err != nil {
		t.Errorf("%s: %v", ode, err)
	}
}

// The half-angle form hid the two factors of these equations.
func TestDSolveSeparableCircular(t *testing.T) {
	ic := func(value string) []ODECondition { return []ODECondition{{0, "0", value}} }
	for _, c := range []struct {
		ode        string
		conditions []ODECondition
		want       string
		singular   []string
	}{
		{"y'=sin(t)*cos(y)", nil, "2*arctan(tanh((C1-cos(t))/2))", []string{"pi/2", "-pi/2"}},
		{"y'=sin(t)*sin(y)", nil, "2*arctan(C1*exp(-cos(t)))", []string{"0", "pi"}},
		{"y'=y^2*sin(t)*cos(t)", nil, "1/(C1-1/2*sin(t)^2)", []string{"0"}},
		{"y'=(1+y^2)*sin(t)*cos(t)", nil, "tan(C1+1/2*sin(t)^2)", nil},
		{"y'=cos(t)/cos(y)", nil, "arcsin(C1+sin(t))", nil},
		{"y'=sin(t)*cos(y)", ic("0"), "2*arctan(tanh((1-cos(t))/2))", nil},
		{"y'=sin(t)*cos(y)", ic("pi/2"), "pi/2", nil},
		{"y'=sin(t)*sin(y)", ic("0"), "0", nil},
		{"y'=y^2*sin(t)*cos(t)", ic("1"), "1/(1-1/2*sin(t)^2)", nil},
		// These were solved before: their text stays, and the constant solutions are new.
		{"y'=t*sin(y)", nil, "arctan(exp(1/2*t^2+C1))/(1/2)", []string{"0", "pi"}},
		{"y'=sin(t)*y^2", nil, "1/-((-cos(t)+C1))", []string{"0"}},
		{"y'=t*(y-1)*(y-2)", nil, "(exp(C1 + (1/2)*t^2) - 2)/(exp(C1 + (1/2)*t^2) - 1)", []string{"1", "2"}},
		{"y'=t*(1+y^2)", nil, "tan(1/2*t^2+C1)", nil},
	} {
		got, err := DSolveExplicitString(c.ode, "y", "t", c.conditions)
		if err != nil {
			t.Errorf("%s %v: %v", c.ode, c.conditions, err)
			continue
		}
		if len(got.Solutions) != 1 || got.Solutions[0] != c.want || !slices.Equal(got.Singular, c.singular) {
			t.Errorf("%s %v = %q, singular %q; want %q, %q", c.ode, c.conditions, got.Solutions, got.Singular, c.want, c.singular)
			continue
		}
		for _, c1 := range []string{"3/7", "-2/3", "5/2"} {
			dsolveResidualAt(t, c.ode, "y", "t", got.Solutions[0], map[string]string{"C1": c1})
		}
		for _, s := range got.Singular {
			dsolveResidualAt(t, c.ode, "y", "t", s, nil)
		}
	}
}

func TestDSolveRenamedConstant(t *testing.T) {
	for in, want := range map[string]string{
		"1/-((1/2*sin(t)^2+C1))":      "1/(C1-1/2*sin(t)^2)",
		"exp(-cos(t)+C1)":             "C1*exp(-cos(t))",
		"C1*sin(C1)":                  "C1*sin(C1)", // two places: left as it is
		"arctan(exp(t*2+C1))/(1/2)":   "2*arctan(C1*exp(2*t))",
		"exp(2*C1+t)":                 "exp(2*C1+t)", // a slope other than 1 and -1
		"sin(t)":                      "sin(t)",
		"tan(t - C1)":                 "tan(C1+t)",
		"1/(-(((1/2)*t - t^2 + C1)))": "1/(C1-1/2*t+t^2)",
	} {
		if got := dsolveRenamedConstant(in, "t"); got != want {
			t.Errorf("dsolveRenamedConstant(%q) = %q, want %q", in, got, want)
		}
	}
	// log(sec(u) + tan(u)) = r is undone by u = 2*arctan(tanh(r/2)).
	for _, u := range []float64{-1.2, -0.3, 0.4, 1.5} {
		r := math.Log(1/math.Cos(u) + math.Tan(u))
		if d := cmplx.Abs(complex(2*math.Atan(math.Tanh(r/2))-u, 0)); d > 1e-12 {
			t.Errorf("u = %v: off by %v", u, d)
		}
	}
}
