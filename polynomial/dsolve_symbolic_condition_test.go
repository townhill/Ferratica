package polynomial

import (
	"slices"
	"testing"
)

func TestDSolveConditionsWithSymbols(t *testing.T) {
	for _, c := range []struct {
		ode, point, value, want string
		needs                   []string
	}{
		{"y'=a*y*(1-y/k)", "0", "y0", "y0*k*exp(t*a)/(k - y0 + y0*exp(t*a))", []string{"k != 0", "k - y0 + y0*exp(t*a) != 0"}},
		{"y'=y*(1-y)", "0", "y0", "y0*exp(t)/(1 - y0 + y0*exp(t))", []string{"1 - y0 + y0*exp(t) != 0"}},
		{"y'=t*y^2", "0", "y0", "-2*y0/(-2 + y0*t^2)", []string{"-2 + y0*t^2 != 0"}},
		{"y'=y^2/(k-1)", "0", "y0", "(y0*k - y0)/(k - 1 - y0*t)", []string{"k - 1 != 0", "k - 1 - y0*t != 0"}},
		{"y'=a*y", "0", "y0", "y0/exp(-t*a)", nil}, // as before
	} {
		got, err := DSolveExplicitString(c.ode, "y", "t", []ODECondition{{0, c.point, c.value}})
		if err != nil {
			t.Errorf("%s: %v", c.ode, err)
			continue
		}
		if len(got.Solutions) != 1 || got.Solutions[0] != c.want || !slices.Equal(got.ValidWhere, c.needs) {
			t.Errorf("%s = %q where %q; want %q where %q", c.ode, got.Solutions, got.ValidWhere, c.want, c.needs)
			continue
		}
		// With numbers for the symbols it is a solution, and it has the value y0 at 0.
		for _, bind := range []map[string]string{{"y0": "2/5", "a": "3/2", "k": "7/3"}, {"y0": "-3/4", "a": "-2/3", "k": "5"}, {"y0": "0", "a": "1", "k": "-2"}} {
			equation := c.ode
			for name, value := range bind {
				equation = substituteNameInEquation(equation, name, value)
			}
			dsolveResidualAt(t, equation, "y", "t", got.Solutions[0], bind)
			at, err := SubsExprString(got.Solutions[0], map[string]string{"t": "0"})
			if err == nil {
				at, err = SubsExprString(at, bind)
			}
			if err != nil || !symbolicIsZero("("+at+")-("+bind["y0"]+")") {
				t.Errorf("%s with %v is %s at 0 (%v)", c.ode, bind, at, err)
			}
		}
	}
}

// substituteNameInEquation replaces a symbol in both sides of an equation that is written with y'.
func substituteNameInEquation(equation, name, value string) string {
	out := ""
	for i := 0; i < len(equation); i++ {
		word := func(j int) bool {
			return j >= 0 && j < len(equation) && (equation[j] >= 'a' && equation[j] <= 'z' || equation[j] >= '0' && equation[j] <= '9')
		}
		if i+len(name) <= len(equation) && equation[i:i+len(name)] == name && !word(i-1) && !word(i+len(name)) {
			out += "(" + value + ")"
			i += len(name) - 1
			continue
		}
		out += equation[i : i+1]
	}
	return out
}

// sqrt(t^2 + y0^2) is y0 at 0 only for y0 > 0, so the answer is the implicit solution.
func TestDSolveSymbolicConditionHoldsForBothSigns(t *testing.T) {
	got, err := DSolveExplicitString("y'=t/y", "y", "t", []ODECondition{{0, "0", "y0"}})
	if err != nil || got.Implicit != "1/2*y^2 = 1/2*t^2 + 1/2*y0^2" {
		t.Errorf("%+v, %v", got, err)
	}
	if got, err := DSolveExplicitString("y'=y^3-y", "y", "t", []ODECondition{{0, "0", "y0"}}); err == nil {
		t.Errorf("%+v", got)
	}
}
