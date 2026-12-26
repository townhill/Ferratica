package polynomial

import (
	"math"
	"slices"
	"strings"
	"testing"

	"ferratica/ast"
)

func TestDSolveSystemsOfSecondOrder(t *testing.T) {
	names := []string{"x", "y"}
	for _, c := range []struct {
		equations, conditions, want []string
		constants, order            int
	}{
		{[]string{"x''=y", "y''=x"}, nil,
			[]string{"C1*exp(t) + C2*exp(-t) + C3*cos(t) + C4*sin(t)", "C1*exp(t) + C2*exp(-t) - C3*cos(t) - C4*sin(t)"}, 4, 2},
		{[]string{"4*x''+y''+8*x=0", "x''+y''+2*y=0"}, []string{"x(0)=1", "x'(0)=1", "y(0)=0", "y'(0)=-1"},
			[]string{"1/8*(4*cos(2*t) + 4*cos(2*t/sqrt(3)) + 3*sin(2*t) + sqrt(3)*sin(2*t/sqrt(3)))",
				"1/4*(-4*cos(2*t) + 4*cos(2*t/sqrt(3)) - 3*sin(2*t) + sqrt(3)*sin(2*t/sqrt(3)))"}, 0, 2},
		{[]string{"4*x''+y''+8*x=0", "x''+y''+2*y=0"}, nil, nil, 4, 2},
		{[]string{"x''=y+cos(2*t)", "y''=x"}, []string{"x(0)=0", "x'(0)=0", "y(0)=0", "y'(0)=0"}, nil, 0, 2},
		{[]string{"x''=y", "y'=x+t"}, nil, nil, 3, 2},
		{[]string{"x''=-x+y", "y''=x-y"}, nil, nil, 4, 2},
		{[]string{"x'''=y", "y'=x"}, nil, nil, 4, 3},
		{[]string{"x'=y", "y'=-x"}, nil, nil, 2, 1},
	} {
		res, err := DSolveLinearSystemString(c.equations, names, "t", c.conditions)
		if err != nil {
			t.Errorf("%v: %v", c.equations, err)
			continue
		}
		if !slices.Equal(res.Functions, names) || len(res.Solutions) != 2 || len(res.Constants) != c.constants || res.Order != c.order {
			t.Errorf("%v: %+v", c.equations, res)
			continue
		}
		for i, equation := range c.equations {
			residual, err := dsolveReadEquation(equation, names, "t")
			if err != nil {
				t.Fatal(err)
			}
			if err := dsolveSystemCheck([]ast.Expr{residual}, names, "t", res.Solutions); err != nil {
				t.Errorf("%v, equation %d: %v", c.equations, i+1, err)
			}
		}
		for i, want := range c.want {
			if len(c.conditions) == 0 {
				continue
			}
			for _, x := range []float64{0.3, 1.7, 4.1} {
				if got, want := realValueAt(t, res.Solutions[i], "t", x), realValueAt(t, want, "t", x); math.Abs(got-want) > 1e-9 {
					t.Errorf("%v: %s = %s is %v at %v, want %v", c.equations, names[i], res.Solutions[i], got, x, want)
				}
			}
		}
		if len(c.conditions) == 0 && c.want != nil && !slices.Equal(res.Solutions, c.want) {
			t.Errorf("%v: %q", c.equations, res.Solutions)
		}
		for _, raw := range c.conditions {
			for j, name := range names {
				given, err := ParseODEConditionString(raw, name)
				if err != nil {
					continue
				}
				d := res.Solutions[j]
				for range given.Order {
					if d, err = DiffExprString(d, "t"); err != nil {
						t.Fatal(err)
					}
				}
				at, err := SubsExprString(d, map[string]string{"t": given.Point})
				if err != nil || !dsolveExprIsZero("("+at+")-("+given.Value+")", "t") {
					t.Errorf("%v: %s gives %s, %v", c.equations, raw, at, err)
				}
			}
		}
	}
}

func TestDSolveSystemsOfSecondOrderDeclined(t *testing.T) {
	for _, c := range []struct {
		equations, conditions []string
		reason                string
	}{
		{[]string{"x''+y''=y", "x''+y''=x"}, nil, "do not determine the derivatives"},
		{[]string{"x''=x*y", "y''=x"}, nil, "not linear"},
		{[]string{"x''=y", "y''=x"}, []string{"x''(0)=1"}, "which the equations determine"},
		{[]string{"x''''=y", "y''''=x"}, nil, "8 equations"},
		{[]string{"x''=y+dirac(t-1)", "y''=x"}, nil, "impulse"},
		{[]string{"x'=y+dirac(t)", "y'=x"}, nil, "impulse"},
	} {
		res, err := DSolveLinearSystemString(c.equations, []string{"x", "y"}, "t", c.conditions)
		if err == nil || !strings.Contains(err.Error(), c.reason) || strings.Contains(err.Error(), "dsn") {
			t.Errorf("%v: %+v, %v", c.equations, res, err)
		}
	}
}
