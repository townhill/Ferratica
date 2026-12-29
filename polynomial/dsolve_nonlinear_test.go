package polynomial

import (
	"errors"
	"math"
	"math/cmplx"
	"slices"
	"strings"
	"testing"
)

// solvesODE puts a chosen function into the equation.
func solvesODE(t *testing.T, equation, f string) {
	t.Helper()
	residual, dep, err := dsolveResidual(equation, "y", "x")
	if err == nil {
		err = dsolveCheckSolution(residual, dep, "x", f, nil)
	}
	if err != nil {
		t.Errorf("%s does not solve %s: %v", f, equation, err)
	}
}

// familyHas reports that some C1 gives the function: the value at one place fixes C1, found by Newton's method from several starts,
// and other places are compared.
func familyHas(t *testing.T, families []string, f string) bool {
	t.Helper()
	for _, family := range families {
		g := func(c, x complex128) complex128 { return solutionAt(t, family, x, c) - solutionAt(t, f, x) }
		for _, c := range []complex128{0.3, -0.7, 2.1, -3, 0.4 + 0.9i, -1 - 0.6i} {
			for range 60 {
				const h = 1e-6
				slope := (g(c+h, 1.3) - g(c-h, 1.3)) / (2 * h)
				if slope == 0 || cmplx.IsNaN(slope) {
					break
				}
				c -= g(c, 1.3) / slope
			}
			if cmplx.Abs(g(c, 1.3)) < 1e-9 && cmplx.Abs(g(c, 1.45)) < 1e-6 && cmplx.Abs(g(c, 1.12)) < 1e-6 {
				return true
			}
		}
	}
	return false
}

// TestDSolveFirstOrderSubstitutions: each equation was made from the solution in holds.
func TestDSolveFirstOrderSubstitutions(t *testing.T) {
	for _, tc := range []struct {
		equation, class string
		holds, singular []string
	}{
		{"y'=(x+y)^2", "linear_substitution_first_order", []string{"tan(x+2)-x"}, nil},
		{"y'=(y-3*x)^2+3", "linear_substitution_first_order", []string{"3*x-1/(x+1)"}, []string{"3*x"}},
		{"y'=1-exp(y-x)", "linear_substitution_first_order", []string{"x-log(x+2)"}, nil},
		{"y'=((x+y-3)/(x-1))^2", "linear_fractional_first_order", nil, nil},
		{"y'=(y-2)/(x+y-3)", "linear_fractional_first_order", nil, []string{"2"}},
		{"y'=(y-2)/(x-1)+((x-1)/(y-2))", "linear_fractional_first_order", []string{"2+(x-1)*sqrt(2*log(x-1)+5)"}, nil},
		{"y'=1+x^2-2*x*y+y^2", "linear_substitution_first_order", []string{"x-1/(x+2)"}, []string{"x"}},
		{"y'=y^2-x^2+1", "riccati_first_order", []string{"x-exp(x^2)/(3+sqrt(pi)/2*erfi(x))"}, []string{"x"}},
		{"y'=-y^2+2/x^2", "riccati_first_order", []string{"2/x+1/(x^4-x/3)"}, []string{"2/x"}},
		{"x^2*y'=x^2*y^2+x*y+1", "riccati_first_order", []string{"-1/x+1/(2*x-x*log(x))"}, []string{"-1/x"}},
		{"y'=exp(x)*y^2-y+exp(-x)", "riccati_first_order", []string{"exp(-x)*tan(x+1)"}, []string{"tan(x)/exp(x)"}},
		{"y=x*y'+y'^2", "clairaut", []string{"3*x+9"}, []string{"-1/4*x^2"}},
		{"y=x*y'+exp(y')", "clairaut", []string{"2*x+exp(2)"}, nil},
		{"y=x*y'-1/y'", "clairaut", []string{"2*x-1/2"}, nil},
		{"y'^2=4*y", "first_order_higher_degree", []string{"(x-5)^2"}, []string{"0"}},
		{"y'^2+y^2=1", "first_order_higher_degree", []string{"sin(x+1)", "cos(x)"}, []string{"-1", "1"}},
		{"y'^2-(x+1)*y'+x=0", "first_order_higher_degree", []string{"x+4", "x^2/2-1"}, nil},
		{"y'^2=4*y^3", "first_order_higher_degree", []string{"1/(x+3)^2"}, []string{"0"}},
		{"y'^3=y", "first_order_higher_degree", []string{"(2/3*x+1)^(3/2)"}, []string{"0"}},
	} {
		out := dsolveOne(t, tc.equation)
		if out.Type != tc.class || !slices.Equal(out.Constants, []string{"C1"}) {
			t.Errorf("%s: %+v", tc.equation, out)
		}
		for _, f := range tc.holds {
			solvesODE(t, tc.equation, f)
			if !familyHas(t, out.Solutions, f) {
				t.Errorf("%s: %q does not hold %s", tc.equation, out.Solutions, f)
			}
		}
		if len(tc.singular) > 0 && !slices.Equal(out.Singular, tc.singular) {
			t.Errorf("%s: singular solutions %q, not %q", tc.equation, out.Singular, tc.singular)
		}
	}
	for equation, piece := range map[string]string{
		"y'=(2*x+y+1)/(x-y+2)": "arctan((y-1)/(sqrt(2)*(x+1)))",
		"y'=(y-x+1)/(y+x-3)":   "arctan((y-1)/(x-2))",
		"y'=sqrt(4*x+2*y-1)":   "log(",
	} {
		if out := dsolveOne(t, equation); !strings.Contains(out.Implicit, piece) || len(out.Solutions) > 0 {
			t.Errorf("%s: %+v", equation, out)
		}
	}
	// The equation of Airy functions, of which one constant is left.
	out := dsolveOne(t, "y'=y^2+x")
	if out.Type != "riccati_first_order" || len(out.Constants) != 1 || len(out.Singular) != 1 || !slices.Equal(out.ValidWhere, []string{"x > 0"}) {
		t.Errorf("y'=y^2+x: %+v", out)
	}
	dsolveAgainstNumbers(t, "y'=(x+y)^2", "0", "0.5", "y(0) = 1/2")
	dsolveAgainstNumbers(t, "y'=y^2-x^2+1", "0", "0.5", "y(0) = 1")
	dsolveAgainstNumbers(t, "y'=((x+y-3)/(x-1))^2", "2", "2.5", "y(2) = 3/2")
	dsolveAgainstNumbers(t, "y'=1+x^2-2*x*y+y^2", "0", "0.5", "y(0) = 1")
}

// Where two solutions pass through the point of a condition, both are listed.
func TestDSolveSingularAtCondition(t *testing.T) {
	out := dsolveOne(t, "y'^2=4*y", ODECondition{0, "0", "0"})
	if !slices.Equal(out.Solutions, []string{"x^2", "0"}) {
		t.Errorf("%q", out.Solutions)
	}
}

func TestDSolveSecondOrderNonlinear(t *testing.T) {
	for _, tc := range []struct {
		equation, class string
		solutions       int
		singular        []string
		member          string // in the constants C1 = 2, C2 = 3 of some solution
	}{
		{"y''=y'^2", "second_order_missing_function", 1, []string{"C1"}, ""},
		{"y''=1+y'^2", "second_order_missing_function", 1, nil, ""},
		{"y''=x*y'^2", "second_order_missing_function", 1, []string{"C1"}, ""},
		{"x*y''=y'+y'^2", "second_order_missing_function", 1, []string{"C1"}, ""},
		{"y''*y'=1", "second_order_missing_function", 2, nil, "1/3*sqrt(2*x+4)^3+3"},
		{"y*y''=y'^2", "second_order_missing_variable", 1, nil, "3*exp(2*x)"},
		{"y''+y'^2/y=0", "second_order_missing_variable", 2, nil, "-sqrt(2*x+3)"},
		{"y''=2*y*y'", "second_order_missing_variable", 3, []string{"-1/(x+C2)", "C1"}, "-2*tanh(2*x+3)"},
		{"y''=-2*y*y'+y'", "second_order_missing_variable", 3, []string{"1/(x+C2)+1/2", "C1"}, "1/2-2*tan(2*x+3)"},
		{"y*y''=2*y'^2", "second_order_missing_variable", 1, []string{"C1"}, ""},
		{"y''=1/y^3", "second_order_missing_variable", 2, nil, "sqrt(4*(x+3)^2+1/4)"},
		{"y*y''+y'^2=1", "second_order_missing_variable", 2, nil, "sqrt((x+3)^2+2)"},
	} {
		out := dsolveOne(t, tc.equation)
		if out.Type != tc.class || out.Order != 2 || len(out.Solutions) != tc.solutions || !slices.Equal(out.Singular, tc.singular) {
			t.Errorf("%s: %+v", tc.equation, out)
		}
		found := tc.member == ""
		for _, s := range out.Solutions {
			if err := dsolveCheckIndependent(s, "x", 2); err != nil {
				t.Errorf("%s: %v", tc.equation, err)
			}
			if !found {
				found = true
				for _, x := range []complex128{0.4, 1.3} {
					found = found && cmplx.Abs(solutionAt(t, s, x, 2, 3)-solutionAt(t, tc.member, x)) < 1e-9
				}
			}
		}
		if !found {
			t.Errorf("%s: %q does not hold %s", tc.equation, out.Solutions, tc.member)
		}
	}
	dsolveAgainstNumbers(t, "y''=2*y*y'", "0", "0.5", "y(0) = 1", "y'(0) = 3")
	dsolveAgainstNumbers(t, "y''=y'^2", "0", "0.25", "y(0) = 1", "y'(0) = 2")
	dsolveAgainstNumbers(t, "y''=1/y^3", "0", "1.5", "y(0) = 1", "y'(0) = 1")
	dsolveAgainstNumbers(t, "y''=6*y^2", "0", "1.5", "y(0) = 1", "y'(0) = -2")
	if out := dsolveOne(t, "y''=2*y*y'", ODECondition{0, "0", "1"}, ODECondition{1, "0", "0"}); !slices.Equal(out.Solutions, []string{"1"}) {
		t.Errorf("the constant solution: %q", out.Solutions)
	}
}

// A first integral is no solution: it comes with an error, and is constant along the numbers of ndsolve.
func TestDSolveFirstIntegral(t *testing.T) {
	for _, tc := range []struct {
		equation, want string
		of             func(y, p float64) float64
	}{
		{"y''+sin(y)=0", "1/2*y'^2 - cos(y) = C1", func(y, p float64) float64 { return p*p/2 - math.Cos(y) }},
		{"y''=6*y^2", "1/2*y'^2 - 2*y^3 = C1", func(y, p float64) float64 { return p*p/2 - 2*y*y*y }},
		{"y''+y^3=0", "1/2*y'^2 + 1/4*y^4 = C1", func(y, p float64) float64 { return p*p/2 + y*y*y*y/4 }},
	} {
		out, err := DSolveExplicitString(tc.equation, "y", "x", nil)
		var first *DSolveFirstIntegral
		if out != nil || !errors.As(err, &first) || first.Integral != tc.want {
			t.Errorf("%s: %+v, %v", tc.equation, out, err)
			continue
		}
		res := ndsolved(t, []string{tc.equation}, "y", "x", "0", "1", NDSolveOptions{Conditions: []string{"y(0) = 1/2", "y'(0) = 1/3"}, At: []string{"1"}})
		if v := res.At[0].Values; math.Abs(tc.of(v[0], v[1])-tc.of(0.5, 1.0/3)) > 1e-7 {
			t.Errorf("%s: %s is not constant", tc.equation, tc.want)
		}
	}
	for equation, piece := range map[string]string{"y''=2*y*y'": "type = second_order_missing_variable", "y''+sin(y)=0": "first_integral = 1/2*y'^2 - cos(y) = C1"} {
		if report, err := DSolveString(equation, "y", "x"); err != nil || !strings.Contains(report, piece) {
			t.Errorf("DSolveString %s: %s, %v", equation, report, err)
		}
	}
}

// Equations that no method takes stay declined, and quickly.
func TestDSolveNonlinearDeclines(t *testing.T) {
	for _, equation := range []string{"y'=y^3+x*y^2", "y''=x+y^2", "y'=sin(x*y)", "y''=6*y^2+x"} {
		if out, err := DSolveExplicitString(equation, "y", "x", nil); err == nil {
			t.Errorf("%s: %+v", equation, out)
		}
	}
}
