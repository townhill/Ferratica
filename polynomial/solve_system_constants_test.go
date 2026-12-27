package polynomial

import (
	"fmt"
	"math/cmplx"
	"slices"
	"strings"
	"testing"
)

// functionSystem writes the equation for each of the values of n.
func functionSystem(equation string, from, to int) []string {
	var out []string
	for n := from; n <= to; n++ {
		out = append(out, strings.ReplaceAll(equation, "N", fmt.Sprint(n)))
	}
	return out
}

// requireSystemHolds puts the solution, with a value for every constant of it, into the equations.
func requireSystemHolds(t *testing.T, equations []string, res *SystemSolution) {
	t.Helper()
	row := slices.Clone(res.Particular)
	if len(res.Solutions) > 0 {
		row = slices.Clone(res.Solutions[0])
	}
	if len(row) != len(res.Variables) {
		t.Fatalf("no solution to check: %+v", res)
	}
	for i, v := range res.Basis {
		for j := range row {
			row[j] += fmt.Sprintf(" + (%d/7)*(%s)", i+3, v[j])
		}
	}
	bind := map[string]string{}
	for j, name := range res.Variables {
		bind[name] = "(" + row[j] + ")"
	}
	for _, equation := range equations {
		sides := EquationSides(equation)
		residual, err := SubsExprString("("+sides[0]+") - ("+sides[1]+")", bind)
		if err != nil {
			t.Fatal(err)
		}
		v, ok := systemValue(residual, dsolveGenericBindings("", residual))
		if !ok || cmplx.IsNaN(v) || cmplx.Abs(v) > 1e-25 {
			t.Errorf("%s leaves %v (%v)", equation, v, ok)
		}
	}
}

// The functions of the coefficients are related, exp(-2) = exp(-1)^2 and cos(8) = 2*cos(4)^2 - 1, and the
// solution is a vector of numbers.
func TestSolveSystemRelatedFunctions(t *testing.T) {
	equations := functionSystem("(-867*a1+7752*a2-3468*N*a2)*exp(-N)+128*a5+640*a6+128*N*a6-64*(369*a3-428*a4)*cos(4*N)-64*(428*a3+369*a4)*sin(4*N) = N+N*exp(-N)+sin(4*N)", 0, 5)
	res, err := SolveSystemStrings(equations, []string{"a1", "a2", "a3", "a4", "a5", "a6"})
	if err != nil {
		t.Fatal(err)
	}
	want := "[[-38/14739 -1/3468 -107/5109520 -369/20438080 -5/128 1/128]]"
	if got := fmt.Sprint(res.Solutions); got != want || res.Method != "linear" || !res.Consistent || len(res.Conditions) > 0 {
		t.Errorf("got %s (%s, %v), want %s", got, res.Method, res.Conditions, want)
	}
}

func TestSolveSystemLargerWithFunctions(t *testing.T) {
	logs := func(n int) (equations, vars []string) {
		vars = strings.Split("abcdf", "")[:n]
		prime := 2
		for i := range n {
			var terms []string
			for _, v := range vars {
				terms = append(terms, fmt.Sprintf("log(%d)*%s", prime, v))
				for prime++; prime%2 == 0 || prime%3 == 0 && prime != 3 || prime%5 == 0 && prime != 5 || prime%7 == 0 && prime != 7; prime++ {
				}
			}
			equations = append(equations, strings.Join(terms, "+")+fmt.Sprintf(" = %d", i))
		}
		return equations, vars
	}
	logs5, vars5 := logs(5)
	for _, c := range []struct {
		equations, vars []string
		basis           int
	}{
		{functionSystem("a+b*cos(N)+c*cos(2*N)+d*cos(3*N) = N", 0, 3), []string{"a", "b", "c", "d"}, 0},
		{functionSystem("a+b*cos(N)+c*cos(2*N)+d*cos(3*N)+f*cos(4*N) = N", 0, 4), []string{"a", "b", "c", "d", "f"}, 0},
		{logs5, vars5, 0},
		// four equations for five unknowns
		{functionSystem("a+b*cos(N)+c*cos(2*N)+d*cos(3*N)+c1*sin(N) = N", 0, 3), []string{"a", "b", "c", "d", "c1"}, 1},
	} {
		res, err := SolveSystemStrings(c.equations, c.vars)
		if err != nil {
			t.Errorf("%v: %v", c.equations, err)
			continue
		}
		if len(res.Basis) != c.basis || len(res.Constants) != c.basis || slices.Contains(res.Constants, "c1") || res.Method != "linear" {
			t.Errorf("%v: basis %d, constants %v, method %s", c.equations, len(res.Basis), res.Constants, res.Method)
		}
		requireSystemHolds(t, c.equations, res)
	}
}

// What a relation makes 0 is no pivot, and a function that is not known is a symbol, with a condition.
func TestSolveSystemFunctionsAsInLinsolve(t *testing.T) {
	for _, c := range []struct {
		equations  []string
		consistent bool
		solution   string
		conditions string
	}{
		{[]string{"(sin(1)^2+cos(1)^2-1)*x + y = 1", "(cos(2)-2*cos(1)^2+2)*x - y = 2"}, true, "[[3 1]]", "[]"},
		{[]string{"cos(2)*x + (2*cos(1)^2-1)*y = 1", "x + y = 2"}, false, "[]", "[]"},
		{[]string{"f(1)*x + y = 1", "x + f(2)*y = 3"}, true, "[[(f(2) - 3)/(f(1)*f(2) - 1) (3*f(1) - 1)/(f(1)*f(2) - 1)]]", "[f(1)*f(2) - 1]"},
		{[]string{"f(1)*x/g(0) + y = 1", "x - y = 0"}, true, "[[g(0)/(f(1) + g(0)) g(0)/(f(1) + g(0))]]", "[f(1) + g(0) g(0)]"},
	} {
		res, err := SolveSystemStrings(c.equations, []string{"x", "y"})
		if err != nil {
			t.Errorf("%v: %v", c.equations, err)
			continue
		}
		got := fmt.Sprint(res.Solutions)
		conditions := strings.ReplaceAll(fmt.Sprint(res.Conditions), " != 0", "")
		if got != c.solution || res.Consistent != c.consistent || conditions != c.conditions {
			t.Errorf("%v: %s, consistent %v, conditions %s; want %s, %v, %s", c.equations, got, res.Consistent, conditions, c.solution, c.consistent, c.conditions)
		}
	}
}

// Smaller systems keep the way in which their functions are symbols, and so the form of their solutions.
func TestSolveSystemSmallWithFunctionsKeepsItsForm(t *testing.T) {
	for _, c := range []struct {
		equations  []string
		want       string
		conditions string
	}{
		{[]string{"cos(2)*x + y = 1", "x - sin(2)*y = 3"}, "[[(sin(2)+3)/(cos(2)*sin(2)+1) (-3*cos(2)+1)/(cos(2)*sin(2)+1)]]", "[]"},
		{[]string{"cos(t)*x + sin(t)*y = 1", "-sin(t)*x + cos(t)*y = 0"},
			"[[cos(t)/(cos(t)^2+sin(t)^2) sin(t)/(cos(t)^2+sin(t)^2)]]", "[cos(t) != 0 cos(t)^2+sin(t)^2 != 0]"},
		{[]string{"a*x + log(2)*y = 1", "x + b*y = 2"}, "[[(b-2*log(2))/(a*b-log(2)) (2*a-1)/(a*b-log(2))]]", "[a*b-log(2) != 0]"},
	} {
		res, err := SolveSystemStrings(c.equations, []string{"x", "y"})
		if err != nil {
			t.Errorf("%v: %v", c.equations, err)
			continue
		}
		if got, conditions := fmt.Sprint(res.Solutions), fmt.Sprint(res.Conditions); got != c.want || conditions != c.conditions {
			t.Errorf("%v: %s, %s; want %s, %s", c.equations, got, conditions, c.want, c.conditions)
		}
	}
}
