package polynomial

import (
	"math"
	"strconv"
	"strings"
	"testing"
)

// dsolveAgainstNumbers solves an initial value problem in closed form and with ndsolve and compares both at one place.
func dsolveAgainstNumbers(t *testing.T, equation, from, to string, conditions ...string) {
	t.Helper()
	var given []ODECondition
	for _, c := range conditions {
		parsed, err := ParseODEConditionString(c, "y")
		if err != nil {
			t.Fatal(err)
		}
		given = append(given, parsed)
	}
	out := dsolveOne(t, equation, given...)
	res := ndsolved(t, []string{equation}, "y", "x", from, to, NDSolveOptions{Conditions: conditions, At: []string{to}})
	place, err := strconv.ParseFloat(to, 64)
	if err != nil {
		t.Fatal(err)
	}
	got := solutionAt(t, out.Solutions[0], complex(place, 0))
	want := res.At[0].Values[0]
	if math.Abs(real(got)-want) > 1e-6*(1+math.Abs(want)) || math.Abs(imag(got)) > 1e-9 {
		t.Errorf("%s: %s is %v at %s, ndsolve has %v", equation, out.Solutions[0], got, to, want)
	}
}

// TestDSolveLiouvillian holds equations that were made from chosen solutions. Kovacic, J. Symbolic Computation 2 (1986), sec. 3 and 4.
func TestDSolveLiouvillian(t *testing.T) {
	for _, tc := range []struct {
		equation string
		holds    []string
	}{
		{"y''=(x^2+3)*y", []string{"x*exp(x^2/2)", "exp(-x^2/2)+sqrt(pi)*x*exp(x^2/2)*erf(x)"}},
		{"x*y''+(2-x)*y'-y=0", []string{"1/x", "exp(x)/x"}},
		{"y''=(x^2+1)*y", []string{"exp(x^2/2)"}},
		{"y''-(1+2*x)*y'+(x^2+x-1)*y=0", []string{"exp(x^2/2)", "exp(x^2/2+x)"}},
		{"x^2*(x-1)*y''+x*(4*x-3)*y'+2*x*y=0", []string{"1/x^2", "1/x+log(1-x)/x^2"}},
		{"y''-x*y'-y=0", []string{"exp(x^2/2)", "exp(x^2/2)*erf(x/sqrt(2))"}},
		// case 2
		{"4*(x^2+1)*y''+4*x*y'-y=0", []string{"sqrt(x+sqrt(x^2+1))", "1/sqrt(x+sqrt(x^2+1))"}},
		{"(1-x^2)*y''-x*y'+y/9=0", []string{"cos(arccos(x)/3)", "sin(arccos(x)/3)"}},
		{"(x^2-2)*y''+x*y'-y/4=0", nil},
	} {
		out := dsolveOne(t, tc.equation)
		if out.Type != "liouvillian_linear" && out.Type != "polynomial_solution_linear" {
			t.Errorf("%s: type %s", tc.equation, out.Type)
		}
		for _, f := range tc.holds {
			holdsFunction(t, out.Solutions[0], f)
		}
	}
	dsolveAgainstNumbers(t, "y''=(x^2+3)*y", "0", "1.5", "y(0) = 1", "y'(0) = 2")
	dsolveAgainstNumbers(t, "4*(x^2+1)*y''+4*x*y'-y=0", "0", "2", "y(0) = 1", "y'(0) = 1")
}

// TestDSolveConfluent holds Kummer's equation and those that become it.
func TestDSolveConfluent(t *testing.T) {
	for _, tc := range []struct {
		equation, condition string
		holds               []string
	}{
		{"x*y''+(1/2-x)*y'-y/3=0", "x > 0", []string{"Hypergeometric1F1(1/3,1/2,x)", "sqrt(x)*Hypergeometric1F1(5/6,3/2,x)"}},
		{"x*y''+(1-x)*y'-y/3=0", "x > 0", []string{"Hypergeometric1F1(1/3,1,x)", "HypergeometricU(1/3,1,x)"}},
		{"x*y''+(-1-x)*y'-y/3=0", "x > 0", []string{"x^2*Hypergeometric1F1(7/3,3,x)", "HypergeometricU(1/3,-1,x)"}},
		{"x*y''+(3+x)*y'+y/3=0", "x > 0", []string{"Hypergeometric1F1(1/3,3,-x)", "exp(-x)*HypergeometricU(8/3,3,x)"}},
		{"(x+1)*y''+(1/3+2*x)*y'+3*y=0", "x + 1 > 0", []string{"Hypergeometric1F1(3/2,-5/3,-2*(x+1))"}},
		{"x*y''+(4/3+3*x)*y'+(1+2*x)*y=0", "x > 0", []string{"exp(-2*x)*Hypergeometric1F1(5/3,4/3,x)"}},
	} {
		out := dsolveOne(t, tc.equation)
		if out.Type != "confluent_hypergeometric" || !strings.Contains(strings.Join(out.ValidWhere, " and "), tc.condition) {
			t.Errorf("%s: %+v", tc.equation, out)
		}
		for _, f := range tc.holds {
			holdsFunction(t, out.Solutions[0], f)
		}
	}
	for equation, condition := range map[string]string{
		"x*y''+(b-x)*y'-a*y=0": "b is not an integer",
		"x*y''+(2-x)*y'-a*y=0": "a is not 0, -1, -2, ...",
	} {
		if out := dsolveOne(t, equation); !strings.Contains(strings.Join(out.ValidWhere, " and "), condition) {
			t.Errorf("%s: %+v", equation, out)
		}
	}
	dsolveAgainstNumbers(t, "x*y''+(1/2-x)*y'-y/3=0", "1", "2", "y(1) = 1", "y'(1) = 0")
	dsolveAgainstNumbers(t, "x*y''+(1-x)*y'-y/3=0", "1", "2", "y(1) = 1", "y'(1) = 0")
}

// Equations whose answers in other functions stay as they were.
func TestDSolveLiouvillianLeavesOthers(t *testing.T) {
	for equation, class := range map[string]string{
		"x^2*y''-2*x*y'+(x^2+2)*y=0": "bessel_linear",
		"x*y''-(x+1)*y'+y=0":         "polynomial_solution_linear",
		"y''-2*x*y'+4*y=0":           "",
		"y''=(x^2+2)*y":              "",
	} {
		out := dsolveOne(t, equation)
		if out.Type == "liouvillian_linear" || out.Type == "confluent_hypergeometric" || class != "" && out.Type != class {
			t.Errorf("%s: type %s", equation, out.Type)
		}
	}
}
