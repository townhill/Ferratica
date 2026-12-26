package polynomial

import (
	"math"
	"strings"
	"testing"
	"time"
)

func TestDSolvePolynomialSolutions(t *testing.T) {
	const hermite = "(1 - x^2)*exp(x^2) + sqrt(pi)/2*(2*x^3 - 3*x)*erfi(x)"
	for _, c := range []struct{ ode, want, where string }{
		{"y''-2*x*y'+6*y=0", "C1*(2*x^3 - 3*x) + C2*(" + hermite + ")", ""},
		{"2*y''-4*x*y'+12*y=0", "C1*(2*x^3 - 3*x) + C2*(" + hermite + ")", ""},
		{"(1-x^2)*y''-2*x*y'+6*y=0", "C1*(3*x^2 - 1) + C2*((3*x^2 - 1)*log((x + 1)/(1 - x)) - 6*x)", "x > -1, x < 1"},
		{"y''-2*x/(1-x^2)*y'+2/(1-x^2)*y=0", "C1*x + C2*(x*log((x + 1)/(1 - x)) - 2)", "x > -1, x < 1"},
		{"x*y''+(1-x)*y'+2*y=0", "C1*(x^2 - 4*x + 2) + C2*((3 - x)*exp(x) + (x^2 - 4*x + 2)*Ei(x))", "x > 0"},
		{"(1-x^2)*y''-x*y'+9*y=0", "C1*(4*x^3 - 3*x) + C2*(4*x^2 - 1)*sqrt(1 - x^2)", "x > -1, x < 1"},
		{"(1-x^2)*y''-3*x*y'+8*y=0", "C1*(4*x^2 - 1) + C2*(4*x^3 - 3*x)/sqrt(1 - x^2)", "x > -1, x < 1"},
		{"y''+x*y'-2*y=0", "C1*(x^2 + 1) + C2*(x*exp(-1/2*x^2) + sqrt(pi/2)*(x^2 + 1)*erf(sqrt(1/2)*x))", ""},
		{"y''-(2*x+1)*y'+4*y=0", "C1*(4*x^2 + 4*x - 1) + C2*((-2*x - 1)*exp(x^2 + x) + sqrt(pi)/2*exp(-1/4)*(4*x^2 + 4*x - 1)*erfi(x + 1/2))", ""},
		{"(x^2+1)*y''-2*x*y'+2*y=0", "C1*x + C2*(x^2 - 1)", ""},
		{"(x^2+1)*y''+2*x*y'-2*y=0", "C1*x + C2*(x*arctan(x) + 1)", ""},
		{"y''-2*x*y'+2*y=0", "C1*x + C2*(-exp(x^2) + sqrt(pi)*x*erfi(x))", ""},
		{"(x-1)*y''-x*y'+y=0", "C1*x + C2*exp(x)", ""},
		{"x*y''-(x+2)*y'+2*y=0", "C1*(x^2 + 2*x + 2) + C2*exp(x)", ""},
		{"x^3*y''-x*y'+y=0", "C1*x + C2*x*exp(-1/x)", ""},              // a multiple pole in the exponent
		{"(x^2-x)*y''-x*y'+y=0", "C1*x + C2*(-1 - x*log(x))", "x > 0"}, // Kreyszig 2.1, Example 7
	} {
		got, err := DSolveExplicitString(c.ode, "y", "x", nil)
		if err != nil || len(got.Solutions) != 1 || got.Solutions[0] != c.want {
			t.Errorf("%s: %+v, %v, want %s", c.ode, got, err, c.want)
			continue
		}
		if where := strings.Join(got.ValidWhere, ", "); where != c.where || got.Type != "polynomial_solution_linear" {
			t.Errorf("%s: type %s, valid where %q, want %q", c.ode, got.Type, where, c.where)
		}
	}
}

// Differences of the printed solution, put into P*y” + Q*y' + R*y, for families of equations.
func TestDSolvePolynomialSolutionsNumerically(t *testing.T) {
	for _, c := range []struct {
		ode     string
		P, Q, R func(x float64) float64
	}{
		{"(1-x^2)*y''-2*x*y'+20*y=0", func(x float64) float64 { return 1 - x*x }, func(x float64) float64 { return -2 * x }, func(float64) float64 { return 20 }},
		{"y''-2*x*y'+10*y=0", func(float64) float64 { return 1 }, func(x float64) float64 { return -2 * x }, func(float64) float64 { return 10 }},
		{"(x^2-2)*y''+2*x*y'-6*y=0", func(x float64) float64 { return x*x - 2 }, func(x float64) float64 { return 2 * x }, func(float64) float64 { return -6 }},
		{"(x^2+x+1)*y''+(2*x+1)*y'-2*y=0", func(x float64) float64 { return x*x + x + 1 }, func(x float64) float64 { return 2*x + 1 }, func(float64) float64 { return -2 }},
		{"(x^2-3*x+1)*y''+(2*x-3)*y'-2*y=0", func(x float64) float64 { return x*x - 3*x + 1 }, func(x float64) float64 { return 2*x - 3 }, func(float64) float64 { return -2 }},
	} {
		got, err := DSolveExplicitString(c.ode, "y", "x", nil)
		if err != nil {
			t.Errorf("%s: %v", c.ode, err)
			continue
		}
		for _, constants := range [][2]complex128{{1, 0}, {0, 1}} {
			value := func(x float64) float64 {
				v, ok := systemValue(got.Solutions[0], map[string]complex128{"C1": constants[0], "C2": constants[1], "x": complex(x, 0)})
				if !ok || math.Abs(imag(v)) > 1e-12*(1+math.Abs(real(v))) {
					t.Fatalf("%s: %s is %v at x = %v", c.ode, got.Solutions[0], v, x)
				}
				return real(v)
			}
			const h = 1e-3
			for _, x := range []float64{0.11, 0.3} {
				a, b, e, f, g := value(x-2*h), value(x-h), value(x), value(x+h), value(x+2*h)
				first, second := (a-8*b+8*f-g)/(12*h), (-a+16*b-30*e+16*f-g)/(12*h*h)
				size := math.Abs(c.P(x)*second) + math.Abs(c.Q(x)*first) + math.Abs(c.R(x)*e)
				if rest := c.P(x)*second + c.Q(x)*first + c.R(x)*e; math.Abs(rest) > 1e-6*size {
					t.Errorf("%s: %s leaves %g at %v", c.ode, got.Solutions[0], rest, x)
				}
			}
		}
	}
}

func TestDSolvePolynomialSolutionsConditions(t *testing.T) {
	for _, c := range []struct{ ode, at0, slope0, want string }{
		{"y''-2*x*y'+6*y=0", "0", "1", "-1/3*(2*x^3-3*x)"},
		{"(1-x^2)*y''-2*x*y'+6*y=0", "1", "0", "-(3*x^2-1)"},
		{"(1-x^2)*y''-2*x*y'+6*y=0", "0", "1", "-1/8*((3*x^2-1)*log((x+1)/(1-x))-6*x)"},
	} {
		got, err := DSolveExplicitString(c.ode, "y", "x", []ODECondition{{Order: 0, Point: "0", Value: c.at0}, {Order: 1, Point: "0", Value: c.slope0}})
		if err != nil || len(got.Solutions) != 1 || got.Solutions[0] != c.want {
			t.Errorf("%s, y(0) = %s, y'(0) = %s: %+v, %v, want %s", c.ode, c.at0, c.slope0, got, err, c.want)
		}
	}
}

func TestDSolvePolynomialSolutionsDeclined(t *testing.T) {
	for _, c := range []struct{ ode, why string }{
		{"(x^3+x+1)*y''-x*y'+y=0", "y = x is a solution"}, // irrational exponents
		{"x^4*y''+x*y'-y=0", "y = x is a solution"},
		{"y''-2*x*y'+5*y=0", "no closed form for this family"},
		{"y''-2*x*y'+6*y=x", "no closed form for this family"},
	} {
		begin := time.Now()
		if got, err := DSolveExplicitString(c.ode, "y", "x", nil); err == nil || !strings.Contains(err.Error(), c.why) {
			t.Errorf("%s: %+v, %v, want it declined with %q", c.ode, got, err, c.why)
		}
		if spent := time.Since(begin); spent > 30*time.Second {
			t.Errorf("%s: declined after %v", c.ode, spent)
		}
	}
}
