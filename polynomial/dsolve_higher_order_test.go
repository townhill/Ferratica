package polynomial

import (
	"fmt"
	"math/big"
	"strings"
	"testing"

	"ferratica/ast"
)

// dsolveExplicit solves and requires one solution; DSolveExplicitString has already checked it
// against the equation numerically.
func dsolveExplicit(t *testing.T, ode string, conditions ...ODECondition) *DSolveSolution {
	t.Helper()
	got, err := DSolveExplicitString(ode, "y", "t", conditions)
	if err != nil {
		t.Fatalf("%s %v: %v", ode, conditions, err)
	}
	if len(got.Solutions) != 1 {
		t.Fatalf("%s %v: solutions %q, want one", ode, conditions, got.Solutions)
	}
	return got
}

var dsolveTestPoints = []map[string]complex128{
	{"t": 0.37, "C1": 0.9, "C2": -1.3, "C3": 0.45, "C4": 1.7, "C5": -0.6, "C6": 0.8, "a": 0.7, "b": -0.4, "c": 1.1},
	{"t": 1.21, "C1": -0.3, "C2": 0.8, "C3": 1.9, "C4": -0.7, "C5": 1.2, "C6": -1.1, "a": 0.7, "b": -0.4, "c": 1.1},
}

// The homogeneous equation of order n: n arbitrary constants, real roots as exponentials,
// complex pairs as exp*cos and exp*sin, a root of multiplicity m with the powers 1..t^(m-1)
// (Coddington-Levinson Ch.3 Theorem 6.5).
func TestDSolveHigherOrderHomogeneous(t *testing.T) {
	for _, tc := range []struct {
		ode, want string
		order     int
	}{
		// Distinct rational roots.
		{"12*y''' - 5*y'' - 6*y' - y = 0", "C1*exp(t) + C2*exp(-1/4*t) + C3*exp(-1/3*t)", 3},
		{"y''' - 2*y'' - y' + 2*y = 0", "C1*exp(2*t) + C2*exp(t) + C3*exp(-t)", 3},
		// A zero root and a complex pair.
		{"y''' + (2/3)*y'' + (145/9)*y' = 0", "C1 + C2*exp(-1/3*t)*cos(4*t) + C3*exp(-1/3*t)*sin(4*t)", 3},
		// Repeated real roots.
		{"y'''' - 2*y'' + y = 0", "C1*exp(t) + C2*t*exp(t) + C3*exp(-t) + C4*t*exp(-t)", 4},
		{"y''' - 3*y'' + 3*y' - y = 0", "C1*exp(t) + C2*t*exp(t) + C3*t^2*exp(t)", 3},
		// Two complex pairs.
		{"y'''' + 4*y = 0", "C1*exp(t)*cos(t) + C2*exp(t)*sin(t) + C3*exp(-t)*cos(t) + C4*exp(-t)*sin(t)", 4},
		// A real root and an irrational complex pair.
		{"y''' - y = 0", "C1*exp(t) + C2*exp(-1/2*t)*cos(1/2*sqrt(3)*t) + C3*exp(-1/2*t)*sin(1/2*sqrt(3)*t)", 3},
		// Repeated complex roots.
		{"y'''' + 2*y'' + y = 0", "C1*cos(t) + C2*sin(t) + C3*t*cos(t) + C4*t*sin(t)", 4},
		{"y'''''' + 3*y'''' + 3*y'' + y = 0", "C1*cos(t) + C2*sin(t) + C3*t*cos(t) + C4*t*sin(t) + C5*t^2*cos(t) + C6*t^2*sin(t)", 6},
		// A zero root of multiplicity above one.
		{"y'''' - y''' = 0", "C1*exp(t) + C2 + C3*t + C4*t^2", 4},
		{"y''''' - 3*y'''' + 3*y''' - y'' = 0", "C1*exp(t) + C2*t*exp(t) + C3*t^2*exp(t) + C4 + C5*t", 5},
		// Irrational real roots: a biquadratic with rational squares, and with irrational ones.
		{"y'''' - 5*y'' + 6*y = 0", "C1*exp(sqrt(3)*t) + C2*exp(sqrt(2)*t) + C3*exp(-sqrt(2)*t) + C4*exp(-sqrt(3)*t)", 4},
		{"y'''' - 10*y'' + y = 0", "C1*exp(sqrt(5 + 2*sqrt(6))*t) + C2*exp(sqrt(5 - 2*sqrt(6))*t) + C3*exp(-(sqrt(5 - 2*sqrt(6)))*t) + C4*exp(-(sqrt(5 + 2*sqrt(6)))*t)", 4},
		{"y'''' + y = 0", "C1*exp(1/2*sqrt(2)*t)*cos(1/2*sqrt(2)*t) + C2*exp(1/2*sqrt(2)*t)*sin(1/2*sqrt(2)*t) + C3*exp(-(1/2*sqrt(2))*t)*cos(1/2*sqrt(2)*t) + C4*exp(-(1/2*sqrt(2))*t)*sin(1/2*sqrt(2)*t)", 4},
		// Radical roots of an irreducible cubic: one real root (Cardano, real cube roots) ...
		{"y''' - 2*y = 0", "C1*exp(cbrt(2)*t) + C2*exp(-1/2*cbrt(2)*t)*cos(1/2*sqrt(3)*cbrt(2)*t) + C3*exp(-1/2*cbrt(2)*t)*sin(1/2*sqrt(3)*cbrt(2)*t)", 3},
		// ... and three real roots (the trigonometric form).
		{"y''' - 3*y' + y = 0", "C1*exp(2*cos(arccos(-1/2)/3)*t) + C2*exp((-cos(arccos(-1/2)/3) + sqrt(3)*sin(arccos(-1/2)/3))*t) + C3*exp((-cos(arccos(-1/2)/3) - sqrt(3)*sin(arccos(-1/2)/3))*t)", 3},
		// Order six, cyclotomic factors.
		{"y'''''' - y = 0", "C1*exp(t) + C2*exp(-t) + C3*exp(1/2*t)*cos(1/2*sqrt(3)*t) + C4*exp(1/2*t)*sin(1/2*sqrt(3)*t) + C5*exp(-1/2*t)*cos(1/2*sqrt(3)*t) + C6*exp(-1/2*t)*sin(1/2*sqrt(3)*t)", 6},
	} {
		got := dsolveExplicit(t, tc.ode)
		if got.Solutions[0] != tc.want {
			t.Errorf("%s:\n got  %s\n want %s", tc.ode, got.Solutions[0], tc.want)
		}
		if got.Type != "constant_coefficient_linear" || got.Order != tc.order || len(got.Constants) != tc.order {
			t.Errorf("%s: type %q, order %d, constants %v; want constant_coefficient_linear, %d and %d constants",
				tc.ode, got.Type, got.Order, got.Constants, tc.order, tc.order)
		}
		for i, c := range got.Constants {
			if c != fmt.Sprintf("C%d", i+1) {
				t.Errorf("%s: constants %v are not C1..C%d in order", tc.ode, got.Constants, tc.order)
				break
			}
		}
	}
}

// Orders well above the old limit stay quick: the check collects like terms between derivatives.
func TestDSolveHighOrderIsChecked(t *testing.T) {
	for _, tc := range []struct {
		ode   string
		order int
	}{
		{"diff(y(t),t,8) - y(t) = 0", 8},
		{"diff(y(t),t,12) - y(t) = 0", 12},
		{"diff(y(t),t,10) = 0", 10},
		{"diff(y(t),t,7) - 2*diff(y(t),t,4) = t*exp(t)", 7},
	} {
		got := dsolveExplicit(t, tc.ode)
		if got.Order != tc.order || len(got.Constants) != tc.order {
			t.Errorf("%s: order %d with constants %v", tc.ode, got.Order, got.Constants)
		}
	}
}

// Undetermined coefficients (Kreyszig 10th ed. section 3.3, with the modification rule for
// resonance), and variation of parameters where the forcing is outside that class.
func TestDSolveHigherOrderNonhomogeneous(t *testing.T) {
	for _, tc := range []struct{ ode, want string }{
		// Resonance with a simple pair, and with a triple root.
		{"y''' + y' = sin(t)", "C1 + C2*cos(t) + C3*sin(t) - 1/2*t*sin(t)"},
		{"y''' - 3*y'' + 3*y' - y = exp(t)", "C1*exp(t) + C2*t*exp(t) + C3*t^2*exp(t) + 1/6*t^3*exp(t)"},
		{"y''' + 3*y'' + 3*y' + y = 30*exp(-t)", "C1*exp(-t) + C2*t*exp(-t) + C3*t^2*exp(-t) + 5*t^3*exp(-t)"},
		// Polynomial forcing with a zero root (resonance at 0).
		{"y''' - y' = t^2", "C1*exp(t) + C2 + C3*exp(-t) - 1/3*t^3 - 2*t"},
		// Exponential and trigonometric forcing off resonance.
		{"y'''' - y = exp(2*t)", "C1*exp(t) + C2*exp(-t) + C3*cos(t) + C4*sin(t) + 1/15*exp(2*t)"},
		{"y''' + y' = cos(2*t)", "C1 + C2*cos(t) + C3*sin(t) - 1/6*sin(2*t)"},
		// A polynomial times an exponential, in resonance.
		{"y''' - y'' = t*exp(t)", "C1*exp(t) + C2 + C3*t + 1/2*t^2*exp(t) - 2*t*exp(t)"},
		// A sum of forcing terms of different kinds.
		{"y''' + y' = t + exp(t) + sin(t)", "C1 + C2*cos(t) + C3*sin(t) + 1/2*t^2 - 1/2*t*sin(t) + 1/2*exp(t)"},
		{"y''' + y'' = t^2*exp(-t) + t*sin(2*t)", "C1 + C2*t + C3*exp(-t) + 1/10*t*cos(2*t) - 1/20*t*sin(2*t) - 9/100*cos(2*t) - 13/100*sin(2*t) + 1/3*t^3*exp(-t) + 2*t^2*exp(-t) + 6*t*exp(-t)"},
		// A constant on the left-hand side.
		{"y''' + y + 1 = 0", "C1*exp(-t) + C2*exp(1/2*t)*cos(1/2*sqrt(3)*t) + C3*exp(1/2*t)*sin(1/2*sqrt(3)*t) - 1"},
		// Multipliers that are not rational: a parameter and an irrational constant.
		{"y''' + y' = a*t + sqrt(2)*cos(t)", "C1 + C2*cos(t) + C3*sin(t) + a*(1/2*t^2) + sqrt(2)*(-1/2*t*cos(t))"},
		// Variation of parameters.
		{"y''' + y' = sec(t)", "C1 + C2*cos(t) + C3*sin(t) + log(sec(t)+tan(t)) - t*cos(t) + sin(t)*log(cos(t))"},
	} {
		if got := dsolveExplicit(t, tc.ode); got.Solutions[0] != tc.want {
			t.Errorf("%s:\n got  %s\n want %s", tc.ode, got.Solutions[0], tc.want)
		}
	}
	// Variation of parameters, compared by value: the printed form is the integrator's.
	for _, tc := range []struct{ ode, want string }{
		{"y''' - 3*y'' + 3*y' - y = exp(t)/t", "C1*exp(t) + C2*t*exp(t) + C3*t^2*exp(t) + (1/2*log(t) - 3/4)*t^2*exp(t)"},
		{"y''' + y' = tan(t)", "C1 + C2*cos(t) + C3*sin(t) - log(cos(t)) + cos(t)^2 - sin(t)*(log(sec(t) + tan(t)) - sin(t))"},
	} {
		got := dsolveExplicit(t, tc.ode)
		if len(got.Constants) != 3 {
			t.Errorf("%s: constants %v", tc.ode, got.Constants)
		}
		opsAgree(t, got.Solutions[0], tc.want, dsolveTestPoints...)
	}
	// Forcing with no closed-form particular solution here: declined, with the reason.
	if got, err := DSolveExplicitString("y''' - y = log(t)", "y", "t", nil); err == nil {
		t.Errorf("y''' - y = log(t): got %+v, want it declined", got)
	}
}

func TestDSolveHigherOrderConditions(t *testing.T) {
	ic := func(order int, point, value string) ODECondition { return ODECondition{order, point, value} }
	for _, tc := range []struct {
		ode        string
		conditions []ODECondition
		want       string
		constants  string
	}{
		// As many conditions as the order.
		{"y''' + y' = 0", []ODECondition{ic(0, "0", "1"), ic(1, "0", "2"), ic(2, "0", "3")}, "4 - 3*cos(t) + 2*sin(t)", ""},
		{"y'''' - y = 0", []ODECondition{ic(0, "0", "1"), ic(1, "0", "0"), ic(2, "0", "0"), ic(3, "0", "0")}, "1/2*cos(t) + 1/4*exp(t) + 1/4*exp(-t)", ""},
		{"y''' + 3*y'' + 3*y' + y = 30*exp(-t)", []ODECondition{ic(0, "0", "3"), ic(1, "0", "-3"), ic(2, "0", "-47")}, "5*t^3*exp(-t) - 25*t^2*exp(-t) + 3*exp(-t)", ""},
		{"y''' - y'' + 100*y' - 100*y = 0", []ODECondition{ic(0, "0", "4"), ic(1, "0", "11"), ic(2, "0", "-299")}, "3*cos(10*t) + sin(10*t) + exp(t)", ""},
		// Fewer: the constants that remain are kept.
		{"y''' + y' = 0", []ODECondition{ic(0, "0", "1"), ic(1, "0", "2")}, "C2*(-1 + cos(t)) + 1 + 2*sin(t)", "C2"},
		{"y'''' - 2*y'' + y = 0", []ODECondition{ic(0, "0", "1"), ic(1, "0", "0")}, "C3*(2*t*exp(t) - exp(t) + exp(-t)) + C4*(-t*exp(t) + t*exp(-t)) - t*exp(t) + exp(t)", "C3,C4"},
		// Redundant but consistent: y''' = -y' holds for every solution, and a condition given twice.
		{"y''' + y' = 0", []ODECondition{ic(0, "0", "1"), ic(1, "0", "2"), ic(2, "0", "3"), ic(3, "0", "-2")}, "4 - 3*cos(t) + 2*sin(t)", ""},
		{"y''' + y' = 0", []ODECondition{ic(0, "0", "1"), ic(0, "0", "1")}, "C2*(-1 + cos(t)) + C3*sin(t) + 1", "C2,C3"},
		// Symbolic values.
		{"y''' + y' = 0", []ODECondition{ic(0, "0", "a"), ic(1, "0", "b"), ic(2, "0", "c")}, "a+c + (-c)*cos(t) + b*sin(t)", ""},
		// Conditions at different points (a boundary-value problem).
		{"y'' + y = 0", []ODECondition{ic(0, "0", "1"), ic(0, "pi", "-1")}, "C2*sin(t) + cos(t)", "C2"},
		// One condition on a second-order equation: one constant remains.
		{"y'' + y = 0", []ODECondition{ic(0, "0", "1")}, "C2*sin(t) + cos(t)", "C2"},
	} {
		got := dsolveExplicit(t, tc.ode, tc.conditions...)
		if got.Solutions[0] != tc.want || strings.Join(got.Constants, ",") != tc.constants {
			t.Errorf("%s %v:\n got  %s with constants %v\n want %s with %q", tc.ode, tc.conditions, got.Solutions[0], got.Constants, tc.want, tc.constants)
		}
	}
	for _, tc := range []struct {
		ode        string
		conditions []ODECondition
		reason     string
	}{
		{"y''' + y' = 0", []ODECondition{ic(0, "0", "1"), ic(1, "0", "2"), ic(2, "0", "3"), ic(3, "0", "5")}, "inconsistent"},
		{"y'' + y = 0", []ODECondition{ic(0, "0", "1"), ic(0, "pi", "1")}, "inconsistent"},
		{"y' = y", []ODECondition{ic(0, "0", "1"), ic(1, "0", "2")}, "inconsistent"},
		// A point where the forcing function is not defined: a pole, and a point outside the domain.
		{"y'' + y = sec(t)", []ODECondition{ic(0, "pi/2", "1"), ic(1, "0", "1")}, "not defined at t = pi/2"},
		{"y''' + y' = 1/t", []ODECondition{ic(0, "0", "1")}, "not defined at t = 0"},
	} {
		got, err := DSolveExplicitString(tc.ode, "y", "t", tc.conditions)
		if err == nil || !strings.Contains(err.Error(), tc.reason) {
			t.Errorf("%s %v: got %+v, %v; want an error mentioning %q", tc.ode, tc.conditions, got, err, tc.reason)
		}
	}
	// Irrational roots: exact constants; the second is long, so it is compared by value.
	got := dsolveExplicit(t, "y''' - y = 0", ic(0, "0", "1"), ic(1, "0", "0"), ic(2, "0", "0"))
	if got.Solutions[0] != "1/3*exp(t) + 2/3*exp(-1/2*t)*cos(1/2*sqrt(3)*t)" {
		t.Errorf("y''' = y, y(0) = 1, y'(0) = y''(0) = 0: %s", got.Solutions[0])
	}
	got = dsolveExplicit(t, "y''' - 2*y = 0", ic(0, "0", "1"), ic(1, "0", "0"), ic(2, "0", "0"))
	opsAgree(t, got.Solutions[0], "1/3*exp(cbrt(2)*t) + 2/3*exp(-1/2*cbrt(2)*t)*cos(1/2*sqrt(3)*cbrt(2)*t)", dsolveTestPoints...)
}

func TestDSolveHigherOrderDeclines(t *testing.T) {
	for _, tc := range []struct{ ode, reason string }{
		// An irreducible quintic: the factor is named.
		{"y''''' - y' - y = 0", "the characteristic factor r^5 - r - 1 has no exact root representation here (degree 5)"},
		{"diff(y(t),t,16) + 2*diff(y(t),t,8) + y(t) = 0", "r^8 + 1"},
		// Parameters for which the roots are not a common shift of constant roots: at a = 0
		// the three roots coincide, so no single formula covers every value.
		{"y''' - a^3*y = 0", "the coefficients contain parameters"},
		{"y''' + a*y'' + y = 0", "the coefficients contain parameters"},
		// Variable coefficients and nonlinear equations.
		{"t*y''' + y = 0", "variable-coefficient"},
		{"y'''*y = 1", "no implemented symbolic ODE family"},
		{"y''' + y'^2 = 0", "no implemented symbolic ODE family"},
	} {
		got, err := DSolveExplicitString(tc.ode, "y", "t", nil)
		if err == nil || !strings.Contains(err.Error(), tc.reason) {
			t.Errorf("%s: got %+v, %v; want it declined with %q", tc.ode, got, err, tc.reason)
		}
	}
	// A parameter that only shifts the roots is solved: (r - a)^3.
	got := dsolveExplicit(t, "y''' - 3*a*y'' + 3*a^2*y' - a^3*y = 0")
	if got.Solutions[0] != "C1*exp(a*t) + C2*t*exp(a*t) + C3*t^2*exp(a*t)" {
		t.Errorf("(D - a)^3 y = 0: %s", got.Solutions[0])
	}
	got = dsolveExplicit(t, "y''' - 3*a*y'' + 3*a^2*y' - a^3*y = 0", ODECondition{0, "0", "1"}, ODECondition{1, "0", "0"}, ODECondition{2, "0", "b"})
	opsAgree(t, got.Solutions[0], "exp(a*t)*(1 - a*t + (a^2 + b)/2*t^2)", dsolveTestPoints...)
}

// Part B: the three defects in existing first- and second-order results.
func TestDSolveBernoulliWithCoefficientOnDerivative(t *testing.T) {
	got := dsolveExplicit(t, "t*y' + y = t^2*y^2")
	if got.Type != "bernoulli_first_order" || got.Solutions[0] != "1/(t*C1 - t^2)" {
		t.Errorf("t*y' + y = t^2*y^2: %+v", got)
	}
	if strings.Join(got.Singular, ",") != "0" || strings.Join(got.ValidWhere, ",") != "t != 0" {
		t.Errorf("t*y' + y = t^2*y^2: singular %v, valid where %v; want y = 0 and t != 0", got.Singular, got.ValidWhere)
	}
	// With a condition, the solution that satisfies it: the family member, or y = 0.
	opsAgree(t, dsolveExplicit(t, "t*y' + y = t^2*y^2", ODECondition{0, "1", "1"}).Solutions[0], "(-1)/(t^2 - 2*t)", dsolveTestPoints...)
	if got := dsolveExplicit(t, "t*y' + y = t^2*y^2", ODECondition{0, "1", "0"}); got.Solutions[0] != "0" {
		t.Errorf("y(1) = 0: %+v", got)
	}
	if got, err := DSolveExplicitString("t*y' + y = t^2*y^2", "y", "t", []ODECondition{{0, "0", "1"}}); err == nil {
		t.Errorf("y(0) = 1 at the singular point t = 0: %+v", got)
	}
	// Variations: a quotient coefficient, another exponent, and a form that already worked.
	for _, tc := range []struct{ ode, want string }{
		{"y' + y/t = t*y^3", "1/sqrt(t^2*C1 - 2*log(t)*t^2)"},
		{"y' + y/t = y^2", "1 / (t*C1 - log(t)*t)"},
		{"y' = y^2 - y", "exp(-t) / (C1 + exp(-t))"},
	} {
		got := dsolveExplicit(t, tc.ode)
		if got.Solutions[0] != tc.want || strings.Join(got.Singular, ",") != "0" {
			t.Errorf("%s: %+v, want %s and the singular solution 0", tc.ode, got, tc.want)
		}
	}
}

func TestDSolveVariationOfParametersIsReal(t *testing.T) {
	for _, tc := range []struct{ ode, want string }{
		{"y'' + 9*y = sec(3*t)", "C1*cos(3*t) + C2*sin(3*t) + 1/3*t*sin(3*t) - 1/18*cos(3*t)*log(1+tan(3*t)^2)"},
		{"y'' + y = sec(t)", "C1*cos(t) + C2*sin(t) + t*sin(t) + cos(t)*log(cos(t))"},
		{"y'' + 4*y = csc(2*t)", "C1*cos(2*t) + C2*sin(2*t) + 1/4*sin(2*t)*log(sin(2*t)) - 1/2*t*cos(2*t)"},
	} {
		got := dsolveExplicit(t, tc.ode)
		if got.Solutions[0] != tc.want {
			t.Errorf("%s:\n got  %s\n want %s", tc.ode, got.Solutions[0], tc.want)
		}
	}
	// No logarithm of a negative number and no doubled sign in any of these.
	for _, ode := range []string{"y'' + 9*y = sec(3*t)", "y'' + y = tan(t)", "y'' + y = sec(t)", "y'' + y = cot(t)", "y'' - 2*y' + y = exp(t)/t"} {
		s := dsolveExplicit(t, ode).Solutions[0]
		if compact := strings.ReplaceAll(s, " ", ""); strings.Contains(compact, "log(-1)") || strings.Contains(compact, "--") || strings.Contains(compact, "+-") {
			t.Errorf("%s: %s", ode, s)
		}
	}
	// The textbook form of the first, by value: -1/18*log(1 + tan^2) = 1/9*log(cos) for cos > 0.
	opsAgree(t, dsolveExplicit(t, "y'' + 9*y = sec(3*t)").Solutions[0],
		"C1*cos(3*t) + C2*sin(3*t) + 1/3*t*sin(3*t) + 1/9*cos(3*t)*log(cos(3*t))",
		map[string]complex128{"t": 0.2, "C1": 0.9, "C2": -1.3}, map[string]complex128{"t": -0.4, "C1": 0.3, "C2": 0.8})
}

func TestDSolveLinearResultsAreTidy(t *testing.T) {
	ic := func(order int, point, value string) ODECondition { return ODECondition{order, point, value} }
	for _, tc := range []struct {
		ode        string
		conditions []ODECondition
		want       string
	}{
		{"4*y'' - y = t - 2 - 5*cos(t) - exp(-t/2)", nil, "C1*exp(1/2*t) + C2*exp(-1/2*t) - t + 2 + cos(t) + 1/4*t*exp(-1/2*t)"},
		{"y' = 32 - y", []ODECondition{ic(0, "0", "0")}, "32 - 32*exp(-t)"},
		{"y' + y = t", nil, "C1*exp(-t) + t - 1"},
		{"y' + y = t", []ODECondition{ic(0, "0", "1")}, "t - 1 + 2*exp(-t)"},
		{"y'' + y = sin(t)", nil, "C1*cos(t) + C2*sin(t) - 1/2*t*cos(t)"},
		{"y'' + y = sin(t)", []ODECondition{ic(0, "0", "0"), ic(1, "0", "1")}, "-1/2*t*cos(t) + 3/2*sin(t)"},
		{"y'' + 4*y = t", []ODECondition{ic(0, "0", "0"), ic(1, "0", "0")}, "1/4*t - 1/8*sin(2*t)"},
		{"y'' + 2*y' + y = t^2", nil, "C1*exp(-t) + C2*t*exp(-t) + t^2 - 4*t + 6"},
		{"y'' = t", nil, "C1 + C2*t + 1/6*t^3"},
		{"y'' - y = cosh(t)", nil, "C1*exp(t) + C2*exp(-t) + 1/4*t*exp(t) - 1/4*t*exp(-t)"},
		// Unchanged second-order homogeneous texts.
		{"16*y'' + 8*y' + 145*y = 0", nil, "C1*(exp(-1/4*t)*cos(3*t)) + C2*(exp(-1/4*t)*sin(3*t))"},
		{"y'' - 2*y' - y = 0", nil, "C1*exp((2 + sqrt(8))/2*t) + C2*exp((2 - sqrt(8))/2*t)"},
		{"y'' + y' + y = 0", nil, "C1*exp((-1/2)*t)*cos(sqrt(3)/2*t) + C2*exp((-1/2)*t)*sin(sqrt(3)/2*t)"},
	} {
		got := dsolveExplicit(t, tc.ode, tc.conditions...)
		if got.Solutions[0] != tc.want {
			t.Errorf("%s %v:\n got  %s\n want %s", tc.ode, tc.conditions, got.Solutions[0], tc.want)
		}
		if strings.Contains(got.Solutions[0], "tan(") {
			t.Errorf("%s: half-angle form %s", tc.ode, got.Solutions[0])
		}
	}
}

func dsRats(values ...int64) []*big.Rat {
	out := make([]*big.Rat, len(values))
	for i, v := range values {
		out[i] = big.NewRat(v, 1)
	}
	return out
}

// The characteristic roots: counted with multiplicity they cover the degree, and a factor
// without a closed form is an error that names it.
func TestDSolveCCRoots(t *testing.T) {
	for _, tc := range []struct {
		coeffs []*big.Rat // a_0..a_n
		roots  int        // distinct roots, a conjugate pair counted once
	}{
		{dsRats(-1, -6, -5, 12), 3},
		{dsRats(1, 0, 2, 0, 1), 1},   // (r^2 + 1)^2
		{dsRats(4, 0, 0, 0, 1), 2},   // two pairs
		{dsRats(0, 0, 0, -1, 1), 2},  // r^3*(r - 1)
		{dsRats(1, 0, -10, 0, 1), 4}, // irrational biquadratic
		{dsRats(-2, 0, 0, 1), 2},     // Cardano
		{dsRats(1, -3, 0, 1), 3},     // three real roots
		{dsRats(-1, 0, 0, 0, 0, 0, 1), 4},
	} {
		roots, err := dsolveCCRoots(tc.coeffs)
		if err != nil {
			t.Errorf("%v: %v", tc.coeffs, err)
			continue
		}
		total := 0
		for _, r := range roots {
			if r.isPair() {
				total += 2 * r.mult
			} else {
				total += r.mult
			}
		}
		if len(roots) != tc.roots || total != len(tc.coeffs)-1 {
			t.Errorf("%v: %d roots covering degree %d, want %d covering %d", tc.coeffs, len(roots), total, tc.roots, len(tc.coeffs)-1)
		}
	}
	if _, err := dsolveCCRoots(dsRats(-1, -1, 0, 0, 0, 1)); err == nil || !strings.Contains(err.Error(), "r^5 - r - 1") {
		t.Errorf("r^5 - r - 1: %v", err)
	}
}

// Undetermined coefficients in the exponential-polynomial ring: the answer is certified by
// applying the operator, so a wrong one cannot be returned; forcing outside the ring is declined.
func TestDSolveUCParticular(t *testing.T) {
	for _, tc := range []struct {
		coeffs        []*big.Rat
		forcing, want string
	}{
		{dsRats(0, 1, 0, 1), "sin(t)", "-1/2*t*sin(t)"},
		{dsRats(-1, 3, -3, 1), "exp(t)", "1/6*t^3*exp(t)"},
		{dsRats(1, 0, 1), "t*exp(t)", "1/2*t*exp(t) - 1/2*exp(t)"},
		{dsRats(1, 0, 1), "sin(t)*cos(t)", "-1/6*sin(2*t)"},
		{dsRats(-1, 0, 1), "cosh(t)", "1/4*t*exp(t) - 1/4*t*exp(-t)"},
		{dsRats(0, 0, 1), "(t + 1)^2", "1/12*t^4 + 1/3*t^3 + 1/2*t^2"},
	} {
		got, ok := dsolveUCParticular(tc.coeffs, tc.forcing, "t")
		if !ok || got != tc.want {
			t.Errorf("P = %v, f = %s: %q, %v; want %q", tc.coeffs, tc.forcing, got, ok, tc.want)
		}
	}
	for _, forcing := range []string{"sec(t)", "1/t", "exp(t^2)", "log(t)", "sin(a*t)"} {
		if got, ok := dsolveUCParticular(dsRats(1, 0, 1), forcing, "t"); ok {
			t.Errorf("f = %s: %q, want it declined", forcing, got)
		}
	}
}

// The helpers that retype expressions keep their value.
func TestDSolveRetypingKeepsValue(t *testing.T) {
	points := []map[string]complex128{{"t": 0.37, "a": 0.7, "C1": 0.9}, {"t": 1.21, "a": -0.4, "C1": 0.3}}
	for _, text := range []string{
		"a*exp(a*t)*cos(2*t) + exp(a*t)*(-2*sin(2*t)) + a*(exp(a*t)*cos(2*t))",
		"(t + 1)*(t - 1)*exp(t) - t^2*exp(t)",
		"sin(t)/(1 + t^2) - 3*sin(t)/(1 + t^2) + (t + a)^2",
		"-(t*exp(t))/2 + (1/4)*t*exp(t)*3 - C1*t^(-2)",
	} {
		parsed, err := parseStandaloneExpr(text)
		if err != nil {
			t.Fatal(err)
		}
		opsAgree(t, ast.Format(dsolveCollectTerms(parsed, "t")), text, points...)
		opsAgree(t, ast.Format(dsolveFoldConstants(parsed)), text, points...)
		if tidy, ok := dsolveTidySum(text, "t"); !ok {
			t.Errorf("dsolveTidySum(%q) failed", text)
		} else {
			opsAgree(t, tidy, text, points...)
		}
	}
	// Like terms are added: three products become two.
	parsed, _ := parseStandaloneExpr("a*exp(a*t)*cos(2*t) + exp(a*t)*(-2*sin(2*t)) + a*(exp(a*t)*cos(2*t))")
	if got := ast.Format(dsolveCollectTerms(parsed, "t")); strings.Count(got, "exp(") != 2 {
		t.Errorf("dsolveCollectTerms did not merge like terms: %s", got)
	}
	// Products of circular functions and exponentials, as the integrator should see them.
	for _, tc := range []struct{ product, want string }{
		{"sin(3*t)*sec(3*t)", "tan(3*t)"},
		{"cos(3*t)*sec(3*t)", "1"},
		{"exp(-t)*(exp(t)/t)", "1/t"},
	} {
		parsed, _ := parseStandaloneExpr(tc.product)
		var parts []string
		for _, e := range dsolveNormalizeProduct(parsed, "t") {
			parts = append(parts, ast.Format(e))
		}
		if got := strings.Join(parts, " + "); got != tc.want {
			t.Errorf("dsolveNormalizeProduct(%s) = %s, want %s", tc.product, got, tc.want)
		}
	}
	// sin(t)*tan(t) = sin(t)^2/cos(t) = sec(t) - cos(t): two products, the same value.
	parsed, _ = parseStandaloneExpr("sin(t)*tan(t)")
	parts := dsolveNormalizeProduct(parsed, "t")
	if len(parts) != 2 {
		t.Fatalf("dsolveNormalizeProduct(sin(t)*tan(t)) has %d parts, want 2", len(parts))
	}
	opsAgree(t, "("+ast.Format(parts[0])+") + ("+ast.Format(parts[1])+")", "sin(t)*tan(t)", points...)
}

// Quartic factors that are not quadratics in r^2: Ferrari's method (Cox, Galois Theory,
// sec. 12.1 C). A rational root of the resolvent gives nested square roots; otherwise the
// resolvent root is itself a cubic irrationality. Every result has passed the check of
// DSolveExplicitString against the equation.
func TestDSolveQuarticFerrari(t *testing.T) {
	for _, tc := range []struct{ ode, want string }{
		// r^4 + r^3 + r^2 + r + 1: the resolvent has the rational root 2.
		{"y'''' + y''' + y'' + y' + y = 0", "C1*exp((-1/4 + 1/4*sqrt(5))*t)*cos(1/2*sqrt(5/2 + 1/2*sqrt(5))*t) + C2*exp((-1/4 + 1/4*sqrt(5))*t)*sin(1/2*sqrt(5/2 + 1/2*sqrt(5))*t) + C3*exp((-1/4 - 1/4*sqrt(5))*t)*cos(1/2*sqrt(5/2 - 1/2*sqrt(5))*t) + C4*exp((-1/4 - 1/4*sqrt(5))*t)*sin(1/2*sqrt(5/2 - 1/2*sqrt(5))*t)"},
		// Two real roots and a complex pair.
		{"y'''' - 4*y''' + 2*y = 0", "C1*exp((1 + sqrt(2) + 1/2*sqrt(4 + 4*sqrt(2)))*t) + C2*exp((1 + sqrt(2) - 1/2*sqrt(4 + 4*sqrt(2)))*t) + C3*exp((1 - sqrt(2))*t)*cos(1/2*sqrt(-4 + 4*sqrt(2))*t) + C4*exp((1 - sqrt(2))*t)*sin(1/2*sqrt(-4 + 4*sqrt(2))*t)"},
		// A quadratic in (r + 1)^2: the biquadratic roots, moved by -1.
		{"y'''' + 4*y''' + 6*y'' + 4*y' + 5*y = 0", "C1*cos(t) + C2*sin(t) + C3*exp(-2*t)*cos(t) + C4*exp(-2*t)*sin(t)"},
	} {
		if got := dsolveExplicit(t, tc.ode); got.Solutions[0] != tc.want || got.Order != 4 {
			t.Errorf("%s:\n got %s\nwant %s", tc.ode, got.Solutions[0], tc.want)
		}
	}
	// Irrational resolvent roots: three real ones (r^4 + r + 1) and one real one (r^4 - r - 1).
	for _, ode := range []string{"y'''' + y' + y = 0", "y'''' - y' - y = 0", "y'''' - 2*y''' + y'' - 3*y' + y = 0"} {
		if got := dsolveExplicit(t, ode); len(got.Constants) != 4 {
			t.Errorf("%s: constants %v, want four", ode, got.Constants)
		}
	}
	// The roots themselves, against the polynomial.
	for _, coeffs := range [][]*big.Rat{dsRats(1, 1, 0, 0, 1), dsRats(-1, -1, 0, 0, 1), dsRats(2, 0, 0, -4, 1), dsRats(7, -3, 5, 2, 1), dsRats(3, 1, -6, 1, 1)} {
		roots, err := dsolveCCRoots(coeffs)
		if err != nil {
			t.Errorf("%s: %v", dsRPText(coeffs), err)
			continue
		}
		if !dsCCRootsCheck(dsRPMonic(coeffs), roots) {
			t.Errorf("%s: the roots %+v do not check", dsRPText(coeffs), roots)
		}
	}
}

// Euler-Cauchy equations (Kreyszig sec. 2.5, 3.2 Example 4, 3.3 Example 2): real, repeated and
// complex roots of the auxiliary polynomial, any order, with forcing and with conditions.
func TestDSolveEulerCauchy(t *testing.T) {
	for _, tc := range []struct {
		ode, want string
		order     int
		conds     []ODECondition
	}{
		{"t^2*y'' + t*y' - y = 0", "C1*t + C2*t^(-1)", 2, nil},
		{"y'' + y'/t - y/t^2 = 0", "C1*t + C2*t^(-1)", 2, nil},
		// Kreyszig 2.5 Example 2 (double root) and Example 3 (complex roots).
		{"t^2*y'' - 5*t*y' + 9*y = 0", "C1*t^3 + C2*t^3*log(t)", 2, nil},
		{"t^2*y'' + 0.6*t*y' + 16.04*y = 0", "C1*t^(1/5)*cos(4*log(t)) + C2*t^(1/5)*sin(4*log(t))", 2, nil},
		// A triple root at order three.
		{"t^3*y''' + t*y' - y = 0", "C1*t + C2*t*log(t) + C3*t*log(t)^2", 3, nil},
		// Kreyszig 3.3 Example 2: y_p = x^4*(ln x - 11/6)/6.
		{"t^3*y''' - 3*t^2*y'' + 6*t*y' - 6*y = t^4*log(t)", "C1*t^3 + C2*t^2 + C3*t + 1/6*t^4*log(t) - 11/36*t^4", 3, nil},
		{"t^2*y'' - 4*t*y' + 6*y = 21*t^(-4)", "C1*t^3 + C2*t^2 + 1/2*t^(-4)", 2, nil},
		// Irrational exponents are written with exp and log.
		{"t^2*y'' - t*y' - y = 0", "C1*exp((1 + sqrt(2))*log(t)) + C2*exp((1 - sqrt(2))*log(t))", 2, nil},
		// Kreyszig 3.2 Example 4.
		{"t^3*y''' - 3*t^2*y'' + 6*t*y' - 6*y = 0", "-t^3 + t^2 + 2*t", 3, []ODECondition{{0, "1", "2"}, {1, "1", "1"}, {2, "1", "-4"}}},
		{"t^2*y'' + t*y' + 9*y = 0", "(5/6)*sin(3*log(t))", 2, []ODECondition{{0, "1", "0"}, {1, "1", "5/2"}}},
	} {
		got := dsolveExplicit(t, tc.ode, tc.conds...)
		if got.Solutions[0] != tc.want || got.Type != "euler_cauchy_linear" || got.Order != tc.order ||
			len(got.ValidWhere) != 1 || got.ValidWhere[0] != "t > 0" {
			t.Errorf("%s: %+v, want %q of order %d", tc.ode, got, tc.want, tc.order)
		}
	}
	for _, tc := range []struct {
		ode, reason string
		conds       []ODECondition
	}{
		{"t^2*y'' + t*y' + y = sin(t)", "y_p", nil},
		{"t^5*y''''' + y = 0", "degree 5", nil},
		{"t^2*y'' - 5*t*y' + 9*y = 0", "not defined at t = 0", []ODECondition{{0, "0", "2"}, {1, "1", "1"}}},
	} {
		if _, err := DSolveExplicitString(tc.ode, "y", "t", tc.conds); err == nil || !strings.Contains(err.Error(), tc.reason) {
			t.Errorf("%s: error %v, want one that mentions %q", tc.ode, err, tc.reason)
		}
	}
	// The auxiliary polynomial of sum a_k*x^k*y^(k) is sum a_k*m*(m-1)*...*(m-k+1).
	if got := dsRPText(dsolveEulerCauchyAuxiliary(dsRats(-6, 6, -3, 1))); got != "r^3 - 6*r^2 + 11*r - 6" {
		t.Errorf("auxiliary polynomial %s, want r^3 - 6*r^2 + 11*r - 6 (Kreyszig 3.2 Example 4)", got)
	}
}

// Reduction of order (Coddington-Levinson Ch.3 sec. 6 p. 84, Kreyszig sec. 2.1 (9)).
func TestDSolveReductionOfOrder(t *testing.T) {
	for _, tc := range []struct {
		ode, known, want string
		conds            []ODECondition
	}{
		// Kreyszig 2.1 Example 7: y2 = x*ln|x| + 1.
		{"(t^2 - t)*y'' - t*y' + y = 0", "t", "t*C1 + (log(t)*t + 1)*C2", nil},
		{"(t^2 - t)*y'' - t*y' + y = 0", "t", "-t*log(t) + t*log(2) + t - 1", []ODECondition{{0, "2", "1"}, {1, "2", "0"}}},
		// A nonhomogeneous equation: the forcing goes to the reduced equation unchanged.
		{"t*y'' - (t + 1)*y' + y = t^2", "exp(t)", "C1*exp(t) + C2*(-t - 1) - t^2 - 2*t - 2", nil},
		// Order three: the reduced equation has order two and is an Euler-Cauchy equation.
		{"t^3*y''' - 3*t^2*y'' + 6*t*y' - 6*y = 0", "t", "t*C1 + (1/2)*t^3*C2 + t^2*C3", nil},
	} {
		got, err := DSolveWithKnownSolutionString(tc.ode, "y", "t", tc.known, tc.conds)
		if err != nil {
			t.Errorf("%s with %s: %v", tc.ode, tc.known, err)
			continue
		}
		if len(got.Solutions) != 1 || got.Solutions[0] != tc.want || got.Type != "reduction_of_order" {
			t.Errorf("%s with %s: %+v, want %q", tc.ode, tc.known, got, tc.want)
		}
	}
	for _, tc := range []struct{ ode, known, reason string }{
		{"(t^2 - t)*y'' - t*y' + y = 0", "t^2", "could not be confirmed as a solution"},
		{"(t^2 - t)*y'' - t*y' + y = 0", "0", "nonzero"},
		{"y'' + sin(y) = 0", "t", "linear"},
		{"y' + y = 0", "exp(-t)", "order two or more"},
		{"t^2*y''' - t*y'' - (t + 1)*t*y' + (t + 1)*y = 0", "t", "reduced equation of order 2"},
		// The reduced equation t^2*w'' + 2*t*w' - (t^2 + 2)*w = 0 has Bessel functions of order 3/2.
		{"t*y''' - y'' - t*y' + y = 0", "t", "which reduction of order needs"},
	} {
		if _, err := DSolveWithKnownSolutionString(tc.ode, "y", "t", tc.known, nil); err == nil || !strings.Contains(err.Error(), tc.reason) {
			t.Errorf("%s with %s: error %v, want one that mentions %q", tc.ode, tc.known, err, tc.reason)
		}
	}
}

// First-order linear systems with constant coefficients (Coddington-Levinson Ch.3 sec. 4,
// Kreyszig sec. 4.3). DSolveLinearSystemString has checked each result against the equations.
func TestDSolveLinearSystem(t *testing.T) {
	for _, tc := range []struct {
		equations, functions, conditions, want []string
	}{
		// Kreyszig 4.3 Example 1: eigenvalues -2 and -4, eigenvectors (1, 1) and (1, -1).
		{[]string{"x' = -3*x + y", "y' = x - 3*y"}, []string{"x", "y"}, nil,
			[]string{"C1*exp(-2*t) - C2*exp(-4*t)", "C1*exp(-2*t) + C2*exp(-4*t)"}},
		// A complex pair, and one with a real part.
		{[]string{"x' = -y", "y' = x"}, []string{"x", "y"}, nil,
			[]string{"-C1*sin(t) + C2*cos(t)", "C1*cos(t) + C2*sin(t)"}},
		{[]string{"x' = -x + 2*y", "y' = -2*x - y"}, []string{"x", "y"}, nil,
			[]string{"-C1*exp(-t)*sin(2*t) + C2*exp(-t)*cos(2*t)", "-C1*exp(-t)*cos(2*t) - C2*exp(-t)*sin(2*t)"}},
		// A double eigenvalue with one eigenvector: the columns of exp(t*A).
		{[]string{"x' = 3*x - 4*y", "y' = x - y"}, []string{"x", "y"}, nil,
			[]string{"C1*(2*t*exp(t) + exp(t)) - 4*C2*t*exp(t)", "C1*t*exp(t) + C2*(-2*t*exp(t) + exp(t))"}},
		// A double eigenvalue with two eigenvectors.
		{[]string{"x' = x", "y' = y"}, []string{"x", "y"}, nil, []string{"C1*exp(t)", "C2*exp(t)"}},
		// Irrational eigenvalues.
		{[]string{"x' = x + y", "y' = x"}, []string{"x", "y"}, nil,
			[]string{"C1*(1/2*sqrt(5) + 1/2)*exp((1/2 + 1/2*sqrt(5))*t) + C2*exp((1/2 - 1/2*sqrt(5))*t)", "C1*exp((1/2 + 1/2*sqrt(5))*t) + C2*(-1/2*sqrt(5) - 1/2)*exp((1/2 - 1/2*sqrt(5))*t)"}},
		// Forcing terms, polynomial and resonant.
		{[]string{"x' = 2*x - 4*y + 2*t^2 + 10*t", "y' = x - 3*y + t^2 + 9*t + 3"}, []string{"x", "y"}, nil,
			[]string{"4*C1*exp(t) + C2*exp(-2*t) - t^2", "C1*exp(t) + C2*exp(-2*t) + 3*t"}},
		{[]string{"x' = y + sin(t)", "y' = -x"}, []string{"x", "y"}, nil,
			[]string{"-C1*sin(t) + C2*cos(t) + 1/2*t*sin(t) - 1/2*cos(t)", "-C1*cos(t) - C2*sin(t) + 1/2*t*cos(t)"}},
		// Conditions.
		{[]string{"x' = -y", "y' = x"}, []string{"x", "y"}, []string{"x(0) = 1", "y(0) = 0"}, []string{"cos(t)", "sin(t)"}},
		{[]string{"x' = 3*x - 4*y", "y' = x - y"}, []string{"x", "y"}, []string{"x(0) = 1", "y(0) = 2"},
			[]string{"-6*t*exp(t) + exp(t)", "-3*t*exp(t) + 2*exp(t)"}},
	} {
		got, err := DSolveLinearSystemString(tc.equations, tc.functions, "t", tc.conditions)
		if err != nil {
			t.Errorf("%v: %v", tc.equations, err)
			continue
		}
		if strings.Join(got.Solutions, " | ") != strings.Join(tc.want, " | ") || got.Type != "linear_system_constant_coefficients" {
			t.Errorf("%v %v:\n got %q\nwant %q", tc.equations, tc.conditions, got.Solutions, tc.want)
		}
	}
	// Solved and checked, without a pinned form: three equations, derivatives that are mixed,
	// a cubic characteristic polynomial without rational roots.
	for _, equations := range [][]string{
		{"x' = y", "y' = z", "z' = x"},
		{"x' + y' = x", "x' - y' = y + exp(t)", "z' = z"},
		{"x' = y", "y' = z", "z' = x + y"},
		{"x' = 2*x + y", "y' = 2*y + z", "z' = 2*z + t*exp(2*t)"},
	} {
		got, err := DSolveLinearSystemString(equations, []string{"x", "y", "z"}, "t", nil)
		if err != nil || len(got.Solutions) != 3 || len(got.Constants) != 3 {
			t.Errorf("%v: %+v, %v", equations, got, err)
		}
	}
	for _, tc := range []struct {
		equations, functions, conditions []string
		reason                           string
	}{
		{[]string{"x' = x*y", "y' = x"}, []string{"x", "y"}, nil, "not linear"},
		{[]string{"x' = t*x", "y' = x"}, []string{"x", "y"}, nil, "constant rational coefficients"},
		{[]string{"x' + y' = x", "x' + y' = y"}, []string{"x", "y"}, nil, "singular"},
		{[]string{"x' = y", "y' = -x + tan(t)"}, []string{"x", "y"}, nil, "forcing term tan(t)"},
		{[]string{"x' = y"}, []string{"x", "y"}, nil, "as many equations"},
		{[]string{"x' = x + 2*y", "y' = 3*x + 2*y"}, []string{"x", "y"}, []string{"x(0) = 1", "x(0) = 2"}, "inconsistent"},
		{[]string{"x' = x + 2*y", "y' = 3*x + 2*y"}, []string{"x", "y"}, []string{"x'(0) = 1"}, "derivative"},
		{[]string{"x' = x + 2*y", "y' = 3*x + 2*y"}, []string{"x", "y"}, []string{"z(0) = 1"}, "one of the functions"},
	} {
		if _, err := DSolveLinearSystemString(tc.equations, tc.functions, "t", tc.conditions); err == nil || !strings.Contains(err.Error(), tc.reason) {
			t.Errorf("%v %v: error %v, want one that mentions %q", tc.equations, tc.conditions, err, tc.reason)
		}
	}
}

// The matrix exponential of the systems solver, exactly: X(0) = I and X' = A*X are checked
// inside dsolveSystemExponentialColumns, here on a nilpotent block and a rotation block.
func TestDSolveSystemExponential(t *testing.T) {
	rat := func(rows ...[]int64) dsRatMatrix {
		m := make(dsRatMatrix, len(rows))
		for i, row := range rows {
			m[i] = dsRats(row...)
		}
		return m
	}
	for _, tc := range []struct {
		a    dsRatMatrix
		want string
	}{
		{rat([]int64{0, 1, 0}, []int64{0, 0, 1}, []int64{0, 0, 0}), "1 0 0 | t 1 0 | 1/2*t^2 t 1"},
		{rat([]int64{0, -1, 0, 0}, []int64{1, 0, 0, 0}, []int64{0, 0, 0, -1}, []int64{0, 0, 1, 0}), "cos(t) sin(t) 0 0 | -sin(t) cos(t) 0 0 | 0 0 cos(t) sin(t) | 0 0 -sin(t) cos(t)"},
	} {
		p, _ := dsSystemCharacteristic(tc.a)
		roots, err := dsolveCCRoots(p)
		if err != nil {
			t.Fatal(err)
		}
		columns, err := dsolveSystemExponentialColumns(tc.a, p, roots, "t")
		if err != nil {
			t.Errorf("%v: %v", tc.a, err)
			continue
		}
		var texts []string
		for _, column := range columns {
			texts = append(texts, strings.Join(column, " "))
		}
		if got := strings.Join(texts, " | "); got != tc.want {
			t.Errorf("exp(t*A) columns %q, want %q", got, tc.want)
		}
	}
}
