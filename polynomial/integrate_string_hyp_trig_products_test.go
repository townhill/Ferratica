package polynomial

import (
	"math"
	"math/cmplx"
	"strings"
	"testing"
)

func TestHyperbolicTimesCircularWithOtherFactors(t *testing.T) {
	for _, c := range []struct{ expr, want string }{
		{"cosh(x)*cos(pi*x)", "(sinh(x)*cos(pi*x) + pi*cosh(x)*sin(pi*x))/(1 + pi^2)"},
		{"cosh(x)*cos(a*x)", "(sinh(x)*cos(a*x) + a*cosh(x)*sin(a*x))/(1 + a^2)"},
		{"cosh(x)*sin(pi*x)", "(sinh(x)*sin(pi*x) - pi*cosh(x)*cos(pi*x))/(1 + pi^2)"},
		{"sinh(x)*cos(a*x)", "(cosh(x)*cos(a*x) + a*sinh(x)*sin(a*x))/(1 + a^2)"},
		{"sin(pi*x)*sinh(x)", "(cosh(x)*sin(pi*x) - pi*sinh(x)*cos(pi*x))/(1 + pi^2)"},
		{"cosh(b*x+c)*cos(a*x+d)", "(b*sinh(b*x + c)*cos(a*x + d) + a*cosh(b*x + c)*sin(a*x + d))/(b^2 + a^2)"},
		{"cosh(x)*cos(sqrt(2)*x)", "(sinh(x)*cos(sqrt(2)*x) + sqrt(2)*cosh(x)*sin(sqrt(2)*x))/3"},
		{"cosh(a*x)*cos(a*x)", "(sinh(a*x)*cos(a*x) + cosh(a*x)*sin(a*x))/(2*a)"},
		{"cosh(pi*x)*sin(pi*x+1)", "(sinh(pi*x)*sin(pi*x + 1) - cosh(pi*x)*cos(pi*x + 1))/(2*pi)"},
		{"2*cosh(x)*cos(pi*x)/3", "((2/3)*(sinh(x)*cos(pi*x) + pi*cosh(x)*sin(pi*x)))/(1 + pi^2)"},
		// as before
		{"cosh(x)*cos(3*x)", "(1/10)*sinh(x)*cos(3*x) + (3/10)*cosh(x)*sin(3*x)"},
		{"exp(x)*cos(pi*x)", "(exp(x)*(cos(pi*x) + pi*sin(pi*x)))/(1 + pi^2)"},
	} {
		got, err := IntegrateString(c.expr, "x")
		if err != nil || got != c.want {
			t.Errorf("%s: %s, %v, want %s", c.expr, got, err, c.want)
			continue
		}
		requireDerivativeIs(t, got, c.expr)
	}
	// In a sum, and after the product of two circular or two hyperbolic functions is a sum.
	for _, expr := range []string{"sinh(x)*sin(pi*x)+x", "cosh(x)*(cos(pi*x)+1)", "sinh(x)*cos(a*x)*sin(b*x)", "sinh(x)*cosh(x)*cos(pi*x)"} {
		got, err := IntegrateString(expr, "x")
		if err != nil || strings.Contains(got, "Hypergeometric") {
			t.Errorf("%s: %s, %v", expr, got, err)
			continue
		}
		requireDerivativeIs(t, got, expr)
	}
}

// requireDerivativeIs compares the derivative of answer with expr, at a complex point and values of the
// other symbols.
func requireDerivativeIs(t *testing.T, answer, expr string) {
	t.Helper()
	derivative, err := DiffExprString(answer, "x")
	if err != nil {
		t.Fatal(err)
	}
	at := map[string]complex128{"x": complex(0.37, 0.21), "a": 1.3, "b": 0.7, "c": 0.4, "d": -0.6}
	got, ok1 := systemValue(derivative, at)
	want, ok2 := systemValue(expr, at)
	if !ok1 || !ok2 || cmplx.Abs(got-want) > 1e-12 {
		t.Errorf("the derivative of %s is %v, and %s is %v", answer, got, expr, want)
	}
}

// With a^2 + b^2 = 0 the formula divides by 0.
func TestHyperbolicTimesCircularWithoutDeterminant(t *testing.T) {
	for _, expr := range []string{"cosh(x)*cos(i*x)", "sinh(a*x)*sin(i*a*x)"} {
		if got, ok := tryIntegrateHypTrigProduct(mustParse(t, expr), "x"); ok {
			t.Errorf("%s: %s", expr, got)
		}
	}
}

func TestDefiniteHyperbolicTimesCircular(t *testing.T) {
	for _, c := range []struct {
		expr, lower, upper, want string
		value                    float64
	}{
		{"cosh(x)*cos(pi*x)", "-1", "1", "((-2)*sinh(1))/(pi^2 + 1)", -2 * math.Sinh(1) / (1 + math.Pi*math.Pi)},
		{"cosh(x)*sin(pi*x)", "-1", "1", "0", 0},
		{"sinh(x)*sin(pi*x)", "-1", "1", "", 2 * math.Pi * math.Sinh(1) / (1 + math.Pi*math.Pi)},
	} {
		got, value := definiteReportValue(t, c.expr, c.lower, c.upper)
		if c.want != "" && got != c.want || strings.Contains(got, "Hypergeometric") || math.Abs(value-c.value) > 1e-12 {
			t.Errorf("%s from %s to %s: %s = %v, want %s = %v", c.expr, c.lower, c.upper, got, value, c.want, c.value)
		}
	}
}
