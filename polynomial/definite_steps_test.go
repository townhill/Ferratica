package polynomial

import (
	"fmt"
	"math"
	"strings"
	"testing"
)

// An antiderivative such as heaviside(x-1/2)*exp(x) jumps where the step does, so its end values alone
// are not the integral.

// definiteReportValue is the value of a definite integral in exact and in numeric form.
func definiteReportValue(t *testing.T, expr, lower, upper string) (string, float64) {
	t.Helper()
	report, err := DefiniteIntegrateReport(expr, "x", lower, upper)
	if err != nil {
		t.Errorf("%s from %s to %s: %v", expr, lower, upper, err)
		return "", math.NaN()
	}
	return report.Value, realValueAt(t, report.Value, "x", 0)
}

func TestDefiniteExponentialTimesStep(t *testing.T) {
	for _, c := range []struct{ expr, want string }{
		{"exp(x)*heaviside(x-1/2)", "exp(2)-exp(1/2)"},
		{"exp(x)*heaviside(x)", "exp(2)-1"},
		{"exp(x)*heaviside(1-x)", "exp(1)-exp(-2)"},
		{"exp(-x)*heaviside(x-1)", "exp(-1)-exp(-2)"},
		{"x*exp(x^2)*heaviside(x-1)", "(exp(4)-exp(1))/2"},
		{"cos(x)*exp(sin(x))*heaviside(x-1/2)", "exp(sin(2))-exp(sin(1/2))"},
		{"exp(x)*heaviside(x-1/2)*heaviside(3/2-x)", "exp(3/2)-exp(1/2)"},
		{"exp(-2*x)*heaviside(x-1)*floor(x)", "(exp(-2)-exp(-4))/2"},
	} {
		text, value := definiteReportValue(t, c.expr, "-2", "2")
		if want := realValueAt(t, c.want, "x", 0); !(math.Abs(value-want) <= 1e-12*(1+math.Abs(want))) {
			t.Errorf("%s = %s, want %s", c.expr, text, c.want)
		}
		if strings.Contains(text, "heaviside") || strings.Contains(text, "floor") {
			t.Errorf("%s = %s holds a step", c.expr, text)
		}
	}
	if text, value := definiteReportValue(t, "x*exp(x^2)*heaviside(x)+2^x", "-1", "1"); !(math.Abs(value-(math.E-1)/2-1.5/math.Ln2) < 1e-12) {
		t.Errorf("the sum with a step is %s", text)
	}
}

func TestIteratedExponentialTimesStep(t *testing.T) {
	report, err := IteratedIntegrateReport("exp(x)*heaviside(x-1/2)", []IntegrationRange{{"x", "0", "1"}, {"y", "0", "1"}})
	if err != nil {
		t.Fatal(err)
	}
	if got, want := realValueAt(t, report.Value, "x", 0), math.E-math.Sqrt(math.E); math.Abs(got-want) > 1e-12 {
		t.Errorf("the double integral is %s", report.Value)
	}
}

// TestDefiniteStepsAgreeWithNumbers compares integrals of a step times a smooth function with the
// Gauss rule between the jumps, with the jump inside the interval, outside it and at an end.
func TestDefiniteStepsAgreeWithNumbers(t *testing.T) {
	step := func(x float64) float64 { return (1 + math.Copysign(1, x)) / 2 }
	steps := []struct {
		text string
		f    func(float64) float64
	}{
		{"heaviside(x-1)", func(x float64) float64 { return step(x - 1) }},
		{"heaviside(1-2*x)", func(x float64) float64 { return step(1 - 2*x) }},
		{"sign(x-1)", func(x float64) float64 { return math.Copysign(1, x-1) }},
		{"floor(x)", math.Floor},
		{"floor(2*x)", func(x float64) float64 { return math.Floor(2 * x) }},
		{"piecewise(2, x < 1, -3)", func(x float64) float64 { return 2 - 5*step(x-1) }},
		{"heaviside(x-1)*sign(x)*floor(x)", func(x float64) float64 { return step(x-1) * math.Copysign(1, x) * math.Floor(x) }},
	}
	smooth := []struct {
		text string
		f    func(float64) float64
	}{
		{"exp(x)", math.Exp},
		{"x", func(x float64) float64 { return x }},
		{"sin(x)", math.Sin},
		{"x*exp(x^2)", func(x float64) float64 { return x * math.Exp(x*x) }},
	}
	intervals := []struct {
		lower, upper string
		a, b         float64
	}{
		{"-1", "2", -1, 2}, {"1/4", "7/4", 0.25, 1.75}, {"6/5", "3/2", 1.2, 1.5}, {"-1/4", "1", -0.25, 1}, {"1", "3/2", 1, 1.5}, {"2", "-1", 2, -1},
	}
	for _, s := range steps {
		for _, g := range smooth {
			for _, r := range intervals {
				expr := fmt.Sprintf("%s*%s", g.text, s.text)
				// Every jump is at a multiple of 1/2.
				lo, hi, sign := r.a, r.b, 1.0
				if lo > hi {
					lo, hi, sign = hi, lo, -1
				}
				want := 0.0
				for a := lo; a < hi; {
					b := math.Min(hi, math.Floor(2*a+1)/2)
					part, ok := definiteAdaptiveGauss(func(x float64) (complex128, bool) { return complex(g.f(x)*s.f(x), 0), true }, a, b)
					if !ok {
						t.Fatalf("no numeric value for %s", expr)
					}
					want += sign * real(part)
					a = b
				}
				if text, value := definiteReportValue(t, expr, r.lower, r.upper); !(math.Abs(value-want) <= 1e-7*(1+math.Abs(want))) {
					t.Errorf("%s from %s to %s = %s (%v), want %v", expr, r.lower, r.upper, text, value, want)
				}
			}
		}
	}
}

// TestDefiniteUnverifiedIsCompared pins the second guard: the end values of an antiderivative that
// jumps are refuted by the quadrature, also when they are written with the step.
func TestDefiniteUnverifiedIsCompared(t *testing.T) {
	lower, upper := mustParse(t, "-2"), mustParse(t, "2")
	for _, c := range []struct {
		integrand, value string
		refuted          bool
	}{
		{"exp(x)*heaviside(x-1/2)", "heaviside(2-1/2)*exp(2) - heaviside(-2-1/2)*exp(-2)", true},
		{"exp(x)*heaviside(x-1/2)", "exp(2) - exp(1/2)", false},
		{"exp(-2*x)*floor(x)", "-floor(2)*exp(-4)/2 + floor(-2)*exp(4)/2", true},
		{"a*exp(x)*heaviside(x-1/2)", "a*exp(2)", true},
		{"a*exp(x)*heaviside(x-1/2)", "a*(exp(2) - exp(1/2))", false},
	} {
		if got := definiteUnverifiedRefuted(c.integrand, "x", lower, upper, c.value); got != c.refuted {
			t.Errorf("%s, value %s: refuted = %v", c.integrand, c.value, got)
		}
	}
}
