package polynomial

import (
	"math"
	"strings"
	"testing"
)

func TestInverseLaplaceWritesStepsAndOscillationsPlainly(t *testing.T) {
	for _, c := range []struct{ transform, want string }{
		{"exp(-2*s)/s", "heaviside(t - 2)"},
		{"(s+3)/(s^2+2*s+5)", "exp(-t)*(cos(2*t) + sin(2*t))"},
		{"(s+3)/(s^2+4)", "cos(2*t) + (3/2)*sin(2*t)"},
		{"(2*s+3)/(s^2+4*s+13)", "exp(-2*t)*(2*cos(3*t) - (1/3)*sin(3*t))"},
		{"(s-1)/(s^2+1)", "cos(t) - sin(t)"},
		{"exp(-2*s)*(s+3)/(s^2+4)", "heaviside(t - 2)*(cos(2*(t - 2)) + (3/2)*sin(2*(t - 2)))"},
	} {
		got, err := InverseLaplaceWithConditions(c.transform, "s", "t")
		if err != nil || got.Result != c.want {
			t.Errorf("%s: %q, %v, want %q", c.transform, got.Result, err, c.want)
			continue
		}
		// the transform of the answer
		const s = 1.3
		laplaceMatches(t, got.Result, c.transform, s)
	}
	for _, name := range []string{"u", "step", "heaviside"} {
		if got, err := LaplaceString(name+"(t-2)", "t", "s"); err != nil || math.Abs(realValueAt(t, got, "s", 1.3)-math.Exp(-2.6)/1.3) > 1e-12 {
			t.Errorf("%s(t-2): %q, %v", name, got, err)
		}
	}
}

// laplaceMatches compares a transform at s with a Simpson rule for the function f of t, with a step at 2.
func laplaceMatches(t *testing.T, f, transform string, s float64) {
	t.Helper()
	const end, n = 32.0, 32000
	e, err := parseStandaloneExpr(strings.ReplaceAll(f, "heaviside(t - 2)", "1"))
	if err != nil {
		t.Fatal(err)
	}
	from := 0.0
	if strings.Contains(f, "heaviside") {
		from = 2
	}
	sum, h := 0.0, (end-from)/n
	for i := 0; i <= n; i++ {
		x := from + h*float64(i)
		weight := float64(2 + 2*(i%2))
		if i == 0 || i == n {
			weight = 1
		}
		v, ok := dfNumeric(e, map[string]float64{"t": x})
		if !ok {
			t.Fatalf("%s has no value at %v", f, x)
		}
		sum += weight * real(v) * math.Exp(-s*x)
	}
	if want := realValueAt(t, transform, "s", s); math.Abs(sum*h/3-want) > 1e-8 {
		t.Errorf("the transform of %s at %v is %v, want %v", f, s, sum*h/3, want)
	}
}

func TestLaplaceOfImpulsesWithStepsAtMultiplesOfPi(t *testing.T) {
	for _, c := range []struct {
		expr string
		want func(s float64) float64
	}{
		{"dirac(t)+heaviside(t-2*pi)", func(s float64) float64 { return 1 + math.Exp(-2*math.Pi*s)/s }},
		{"2*dirac(t-1)-3*t*heaviside(t-pi)", func(s float64) float64 {
			return 2*math.Exp(-s) - 3*math.Exp(-math.Pi*s)*(math.Pi/s+1/(s*s))
		}},
	} {
		got, err := LaplaceString(c.expr, "t", "s")
		if err != nil {
			t.Errorf("%s: %v", c.expr, err)
			continue
		}
		for _, s := range []float64{0.4, 1.7} {
			if v := realValueAt(t, got, "s", s); math.Abs(v-c.want(s)) > 1e-12 {
				t.Errorf("%s: %s is %v at %v, want %v", c.expr, got, v, s, c.want(s))
			}
		}
	}
}

func TestLaplacePeriodicWithStepsAndCases(t *testing.T) {
	const square = "(1 - exp(-s))/(s*(1 + exp(-s)))"
	for _, c := range []struct{ expr, period, want string }{
		{"1-2*heaviside(t-1)", "2", square},
		{"piecewise(1, t < 1, -1)", "2", square},
		{"piecewise(t, t < 1, 2-t)", "2", "(1 - exp(-s))/(s^2*(1 + exp(-s)))"},
		{"piecewise(sin(t), t < pi, 0)", "2*pi", "1/((s^2 + 1)*(1 - exp(-s*pi)))"},
		{"piecewise(3, t < 1/3, 0)", "1/2", "3*(1 + exp((-1/6)*s))/(s*(1 + exp((-1/6)*s) + exp((-1/3)*s)))"},
		{"1-2*heaviside(t-a)", "2*a", "(1 - exp(-s*a))/(s*(1 + exp(-s*a)))"},
	} {
		if got, err := LaplacePeriodicString(c.expr, "t", "s", c.period); err != nil || got != c.want {
			t.Errorf("%s with period %s: %q, %v, want %q", c.expr, c.period, got, err, c.want)
		}
	}
	// against 1/(1 - exp(-s*p)) times a sum by hand: the third row at s = 0.8
	s := 0.8
	oneArch := (1 - 2*math.Exp(-s) + math.Exp(-2*s)) / (s * s)
	got, _ := LaplacePeriodicString("piecewise(t, t < 1, 2-t)", "t", "s", "2")
	if v := realValueAt(t, got, "s", s); math.Abs(v-oneArch/(1-math.Exp(-2*s))) > 1e-12 {
		t.Errorf("triangle wave: %v", v)
	}
	if got, err := LaplacePeriodicString("piecewise(1/t, t < 1, 0)", "t", "s", "2"); err == nil || !strings.Contains(err.Error(), "diverges") {
		t.Errorf("1/t: %q, %v", got, err)
	}
}
