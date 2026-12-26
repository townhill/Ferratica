package polynomial

import (
	"fmt"
	"math"
	"strings"
	"testing"
)

// expansionLine is the text after "name = " in the output of an expansion.
func expansionLine(t *testing.T, out, name string) string {
	t.Helper()
	for _, line := range strings.Split(out, "\n") {
		if text, ok := strings.CutPrefix(line, name+" = "); ok {
			return text
		}
	}
	return ""
}

func TestFourierSeriesCoefficients(t *testing.T) {
	jump := func(x float64) float64 {
		if x < 0 {
			return -x
		}
		return 1
	}
	for _, c := range []struct {
		expr, half string
		order      int
		a, b       []string // a_0, a_1, ... and b_1, ...
		partial    string
		f          func(float64) float64
		length     float64
	}{
		{"x", "", 3, []string{"0", "0", "0", "0"}, []string{"2", "-1", "2/3"}, "2*sin(1*x) - sin(2*x) + 2/3*sin(3*x)", func(x float64) float64 { return x }, math.Pi},
		{"x^2", "", 3, []string{"(2/3)*pi^2", "-4", "1", "-4/9"}, []string{"0", "0", "0"}, "", func(x float64) float64 { return x * x }, math.Pi},
		{"piecewise(-x/pi, x < 0, 1)", "", 3, []string{"3/2", "-2/pi^2", "0", "-2/(9*pi^2)"}, []string{"1/pi", "1/(2*pi)", "1/(3*pi)"}, "",
			func(x float64) float64 { return jump(x / math.Pi) }, math.Pi},
		{"piecewise(-x, x < 0, 1)", "1", 3, []string{"3/2", "-2/pi^2", "0", "-2/(9*pi^2)"}, []string{"1/pi", "1/(2*pi)", "1/(3*pi)"}, "", jump, 1},
		{"abs(x)", "2", 2, []string{"2", "-8/pi^2", "0"}, []string{"0", "0"}, "1 - 8/pi^2*cos((1/2)*pi*x)", math.Abs, 2},
		{"sin(x)^2", "", 2, []string{"1", "0", "-1/2"}, []string{"0", "0"}, "1/2 - 1/2*cos(2*x)", func(x float64) float64 { return math.Sin(x) * math.Sin(x) }, math.Pi},
		{"cos(pi*x)", "1", 2, []string{"0", "1", "0"}, []string{"0", "0"}, "cos(pi*x)", func(x float64) float64 { return math.Cos(math.Pi * x) }, 1},
	} {
		var half []string
		if c.half != "" {
			half = []string{c.half}
		}
		out, err := FourierSeriesString(c.expr, "x", fmt.Sprint(c.order), half...)
		if err != nil {
			t.Errorf("%s: %v", c.expr, err)
			continue
		}
		// The coefficients again by the midpoint rule, in two halves because of the jump at 0.
		quadrature := func(n int, wave func(float64) float64) float64 {
			const steps = 20000
			sum, h := 0.0, c.length/steps
			for i := 0; i < steps; i++ {
				x := (float64(i) + 0.5) * h
				at := float64(n) * math.Pi * x / c.length
				sum += c.f(x)*wave(at) + c.f(-x)*wave(-at)
			}
			return sum * h / c.length
		}
		check := func(name, want string, value float64) {
			got := expansionLine(t, out, name)
			if got != want {
				t.Errorf("%s: %s = %q, want %q", c.expr, name, got, want)
			}
			if v, ok := systemValue(got, nil); !ok || math.Abs(real(v)-value) > 1e-6 {
				t.Errorf("%s: %s = %s is %v, by quadrature %v", c.expr, name, got, v, value)
			}
		}
		for n, want := range c.a {
			check(fmt.Sprintf("a_%d", n), want, quadrature(n, math.Cos))
		}
		for n, want := range c.b {
			check(fmt.Sprintf("b_%d", n+1), want, quadrature(n+1, math.Sin))
		}
		partial := expansionLine(t, out, fmt.Sprintf("partial_sum_%d", c.order))
		if want := strings.ReplaceAll(c.partial, "(1*", "("); want != "" && partial != want {
			t.Errorf("%s: partial sum %q, want %q", c.expr, partial, want)
		}
		x, sum := 0.3*c.length, 0.0
		for n := 0; n <= c.order; n++ {
			at := float64(n) * math.Pi * x / c.length
			if n == 0 {
				sum = quadrature(0, math.Cos) / 2
				continue
			}
			sum += quadrature(n, math.Cos)*math.Cos(at) + quadrature(n, math.Sin)*math.Sin(at)
		}
		if v, ok := systemValue(partial, map[string]complex128{"x": complex(x, 0)}); !ok || math.Abs(real(v)-sum) > 1e-6 {
			t.Errorf("%s: the partial sum %s is %v at %g, want %v", c.expr, partial, v, x, sum)
		}
	}
}

func TestFourierSeriesWithSymbols(t *testing.T) {
	out, err := FourierSeriesString("x", "x", "2", "L")
	if err != nil {
		t.Fatal(err)
	}
	for name, want := range map[string]string{"period": "2*L", "interval": "[-L, L]", "b_1": "2*L/pi", "b_2": "-L/pi", "conditions": "L != 0"} {
		if got := expansionLine(t, out, name); got != want {
			t.Errorf("%s = %q, want %q", name, got, want)
		}
	}
	// Without an exact value the integral stands.
	out, err = FourierSeriesString("exp(cos(x))", "x", "1")
	if err != nil || !strings.Contains(expansionLine(t, out, "a_1"), "defint(") {
		t.Errorf("exp(cos(x)): %s, %v", out, err)
	}
	if _, err := FourierSeriesString("1/x", "x", "1"); !IsDeclined(err) {
		t.Errorf("1/x: %v, want it declined", err)
	}
	for _, half := range []string{"-2", "0", "x", "i"} {
		if out, err := FourierSeriesString("x", "x", "1", half); err == nil {
			t.Errorf("half period %s: %s", half, out)
		}
	}
}

func TestFourierBesselNumbers(t *testing.T) {
	for _, c := range []struct {
		f, order string
		numeric  bool
		value    [2]float64
	}{
		{"r*(r-1)", "0", true, [2]float64{-0.323502838938, 0.208466361795}},
		{"1", "0", false, [2]float64{1.601974697, -1.064799258}},
		{"1-r^2", "0", false, [2]float64{1.108022, -0.1397775053}}, // 8/(j^3*J_1(j))
		{"1", "1", true, [2]float64{2.213145644, -0.5170987825}},
	} {
		out, err := FourierBesselString(c.f, "r", "2", c.order)
		if err != nil {
			t.Fatal(err)
		}
		for i, want := range c.value {
			name := fmt.Sprintf("coeff_%d", i+1)
			if got := besselFormulaValue(t, besselOutputField(t, out, name), nil); math.Abs(got-want) > 2e-6*math.Abs(want) {
				t.Errorf("fourier_bessel(%s): %s is %.12g, want %.12g", c.f, name, got, want)
			}
			if got := expansionLine(t, out, name+"_method") == "numeric"; got != c.numeric {
				t.Errorf("fourier_bessel(%s): %s marked numeric: %v", c.f, name, got)
			}
			// The formula beside it has the same value.
			if a, b := besselFormulaValue(t, besselOutputField(t, out, name+"_formula"), nil), besselFormulaValue(t, besselOutputField(t, out, name), nil); math.Abs(a-b) > 1e-8 {
				t.Errorf("fourier_bessel(%s): %s is %.12g, its formula %.12g", c.f, name, b, a)
			}
		}
	}
	out, _ := FourierBesselString("r*(r-1)", "r", "2")
	if want := "-0.3235028389*BesselJ(0, ((besselj_zero(0, 1))/(1))*r) + 0.2084663618*BesselJ(0, ((besselj_zero(0, 2))/(1))*r)"; expansionLine(t, out, "partial_sum_2") != want {
		t.Errorf("partial sum %s", expansionLine(t, out, "partial_sum_2"))
	}
}

// A numeric coefficient keeps its digits at any scale, and one that cannot be told from 0 stays an integral.
func TestFourierBesselSmallCoefficients(t *testing.T) {
	for f, want := range map[string]string{
		"r*(r-1)": "-0.3235028389", "r*(r-1)/10^14": "-3.235028389*10^(-15)", "10^14*r*(r-1)": "-3.235028389*10^(13)",
	} {
		out, err := FourierBesselString(f, "r", "1")
		if err != nil {
			t.Errorf("%s: %v", f, err)
			continue
		}
		if got := expansionLine(t, out, "coeff_1"); got != want {
			t.Errorf("%s: coeff_1 = %s, want %s", f, got, want)
		}
	}
	x := newExpansionIntegrals("r", "0", "1")
	if got, ok := x.number("r*besselj(0,2.404825557695773*r)*besselj(0,5.520078110286311*r)", "1"); ok {
		t.Errorf("an integral of about 1e-17 is given as %s", got)
	}
}
