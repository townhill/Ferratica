package polynomial

import (
	"math"
	"strings"
	"testing"
)

func TestLimitByGrowth(t *testing.T) {
	for _, c := range []struct {
		expr, want string
		at         float64 // the value of f there is near the limit; 0 for none
		f          func(n float64) float64
	}{
		{"n^3/2^n", "0", 200, func(n float64) float64 { return n * n * n / math.Exp2(n) }},
		{"2^n/3^n", "0", 200, func(n float64) float64 { return math.Pow(2.0/3, n) }},
		{"3^n/2^n", limitPositiveInfinity, 0, nil},
		{"50^n/factorial(n)", "0", 400, func(n float64) float64 { g, _ := math.Lgamma(n + 1); return math.Exp(n*math.Log(50) - g) }},
		{"factorial(n)/n^n", "0", 100, func(n float64) float64 { g, _ := math.Lgamma(n + 1); return math.Exp(g - n*math.Log(n)) }},
		{"factorial(n)^(1/n)/n", "exp(-1)", 1e7, func(n float64) float64 { g, _ := math.Lgamma(n + 1); return math.Exp(g/n) / n }},
		{"factorial(n)*exp(n)/(n^n*sqrt(n))", "sqrt(2)*sqrt(pi)", 0, nil},
		{"((n/(4*n+1))^n)^(1/n)", "1/4", 1e8, func(n float64) float64 { return n / (4*n + 1) }},
		{"arcsinh(n)/log(n)", "1", 1e300, func(n float64) float64 { return math.Asinh(n) / math.Log(n) }},
		{"n-arcsinh(n)", limitPositiveInfinity, 0, nil},
		{"2*abs(sqrt(n/(1+n))*(x-4))", "2*abs(x - 4)", 0, nil},
		{"(2^n+3^n)^(1/n)", "3", 300, func(n float64) float64 { return 3 * math.Pow(1+math.Pow(2.0/3, n), 1/n) }},
		{"gamma(n+1/2)/(gamma(n)*sqrt(n))", "1", 0, nil},
	} {
		got, err := LimitString(c.expr, "n", "oo")
		if err != nil || got != c.want {
			t.Errorf("%s: %q, %v, want %q", c.expr, got, err, c.want)
			continue
		}
		if c.f != nil {
			value, _ := systemValue(got, nil)
			if d := math.Abs(real(value) - c.f(c.at)); d > 1e-2 {
				t.Errorf("%s: %s, but the value at %g is %g", c.expr, got, c.at, c.f(c.at))
			}
		}
	}
	// The sign of x - 1 decides, and the reason says so.
	if got, err := LimitString("k*(x-1)", "k", "oo"); err == nil || !strings.Contains(err.Error(), "condition on the symbols (x > 1)") {
		t.Errorf("k*(x-1): %q, %v", got, err)
	}
}

// A function at a finite limit of its argument keeps the argument.
func TestLimitByGrowthKeepsArguments(t *testing.T) {
	for _, c := range [][2]string{
		{"erf(sqrt(n^2+n)-n)", "erf(1/2)"}, {"erfi(tanh(n))", "erfi(1)"}, {"Si(sqrt(n^2+n)-n)", "Si(1/2)"},
		{"Ei(1+1/n)", "Ei(1)"}, {"erf(1/n+2)*erfi(1/n+3)", "erf(2)*erfi(3)"}, {"arctan(sqrt(n^2+n)-n)", "arctan(1/2)"},
	} {
		if got, err := limitByGrowth(c[0], "n", false); err != nil || got != c[1] {
			t.Errorf("limit of %s: %q, %v, want %s", c[0], got, err, c[1])
		}
	}
}
