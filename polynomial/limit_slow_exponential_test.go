package polynomial

import (
	"math"
	"strings"
	"testing"
)

// The size of exp(q) against a power is decided by q against the logarithm of the power, not by the
// growth of exp(q) alone: exp(sqrt(log(x)))/x was given as oo, and the integral of
// exp(sqrt(log(x)))/x^2 as divergent. Gruntz, Diss. ETH 11432 (1996), Lemma 3.6, pp. 34-35.
func TestLimitSlowExponentials(t *testing.T) {
	const oo, zero = limitPositiveInfinity, "0"
	for _, c := range []struct{ expr, want string }{
		// Against powers of x: q = o(log(x)) loses, whatever the size of the power.
		{"exp(sqrt(ln(x)))/x", zero},
		{"x*exp(-sqrt(ln(x)))", oo},
		{"exp(100*sqrt(ln(x)))/x^(1/100)", zero},
		{"x^(1/100)*exp(-100*sqrt(ln(x)))", oo},
		{"exp(ln(x)^(2/3))/sqrt(x)", zero},
		{"exp(ln(x)/ln(ln(x)))/x", zero},
		{"x*exp(-ln(x)/ln(ln(x)))", oo},
		// q larger than log(x) wins.
		{"exp(ln(x)^(3/2))/x^10", oo},
		{"x^10*exp(-ln(x)^(3/2))", zero},
		{"exp(ln(x)*ln(ln(x)))/x^10", oo},
		{"exp(-ln(x)^2)*x^100", zero},
		{"exp(sqrt(x))/x^100", oo},
		// Against powers of log(x).
		{"exp(sqrt(ln(x)))/ln(x)^5", oo},
		{"ln(x)^5*exp(-sqrt(ln(x)))", zero},
		{"exp(sqrt(ln(ln(x))))/ln(x)", zero},
		{"ln(x)*exp(-sqrt(ln(ln(x))))", oo},
		{"exp(2*sqrt(ln(ln(x))))/sqrt(ln(x))", zero},
		{"exp(ln(ln(x))^2)/ln(x)^5", oo},
		// Against powers of log(log(x)): any exponential of the scale wins.
		{"exp(sqrt(ln(ln(x))))/ln(ln(x))^3", oo},
		// Two exponentials: the larger exponent decides, and then the powers.
		{"exp(sqrt(ln(x)))/(x*exp(-sqrt(ln(x))))", zero},
		{"exp(2*sqrt(ln(x)))/(exp(sqrt(ln(x)))*ln(x))", oo},
	} {
		if got, err := LimitString(c.expr, "x", "oo"); err != nil || got != c.want {
			t.Errorf("limit of %s at oo: %q, %v, want %q", c.expr, got, err, c.want)
		}
	}
}

// The fundamental theorem reads its ends through the same expansion.
func TestDefiniteIntegralSlowExponentials(t *testing.T) {
	for _, c := range []struct {
		expr string
		want float64
	}{
		// With u = sqrt(log(x)), exp(u)/x^2 dx = 2*u*exp(u-u^2) du.
		{"exp(sqrt(ln(x)))/x^2", 1 + math.Exp(0.25)*math.Sqrt(math.Pi)/2*(1+math.Erf(0.5))},
		{"exp(-sqrt(ln(x)))/x^2", 1 - math.Exp(0.25)*math.Sqrt(math.Pi)/2*(1-math.Erf(0.5))},
		{"exp(sqrt(ln(x)))*(1/(2*sqrt(ln(x)))-1)/x^2", -1},
	} {
		report, err := DefiniteIntegrateReport(c.expr, "x", "1", "oo")
		if err != nil {
			t.Errorf("integral of %s: %v", c.expr, err)
			continue
		}
		got := report.Value
		value, ok := dfEvaluate(strings.TrimSpace(got), nil)
		if !ok || math.Abs(real(value)-c.want) > 1e-9 || math.Abs(imag(value)) > 1e-9 {
			t.Errorf("integral of %s: %s = %v, want %.12g", c.expr, got, value, c.want)
		}
	}
}
