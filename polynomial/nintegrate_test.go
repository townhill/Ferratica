package polynomial

import (
	"errors"
	"math"
	"strings"
	"testing"
)

// The nodes and weights are those of the 15-point Kronrod rule and its 7-point Gauss rule: the
// first integrates every polynomial of degree at most 22 exactly and the second those of degree at
// most 13, and neither does one degree further (for even degrees; an odd power integrates to zero
// by symmetry under any symmetric rule).
func TestNIntegrateRuleExactness(t *testing.T) {
	rules := func(power int) (kronrod, gauss float64) {
		for k, node := range gk15Nodes {
			v := math.Pow(node, float64(power))
			if node != 0 {
				v *= 2 // the nodes +x and -x of an even power
			}
			kronrod += gk15KronrodWeights[k] * v
			if k%2 == 1 {
				gauss += gk15GaussWeights[k/2] * v
			}
		}
		return
	}
	for power := 0; power <= 24; power += 2 {
		exact := 2 / float64(power+1)
		kronrod, gauss := rules(power)
		if exactK := math.Abs(kronrod-exact) < 1e-15; exactK != (power <= 22) {
			t.Errorf("Kronrod rule on x^%d: %v, exact %v", power, kronrod, exact)
		}
		if exactG := math.Abs(gauss-exact) < 1e-15; exactG != (power <= 12) {
			t.Errorf("Gauss rule on x^%d: %v, exact %v", power, gauss, exact)
		}
	}
}

// Each value is within its own error estimate of the exact integral, and the estimate is within
// the tolerance.
func TestNIntegrateValues(t *testing.T) {
	cases := []struct {
		expr, a, b string
		want       float64
	}{
		{"exp(-x^2)", "0", "1", 0.7468241328124271},
		{"exp(x)", "-1", "1", math.E - 1/math.E},
		{"x^2", "1", "0", -1.0 / 3}, // bounds in decreasing order
		{"x", "-1", "1", 0},
		{"cos(x)", "0", "pi/2", 1},
		{"1/(1+x^2)", "0", "1", math.Pi / 4},
		{"x^3", "2", "2", 0},
		// The integrand has no value at a bound, and the integral exists.
		{"sin(x)/x", "0", "1", 0.9460830703671830},
		{"log(x)", "0", "1", -1},
		{"1/sqrt(x)", "0", "1", 2},
		{"x^(-9/10)", "0", "1", 10},
		// A kink and a logarithmic singularity inside the interval.
		{"abs(x)", "-1", "2", 2.5},
		{"log(abs(x-1/3))", "0", "1", math.Log(1.0/3)/3 + 2*math.Log(2.0/3)/3 - 1},
		// Special functions of evalf: Si has the antiderivative x*Si(x) + cos(x).
		{"Si(x)", "0", "1", 0.9460830703671830 + math.Cos(1) - 1},
		// Oscillation that needs many panels.
		{"sin(50*x)", "0", "pi^(1/3)", (1 - math.Cos(50*math.Cbrt(math.Pi))) / 50},
	}
	for _, c := range cases {
		res, err := NIntegrateString(c.expr, "x", c.a, c.b)
		if err != nil {
			t.Errorf("%s from %s to %s: %v", c.expr, c.a, c.b, err)
			continue
		}
		if diff := math.Abs(res.Value - c.want); diff > res.ErrorEstimate+2e-16*math.Abs(c.want) {
			t.Errorf("%s from %s to %s: got %v, want %v: off by %g, estimate %g", c.expr, c.a, c.b, res.Value, c.want, diff, res.ErrorEstimate)
		}
		if res.ErrorEstimate < 0 || res.ErrorEstimate > 1e-10*math.Max(1, math.Abs(c.want)) {
			t.Errorf("%s from %s to %s: error estimate %g", c.expr, c.a, c.b, res.ErrorEstimate)
		}
		if res.Method != NIntegrateMethod || (c.a != c.b && (res.Evaluations < 15 || res.Evaluations%15 != 0)) {
			t.Errorf("%s from %s to %s: method %q, %d evaluations", c.expr, c.a, c.b, res.Method, res.Evaluations)
		}
	}
}

// exp(-x^2)*cos(x^3) from 0 to pi^(1/3) has no closed form here. Its value is checked against
// composite Simpson on 20000 panels, an independent rule.
func TestNIntegrateAgainstSimpson(t *testing.T) {
	res, err := NIntegrateString("exp(-x^2)*cos(x^3)", "x", "0", "pi^(1/3)")
	if err != nil {
		t.Fatal(err)
	}
	f := func(x float64) float64 { return math.Exp(-x*x) * math.Cos(x*x*x) }
	const n = 20000
	b := math.Cbrt(math.Pi)
	h := b / n
	sum := f(0) + f(b)
	for i := 1; i < n; i++ {
		w := 4.0
		if i%2 == 0 {
			w = 2
		}
		sum += w * f(float64(i)*h)
	}
	if simpson := sum * h / 3; math.Abs(res.Value-simpson) > 1e-13 {
		t.Errorf("got %.17g, Simpson gives %.17g", res.Value, simpson)
	}
}

// A divergent integral is declined, wherever the pole lies relative to the samples, and so are a
// complex-valued integrand and infinite bounds. None returns a number.
func TestNIntegrateDeclines(t *testing.T) {
	cases := []struct {
		expr, a, b string
		reason     string
	}{
		{"1/x", "-1", "1", "no real value at x = 0"},
		{"1/x", "-1", "2", ""},
		{"1/x", "0", "1", ""},
		{"1/x^2", "-1", "1", ""},
		{"1/(x-1/3)", "0", "1", "did not reach the tolerance"},
		{"1/(x-1/3)^2", "0", "1", "did not reach the tolerance"},
		{"1/(x-sqrt(2)/2)", "0", "1", "did not reach the tolerance"},
		{"1/(x-pi/7)", "0", "1", "did not reach the tolerance"},
		{"1/(x-1/7)", "-3", "2", "did not reach the tolerance"},
		{"1/(3*x-1)", "0", "5", "did not reach the tolerance"},
		{"1/(x-1/4)", "0", "1", "no real value"},
		{"tan(x)", "0", "2", "did not reach the tolerance"},
		{"1/sin(x)", "1", "4", "did not reach the tolerance"},
		{"1/log(x)", "1/2", "2", ""},
		{"sqrt(x)", "-1", "1", "the value is not real"},
		{"log(x)", "-2", "-1", "the value is not real"},
		{"exp(-x)", "0", "oo", "infinite"},
		{"exp(x)", "-oo", "0", "infinite"},
	}
	for _, c := range cases {
		res, err := NIntegrateString(c.expr, "x", c.a, c.b)
		if err == nil {
			t.Errorf("%s from %s to %s: want it declined, got %+v", c.expr, c.a, c.b, res)
			continue
		}
		if errors.Is(err, ErrNumericInput) {
			t.Errorf("%s from %s to %s: declined as an input error: %v", c.expr, c.a, c.b, err)
		}
		if !strings.Contains(err.Error(), c.reason) {
			t.Errorf("%s from %s to %s: reason %q does not contain %q", c.expr, c.a, c.b, err, c.reason)
		}
	}
}

func TestNIntegrateInputErrors(t *testing.T) {
	for _, c := range [][3]string{{"a*x", "0", "1"}, {"x", "a", "1"}, {"x", "0", "i"}, {"x +", "0", "1"}} {
		if _, err := NIntegrateString(c[0], "x", c[1], c[2]); !errors.Is(err, ErrNumericInput) {
			t.Errorf("%v: want an input error, got %v", c, err)
		}
	}
}
