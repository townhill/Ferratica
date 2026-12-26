package cmd

import (
	"math"
	"strings"
	"testing"

	"ferratica/polynomial"
)

// The exact rules for the Bessel functions at the command line: simplify, diff, limit and series.

// besselAgrees compares two expressions at positive real points, with the values of evalf.
func besselAgrees(t *testing.T, label, got, want string) {
	t.Helper()
	for _, point := range []map[string]complex128{
		{"x": 0.7, "n": 2, "k": 1.3, "a": 0.4}, {"x": 3.2, "n": 0.5, "k": 0.6, "a": 1.9}, {"x": 11.3, "n": 3, "k": 2.1, "a": 2.7},
	} {
		a, b := algebraValue(t, got, point), algebraValue(t, want, point)
		if d := a - b; math.Hypot(real(d), imag(d)) > 1e-13*(1+math.Hypot(real(b), imag(b))) {
			t.Errorf("%s: %s = %v, but %s = %v at %v", label, got, a, want, b, point)
		}
	}
}

func TestBesselSimplifyCLI(t *testing.T) {
	for _, tc := range [][2]string{
		{"besselj(0,0)", "1"}, {"besselj(2,0)", "0"}, {"besseli(0,0)", "1"}, {"besseli(3,0)", "0"}, {"besselj(1/2,0)", "0"},
		{"besselj(-1,x)", "-besselj(1, x)"}, {"besselj(-2,x)", "besselj(2, x)"},
		{"bessely(-1,x)", "-bessely(1, x)"}, {"bessely(-4,x)", "bessely(4, x)"},
		{"besseli(-1,x)", "besseli(1, x)"}, {"besselk(-1,x)", "besselk(1, x)"}, {"besselk(-1/2,x)", "besselk(1/2, x)"},
		{"BesselJ(-3,x)", "-BesselJ(3, x)"}, {"besselj(1-1,x)", "besselj(0, x)"}, {"besselj(0,0)+x", "x + 1"},
		// no value or no such rule
		{"bessely(0,0)", "bessely(0, 0)"}, {"besselj(-1/2,x)", "besselj(-1/2, x)"}, {"besselj(-1/2,0)", "besselj(-1/2, 0)"},
		{"besselj(n,0)", "besselj(n, 0)"}, {"besselj(1/2,x)", "besselj(1/2, x)"},
	} {
		if got := runAlgebraOK(t, "simplify", tc[0], "--output", "json").Result; got != tc[1] {
			t.Errorf("simplify %s: %s, want %s", tc[0], got, tc[1])
		}
	}
	for _, name := range []string{"besselj", "bessely", "besseli", "besselk"} {
		for _, order := range []string{"-1", "-2", "-5"} {
			call := name + "(" + order + ",x)"
			besselAgrees(t, call, runAlgebraOK(t, "simplify", call, "--output", "json").Result, call)
		}
	}
}

func TestBesselDiffCLI(t *testing.T) {
	for _, tc := range [][2]string{
		{"besselj(0,x)", "-besselj(1, x)"},
		{"besselj(1,x)", "(1/2)*(besselj(0, x) - besselj(2, x))"},
		{"bessely(0,x)", "-bessely(1, x)"},
		{"besseli(0,x)", "besseli(1, x)"},
		{"besselk(0,x)", "-besselk(1, x)"},
		{"besselk(2,x)", "-(1/2)*(besselk(1, x) + besselk(3, x))"},
		{"besselj(n,x)", "(1/2)*(BesselJ(n - 1, x) - BesselJ(n + 1, x))"},
	} {
		if got := runAlgebraOK(t, "diff", tc[0], "x", "--output", "json").Result; got != tc[1] {
			t.Errorf("diff %s: %s, want %s", tc[0], got, tc[1])
		}
	}
	// A central difference of evalf's values.
	for _, name := range []string{"besselj", "bessely", "besseli", "besselk"} {
		for _, order := range []string{"0", "1", "-1", "2", "-3", "1/2", "-1/3", "n"} {
			expr := name + "(" + order + ",k*x)"
			derivative := runAlgebraOK(t, "diff", expr, "x", "--output", "json").Result
			const h = 1e-5
			at := func(e string, x float64) float64 {
				return real(algebraValue(t, e, map[string]complex128{"x": complex(x, 0), "k": 1.25, "n": 4}))
			}
			for _, x := range []float64{0.8, 3.7} {
				want := (at(expr, x+h) - at(expr, x-h)) / (2 * h)
				if got := at(derivative, x); math.Abs(got-want) > 1e-7*(1+math.Abs(want)) {
					t.Errorf("diff %s: %s = %v at %v, a difference gives %v", expr, derivative, got, x, want)
				}
			}
		}
	}
	// The derivative in the order was given as 0.
	for _, expr := range []string{"besselj(n,x)", "besselk(2*n,x)"} {
		if run := runAlgebraJSON(t, "diff", expr, "n", "--output", "json"); run.obj.Status != "unsupported" || !strings.Contains(run.obj.Error, "order") {
			t.Errorf("diff %s in n: %s", expr, run.raw)
		}
	}
}

func TestBesselLimitCLI(t *testing.T) {
	for _, tc := range []struct{ expr, point, direction, want string }{
		{"besselj(0,x)", "0", "", "1"},
		{"besselj(1,x)/x", "0", "", "1/2"},
		{"besselj(5,x)/x^5", "0", "", "1/3840"},
		{"(1-besselj(0,x))/x^2", "0", "", "1/4"},
		{"besselj(0,x)", "1", "", "besselj(0, 1)"},
		{"besselj(2,x)/x^3", "0", "", "undefined"},
		{"besselj(2,x)/x^3", "0", "left", "-oo"},
		{"besselj(0,x)", "oo", "", "0"},
		{"bessely(3,x)", "oo", "", "0"},
		{"besselj(n,x)", "oo", "", "0"},
		{"x^(1/4)*besselj(0,x)", "oo", "", "0"},
		{"besseli(0,x)", "oo", "", "oo"},
		{"(-besseli(0,x))", "oo", "", "-oo"},
		{"besselk(0,x)", "oo", "", "0"},
		{"x^2*besselk(0,x)", "oo", "", "0"},
		{"x*besseli(0,x)*besselk(0,x)", "oo", "", "1/2"},
		{"besselj(0,x)+x", "oo", "", "oo"},
		{"besselj(0,1/x)", "oo", "", "1"},
		{"bessely(0,x)", "0", "right", "-oo"},
		{"besselk(0,x)", "0", "right", "oo"},
		{"bessely(0,2-x)", "2", "left", "-oo"},
		{"x*besselk(1,x)", "0", "right", "1"},
		{"x*bessely(0,x)", "0", "right", "0"},
		{"bessely(0,x)/log(x)", "0", "right", "2/pi"},
		{"besselk(0,x)+log(x)", "0", "right", "-EulerGamma + log(2)"},
		{"besselLimitH*besselk(0,x)/log(x)", "0", "right", "-besselLimitH"}, // the name of the step of a limit from one side
	} {
		args := []string{"limit", tc.expr, "x", tc.point}
		if tc.direction != "" {
			args = append(args, "--direction", tc.direction)
		}
		if got := runAlgebraOK(t, append(args, "--output", "json")...).Result; got != tc.want {
			t.Errorf("%v: %s, want %s", args, got, tc.want)
		}
	}
	if got, err := polynomial.LimitString("besselj(3,x)", "x", "-oo"); err != nil || got != "0" {
		t.Errorf("besselj(3,x) at -oo: %s, %v", got, err)
	}
	if got, err := polynomial.LimitString("besseli(1,x)", "x", "-oo"); err != nil || got != "-Infinity" {
		t.Errorf("besseli(1,x) at -oo: %s, %v", got, err)
	}
	// J oscillates; Y is not real for x < 0.
	for _, args := range [][]string{{"sqrt(x)*besselj(0,x)", "x", "oo"}, {"x*besselj(0,x)", "x", "oo"}, {"besselj(0,x)*besseli(0,x)", "x", "oo"}, {"bessely(0,x)", "x", "0"}} {
		if run := runAlgebraJSON(t, append(append([]string{"limit"}, args...), "--output", "json")...); run.obj.Status != "unsupported" {
			t.Errorf("limit %v: %s", args, run.raw)
		}
	}
}

func TestBesselSeriesCLI(t *testing.T) {
	for _, tc := range [][4]string{
		{"besselj(0,x)", "0", "6", "1 - 1/4*x^2 + 1/64*x^4 - 1/2304*x^6"},
		{"besselj(1,x)", "0", "5", "1/2*x - 1/16*x^3 + 1/384*x^5"},
		{"besseli(2,x)", "0", "6", "1/8*x^2 + 1/96*x^4 + 1/3072*x^6"},
		{"besselj(0,x)", "1", "1", "besselj(0, 1) - besselj(1, 1)*(x - 1)"},
		{"besselj(7,x)", "0", "3", "0"},
		{"besselj(0,x)", "a", "2", "besselj(0, a) - besselj(1, a)*(x - a) + (1/2*besselj(1, a)/a - 1/2*besselj(0, a))*(x - a)^2"},
	} {
		if got := runAlgebraOK(t, "series", tc[0], "x", tc[1], tc[2], "--output", "json").Result; got != tc[3] {
			t.Errorf("series %v: %s", tc, got)
		}
	}
	// The remainder is O((x-x0)^(order+1)): halving the step divides it by 2^(order+1).
	for _, expr := range []string{
		"besselj(0,x)", "bessely(0,x)", "besseli(1,x)", "besselk(2,x)", "besselj(1/3,x)", "besselk(n,x)", "besselj(3,x^2)",
		"exp(x)*bessely(1,2*x)", "besselj(0,x)/besseli(0,x)", "sin(besselj(0,x))", "bessely(-2,x)", "besselj(-5/2,x)",
	} {
		const order = 5
		series := runAlgebraOK(t, "series", expr, "x", "3/2", "5", "--output", "json").Result
		remainder := func(h float64) float64 {
			point := map[string]complex128{"x": complex(1.5+h, 0), "n": 2.5}
			return real(algebraValue(t, "("+expr+")-("+series+")", point))
		}
		a, b := remainder(1.0/64), remainder(1.0/128)
		if ratio := a / b; math.Abs(ratio-64) > 8 {
			t.Errorf("series %s: remainders %v, %v with the ratio %v", expr, a, b, ratio)
		}
	}
	for _, args := range [][]string{{"bessely(0,x)", "0"}, {"besselj(1/2,x)", "0"}, {"besselj(0,x)", "oo"}} {
		if run := runAlgebraJSON(t, "series", args[0], "x", args[1], "3", "--output", "json"); run.obj.Status != "unsupported" {
			t.Errorf("series %v: %s", args, run.raw)
		}
	}
}
