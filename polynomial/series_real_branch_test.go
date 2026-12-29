package polynomial

import (
	"errors"
	"math"
	"math/cmplx"
	"testing"
)

// Ferratica-wvefs: the product of two roots is not the root of the product where both radicands
// are negative. want is the value of the series at the point + 1/1000.
func TestSeriesOfRootsOfNegativeArguments(t *testing.T) {
	root := func(x float64) complex128 { return cmplx.Sqrt(complex(x, 0)) }
	for _, c := range []struct {
		expr, point string
		at          float64
		f           func(x float64) complex128
	}{
		{"sqrt(x-1)*sqrt(x-2)", "-3", -3, func(x float64) complex128 { return root(x-1) * root(x-2) }},
		{"sqrt(x-1)*sqrt(x-2)", "3", 3, func(x float64) complex128 { return root(x-1) * root(x-2) }},
		{"sqrt(x-1)/sqrt(x-2)", "-3", -3, func(x float64) complex128 { return root(x-1) / root(x-2) }},
		{"sqrt(x-1)*sqrt(2-x)", "-3", -3, func(x float64) complex128 { return root(x-1) * root(2-x) }},
		{"sqrt(x-1)*sqrt(x-2)*sqrt(x-3)", "0", 0, func(x float64) complex128 { return root(x-1) * root(x-2) * root(x-3) }},
		{"(x-1)^(3/2)*(x-2)^(1/2)", "-3", -3, func(x float64) complex128 { return complex(x-1, 0) * root(x-1) * root(x-2) }},
		{"exp(log(x-1)/2)*sqrt(x-2)", "0", 0, func(x float64) complex128 { return root(x-1) * root(x-2) }},
		{"sqrt(x-1)*sqrt(x-2)/x", "0", 0, func(x float64) complex128 { return root(x-1) * root(x-2) / complex(x, 0) }},
		{"sqrt(x-2)/(x*sqrt(x-1))", "0", 0, func(x float64) complex128 { return root(x-2) / root(x-1) / complex(x, 0) }},
	} {
		out, err := SeriesString(c.expr, "x", c.point, "3")
		if err != nil {
			t.Errorf("%s at %s: %v", c.expr, c.point, err)
			continue
		}
		x := c.at + 1e-3
		want := c.f(x)
		if got, ok := systemValue(out, map[string]complex128{"x": complex(x, 0), "i": 1i}); !ok || cmplx.Abs(got-want) > 1e-9*(1+cmplx.Abs(want)) {
			t.Errorf("%s at %s: %s = %v at %v, want %v", c.expr, c.point, out, got, x, want)
		}
	}
	if got, err := SeriesCoeffString("sqrt(x-1)*sqrt(x-2)", "x", "0", "0"); err != nil || got != "-sqrt(2)" {
		t.Errorf("series_coeff: got %q, %v", got, err)
	}
	// For a, b > 0 the merged radical has the other sign, so the answer keeps the two roots.
	out, err := SeriesString("sqrt(x-a)*sqrt(x-b)", "x", "0", "0")
	if got, ok := systemValue(out, map[string]complex128{"a": 1, "b": 2}); err != nil || !ok || cmplx.Abs(got+complex(math.Sqrt2, 0)) > 1e-12 {
		t.Errorf("with parameters: got %q = %v, %v", out, got, err)
	}
	if out, err := SeriesString("sqrt(x-a)*sqrt(x-b)/x", "x", "0", "0"); !errors.Is(err, ErrSeriesBranchDeclined) {
		t.Errorf("got %q, %v, want a decline", out, err)
	}
}

// Ferratica-mifm4: a coefficient that is 0 without being written as 0.
func TestZeroOrderOfAVanishingFunction(t *testing.T) {
	for _, c := range [][3]string{
		{"log(1/z)+log(z)", "1+i", "infinity"},
		{"log(1/z)+log(z)", "-1+i", "infinity"},
		{"log(z)-2*log(sqrt(z))", "1+i", "infinity"},
		{"log(z^2)-2*log(z)", "1+i", "infinity"},
		{"log(z^2)-2*log(z)", "-1+i", "0"}, // it is -2*pi*i there
		{"log(1/z)+log(z)+z-1-i", "1+i", "1"},
		{"log(z)-log(2)", "2", "1"},
		{"sin(z)^3", "0", "3"},
	} {
		if got, err := ZeroOrderString(c[0], "z", c[1]); err != nil || got != c[2] {
			t.Errorf("zero_order %s at %s: got %q, %v, want %s", c[0], c[1], got, err, c[2])
		}
	}
	// Nonzero, however small.
	for _, expr := range []string{"z - 1/10^60", "z + exp(-200)"} {
		if got, err := ZeroOrderString(expr, "z", "0"); err != nil || got != "0" {
			t.Errorf("zero_order %s: got %q, %v", expr, got, err)
		}
	}
	// 0 with every derivative hiding it: the search ends.
	for _, expr := range []string{"(log(6)-log(2)-log(3))*exp(z)", "(sqrt(3+2*sqrt(2))-1-sqrt(2))*sin(z)", "exp(z)*(log(6)-log(2)-log(3))+(log(10)-log(2)-log(5))*z"} {
		if got, err := ZeroOrderString(expr, "z", "0"); err != nil || got != "infinity" {
			t.Errorf("a hidden zero %s: got %q, %v", expr, got, err)
		}
	}
	for _, expr := range []string{"log(6)*exp(z)-log(2)*exp(z)-log(3)*exp(z)", "log(6)*LambertW(z)-log(2)*LambertW(z)-log(3)*LambertW(z)"} {
		if got, err := ZeroOrderString(expr, "z", "0"); err == nil && got != "infinity" {
			t.Errorf("a hidden zero %s: got %q", expr, got)
		}
	}
	// A zero of high order is no function 0.
	for expr, want := range map[string]string{"z^12*exp(z)": "12", "sin(z)^9": "9", "(log(6)-log(2)-log(3))*exp(z)+z^10": "10", "z^70": "70"} {
		if got, err := ZeroOrderString(expr, "z", "0"); err != nil || got != want {
			t.Errorf("zero_order %s: got %q, %v, want %s", expr, got, err, want)
		}
	}
	if constantTextIsZero("log(3)-log(2)") || constantTextIsZero("log(-1)-log(1/(-1))+pi") || !constantTextIsZero("log(6)-log(2)-log(3)") {
		t.Error("constantTextIsZero is wrong about a sum of logarithms")
	}
}

// A correct series is not refuted because a singularity is near the point, and a function the 256-bit
// evaluator does not know is still expanded on the principal branch.
func TestSeriesCheckKeepsCorrectSeries(t *testing.T) {
	for _, c := range [][4]string{
		{"log(1+100000*x)", "0", "2", "100000*x - 5000000000*x^2"},
		{"sqrt(1+1000000*x)", "0", "1", "1 + 500000*x"},
		{"asin(100000*x)", "0", "1", "100000*x"},
		{"log(1+x)/(1+50000*x)", "0", "2", "x - 100001/2*x^2"},
		{"sqrt(x-1)*sqrt(x-2)*gamma(x+5)", "0", "0", "-24*sqrt(2)"},
		{"sqrt(x-1)*sqrt(x-2)*abs(x-3)", "0", "0", "-3*sqrt(2)"},
	} {
		if got, err := SeriesString(c[0], "x", c[1], c[2]); err != nil || got != c[3] {
			t.Errorf("%s at %s: got %q, %v, want %q", c[0], c[1], got, err, c[3])
		}
	}
	out, err := SeriesString("sqrt(x-a)*sqrt(x-b)", "x", "3", "0")
	if got, ok := systemValue(out, map[string]complex128{"a": 4, "b": 5}); err != nil || !ok || cmplx.Abs(got+complex(math.Sqrt2, 0)) > 1e-12 {
		t.Errorf("parameters beyond the point: got %q = %v, %v", out, got, err)
	}
}
