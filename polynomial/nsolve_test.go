package polynomial

import (
	"errors"
	"math"
	"math/cmplx"
	"strings"
	"testing"
)

func nsolveOne(t *testing.T, equation string, opts NSolveOptions) *NSolveResult {
	t.Helper()
	res, err := NSolveString(equation, "x", opts)
	if err != nil {
		t.Fatalf("%s %+v: %v", equation, opts, err)
	}
	if len(res.Roots) != 1 || res.Roots[0].Im != 0 {
		t.Fatalf("%s %+v: want one real root, got %+v", equation, opts, res.Roots)
	}
	return res
}

func nsolveStart(s string) NSolveOptions { return NSolveOptions{Start: s, HasStart: true} }

func nsolveInterval(lo, hi string) NSolveOptions {
	return NSolveOptions{IntervalLo: lo, IntervalHi: hi, HasInterval: true}
}

// A root that the method establishes is the float64 number nearest the root, or its neighbour, and
// the residual reported is |f| there.
func TestNSolveRealRoots(t *testing.T) {
	cases := []struct {
		equation string
		opts     NSolveOptions
		want     float64
		method   string
	}{
		{"x^5-x-1", nsolveStart("1"), 1.1673039782614187, NSolveMethodNewton},
		{"x^5-x-1", nsolveInterval("1", "2"), 1.1673039782614187, NSolveMethodBisection},
		{"cos(x) = x", nsolveStart("1"), 0.7390851332151607, NSolveMethodNewton},
		{"cos(x) = x", nsolveInterval("0", "1"), 0.7390851332151607, NSolveMethodBisection},
		{"x^2 = 2", nsolveStart("-1"), -math.Sqrt2, NSolveMethodNewton},
		{"x^2 - 2", nsolveInterval("0", "pi/2"), math.Sqrt2, NSolveMethodBisection},
		{"x^2 - 2", nsolveInterval("2", "1"), math.Sqrt2, NSolveMethodBisection}, // ends in either order
		{"sin(x)", nsolveStart("3"), math.Pi, NSolveMethodNewton},
		{"x*exp(x) = 1", nsolveStart("0"), 0.5671432904097838, NSolveMethodNewton},
		{"log(x) = 1", nsolveInterval("1", "5"), math.E, NSolveMethodBisection},
		{"sqrt(x) - 2", nsolveStart("1"), 4, NSolveMethodNewton},
		{"x", nsolveInterval("-1", "2"), 0, NSolveMethodBisection},
		// A special function of evalf, which the float64 evaluators do not have.
		{"Si(x) = 1", nsolveStart("1"), 1.0648397255365610, NSolveMethodNewton},
		// abs is taken by the float64 evaluator.
		{"abs(x) - 1", nsolveStart("3"), 1, NSolveMethodNewton},
		// Roots of multiplicity three (a sign change) and two (none).
		{"(x-1)^3", nsolveStart("3"), 1, NSolveMethodNewton},
		{"(x^2-2)^2", nsolveStart("3"), math.Sqrt2, NSolveMethodNewton},
	}
	for _, c := range cases {
		res := nsolveOne(t, c.equation, c.opts)
		got := res.Roots[0].Re
		if math.Abs(got-c.want) > 4e-16*math.Max(1, math.Abs(c.want)) {
			t.Errorf("%s %+v: got %v, want %v", c.equation, c.opts, got, c.want)
		}
		if res.Method != c.method {
			t.Errorf("%s %+v: method %q, want %q", c.equation, c.opts, res.Method, c.method)
		}
		if res.Residual < 0 || res.Residual > 1e-14 {
			t.Errorf("%s %+v: residual %v", c.equation, c.opts, res.Residual)
		}
		if res.Iterations < 0 || (res.Method == NSolveMethodBisection && c.want != 0 && res.Iterations > 70) {
			t.Errorf("%s %+v: %d iterations", c.equation, c.opts, res.Iterations)
		}
	}
}

// What is not a root is declined with the reason, never answered: no real root, a pole, a jump, a
// function that only tends to zero, a start outside the domain, an interval without a sign change.
func TestNSolveDeclines(t *testing.T) {
	cases := []struct {
		equation string
		opts     NSolveOptions
		reason   string
	}{
		{"x^2+1 = 0", nsolveStart("1"), "does not change sign"},
		{"x^2+1 = 0", nsolveStart("1/2"), "does not change sign"},
		{"x^4+x^2+3", nsolveStart("-2"), "does not change sign"},
		{"exp(-x)", nsolveStart("1"), "did not converge"},
		{"1/x", nsolveStart("1"), ""},
		{"tan(x)", nsolveInterval("1", "2"), "a pole or a jump"},
		{"1/(x-1/3)", nsolveInterval("0", "1"), "a pole or a jump"},
		{"1/x", nsolveInterval("-1", "1"), "division by zero"},
		{"floor(x) - 1/2", nsolveInterval("0", "2"), "a pole or a jump"},
		{"sgn(x-1/3) + 1/2", nsolveInterval("0", "1"), "a pole or a jump"},
		{"x^2-2", nsolveInterval("2", "3"), "no sign change"},
		{"log(x)", nsolveStart("-1"), "no value at the starting value"},
		{"log(x)", nsolveInterval("-1", "2"), "no value at x = -1"},
	}
	for _, c := range cases {
		res, err := NSolveString(c.equation, "x", c.opts)
		if err == nil {
			t.Errorf("%s %+v: want it declined, got %+v", c.equation, c.opts, res)
			continue
		}
		if errors.Is(err, ErrNumericInput) {
			t.Errorf("%s %+v: declined as an input error: %v", c.equation, c.opts, err)
		}
		if !strings.Contains(err.Error(), c.reason) {
			t.Errorf("%s %+v: reason %q does not contain %q", c.equation, c.opts, err, c.reason)
		}
	}
}

func TestNSolveInputErrors(t *testing.T) {
	cases := []struct {
		equation string
		opts     NSolveOptions
	}{
		{"x - a", nsolveStart("1")},
		{"y^2 - 2", nsolveStart("1")},
		{"x^2 - 2", nsolveStart("a")},
		{"x^2 - 2", nsolveInterval("1", "1")},
		{"x^2 - 2", NSolveOptions{Start: "1", HasStart: true, IntervalLo: "0", IntervalHi: "2", HasInterval: true}},
		{"sin(x)", NSolveOptions{}}, // every root: polynomials only
		{"x = 1 = 2", nsolveStart("1")},
	}
	for _, c := range cases {
		if _, err := NSolveString(c.equation, "x", c.opts); !errors.Is(err, ErrNumericInput) {
			t.Errorf("%s %+v: want an input error, got %v", c.equation, c.opts, err)
		}
	}
}

// Every root of a polynomial: as many as the degree, each a root to float64 rounding, real roots
// first and exactly real, the complex ones in conjugate pairs for real coefficients.
func TestNSolvePolynomialRoots(t *testing.T) {
	cases := []struct {
		equation string
		coeffs   []complex128 // ascending
		realN    int
	}{
		{"x^5-x-1", []complex128{-1, -1, 0, 0, 0, 1}, 1},
		{"x^2+1 = 0", []complex128{1, 0, 1}, 0},
		{"x^3 = 2*x", []complex128{0, -2, 0, 1}, 3},
		{"(x-1)*(x-2)*(x-3)*(x+1/2)", []complex128{-3, -0.5, 8, -5.5, 1}, 4},
		{"x^3 - 2*x + sqrt(2)", []complex128{math.Sqrt2, -2, 0, 1}, 1},
		{"2*x^2/3 - pi", []complex128{-math.Pi, 0, 2.0 / 3}, 2},
		{"x^2 - i", []complex128{-1i, 0, 1}, 0},
		{"x^18 - 2", append(append([]complex128{-2}, make([]complex128, 17)...), 1), 2},
	}
	for _, c := range cases {
		res, err := NSolveString(c.equation, "x", NSolveOptions{})
		if err != nil {
			t.Errorf("%s: %v", c.equation, err)
			continue
		}
		degree := len(c.coeffs) - 1
		if len(res.Roots) != degree || res.Method != NSolveMethodPolynomial || res.Iterations != -1 {
			t.Errorf("%s: %d roots, method %q, iterations %d", c.equation, len(res.Roots), res.Method, res.Iterations)
			continue
		}
		realN, worst := 0, 0.0
		for i, r := range res.Roots {
			z := complex(r.Re, r.Im)
			var p, size complex128
			for k := degree; k >= 0; k-- {
				p = p*z + c.coeffs[k]
				size = size*complex(cmplx.Abs(z), 0) + complex(cmplx.Abs(c.coeffs[k]), 0)
			}
			if cmplx.Abs(p) > 1e-14*real(size) {
				t.Errorf("%s: p(%v) = %v", c.equation, z, p)
			}
			worst = math.Max(worst, cmplx.Abs(p))
			if r.Im == 0 {
				realN++
				if i >= c.realN {
					t.Errorf("%s: real root %v after a complex one", c.equation, r.Re)
				}
			}
			for j := 0; j < i; j++ {
				if res.Roots[j] == r {
					t.Errorf("%s: the root %v twice", c.equation, z)
				}
			}
		}
		if realN != c.realN {
			t.Errorf("%s: %d real roots, want %d: %+v", c.equation, realN, c.realN, res.Roots)
		}
		// The residual reported is the one measured here, up to the rounding of this check.
		if res.Residual > 1e-13 || math.Abs(res.Residual-worst) > 1e-14*(1+worst)+4*worst {
			t.Errorf("%s: residual %v, measured %v", c.equation, res.Residual, worst)
		}
	}
	// The five roots of x^5 - x - 1 to the digits of a float64.
	res, err := NSolveString("x^5-x-1", "x", NSolveOptions{})
	if err != nil {
		t.Fatal(err)
	}
	want := []NSolveRoot{
		{1.1673039782614187, 0},
		{-0.7648844336005847, -0.3524715460317263},
		{-0.7648844336005847, 0.3524715460317263},
		{0.1812324444698754, -1.0839541013177107},
		{0.1812324444698754, 1.0839541013177107},
	}
	for i, w := range want {
		if got := res.Roots[i]; math.Abs(got.Re-w.Re) > 4e-16 || math.Abs(got.Im-w.Im) > 4e-16 {
			t.Errorf("root %d of x^5-x-1: got %+v, want %+v", i, got, w)
		}
	}
}

// A repeated root and a degree beyond the root isolation are declined, not answered.
func TestNSolvePolynomialRootsDeclines(t *testing.T) {
	for _, equation := range []string{"(x-1)^2", "x^2*(x-1)", "(x^2+1)^2*(x-3)", "x^19 - 1", "x^40 + x + 1"} {
		res, err := NSolveString(equation, "x", NSolveOptions{})
		if err == nil || errors.Is(err, ErrNumericInput) {
			t.Errorf("%s: want it declined, got %+v, %v", equation, res, err)
		}
	}
}
