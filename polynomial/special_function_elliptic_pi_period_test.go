package polynomial

import (
	"math"
	"math/cmplx"
	"testing"
)

// The split formula for m > 1 must reproduce the Carlson value wherever that one exists (n < 1).
func TestEllipticCompletePiRealMatchesCarlsonBelowThePole(t *testing.T) {
	for _, c := range [][2]float64{{0.5, 2}, {-2, 2}, {0.9, 3.7}, {-0.3, 1.2}, {0.25, 9}} {
		want, ok := ellipticFPiOnStrip(complex(math.Pi/2, 0), complex(c[0], 0), complex(c[1], 0), true)
		if !ok {
			t.Fatalf("Carlson declined n=%g m=%g", c[0], c[1])
		}
		got, ok := ellipticCompletePiReal(c[0], c[1])
		if !ok || cmplx.Abs(got-want) > 1e-12*(1+cmplx.Abs(want)) {
			t.Errorf("n=%g m=%g: got %v ok=%v, want %v", c[0], c[1], got, ok, want)
		}
	}
}

// pvQuadrature is the principal value of int_lo^hi f with one simple pole at t0, by pairing t0 +- h, and a
// sqrt change of variable at each end (so inverse-square-root endpoint singularities are integrated).
func pvQuadrature(f func(float64) float64, lo, hi, t0 float64) float64 {
	smooth := func(g func(float64) float64, a, b float64) float64 {
		// t = a + (b-a) (3u^2 - 2u^3) clusters quadratically at both ends.
		const steps = 400000
		sum := 0.0
		for i := 0; i < steps; i++ {
			u := (float64(i) + 0.5) / steps
			sum += g(a+(b-a)*u*u*(3-2*u)) * (b - a) * 6 * u * (1 - u) / steps
		}
		return sum
	}
	if t0 <= lo || t0 >= hi {
		return smooth(f, lo, hi)
	}
	d := math.Min(t0-lo, hi-t0)
	const steps = 400000
	paired := 0.0
	for i := 0; i < steps; i++ {
		h := d * (float64(i) + 0.5) / steps
		paired += (f(t0+h) + f(t0-h)) * d / steps
	}
	if t0-d > lo {
		return paired + smooth(f, lo, t0-d)
	}
	return paired + smooth(f, t0+d, hi)
}

func TestEllipticCompletePiPrincipalValueAgainstQuadrature(t *testing.T) {
	for _, c := range [][2]float64{{2, -1}, {1.3, 0.4}, {5, -3}, {3, 2}, {1.5, 2}, {7, 2}, {1.2, 4}} {
		n, m := c[0], c[1]
		t0 := math.Asin(1 / math.Sqrt(n))
		re := func(x float64) float64 {
			s := math.Sin(x)
			return 1 / ((1 - n*s*s) * math.Sqrt(math.Abs(1-m*s*s)))
		}
		var want complex128
		if m < 1 {
			want = complex(pvQuadrature(re, 0, math.Pi/2, t0), 0)
		} else {
			t1 := math.Asin(1 / math.Sqrt(m))
			// D < 0 past t1: 1/(+i sqrt|D|) = -i/sqrt|D|.
			want = complex(pvQuadrature(re, 0, t1, t0), -pvQuadrature(re, t1, math.Pi/2, t0))
		}
		got, ok := ellipticCompletePiPrincipalValue(complex(n, 0), complex(m, 0))
		if !ok || cmplx.Abs(got-want) > 2e-3*(1+cmplx.Abs(want)) {
			t.Errorf("n=%g m=%g: got %v ok=%v, quadrature %v", n, m, got, ok, want)
		}
	}
	for _, c := range [][2]float64{{1, 0.5}, {2, 2}, {2, 1}, {0.5, 0.5}} {
		if _, ok := ellipticCompletePiPrincipalValue(complex(c[0], 0), complex(c[1], 0)); ok {
			t.Errorf("n=%g m=%g must be declined", c[0], c[1])
		}
	}
}
