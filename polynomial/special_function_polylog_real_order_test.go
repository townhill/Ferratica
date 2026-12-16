package polynomial

import (
	"math"
	"math/cmplx"
	"testing"
)

// polylogSlowSeries sums 25.12.10 directly, for |z| < 1 (an oracle independent of 25.12.12).
func polylogSlowSeries(s float64, z complex128) complex128 {
	sum := complex(0, 0)
	power := complex(1, 0)
	for k := 1; k <= 200000; k++ {
		power *= z
		term := power * complex(math.Pow(float64(k), -s), 0)
		sum += term
		if k > 50 && cmplx.Abs(term) < 1e-19*cmplx.Abs(sum) {
			break
		}
	}
	return sum
}

// polylogIntegralOracle evaluates NIST 25.12.11, Li_s(z) = z/Gamma(s) int_0^inf t^(s-1)/(e^t - z) dt
// (s > 0, z off [1, inf)), by the substitution t = v^m (m = 8, so that the integrand is smooth at 0 for
// s >= 1/2) and composite Simpson on [0, 60^(1/8)].
func polylogIntegralOracle(s float64, z complex128) complex128 {
	const m = 8.0
	upper := math.Pow(60, 1/m)
	const steps = 400000
	h := upper / steps
	f := func(v float64) complex128 {
		if v == 0 {
			return 0
		}
		t := math.Pow(v, m)
		return complex(m*math.Pow(v, m*s-1), 0) / (cmplx.Exp(complex(t, 0)) - z)
	}
	sum := f(0) + f(upper)
	for i := 1; i < steps; i++ {
		w := 2.0
		if i%2 == 1 {
			w = 4.0
		}
		sum += complex(w, 0) * f(float64(i)*h)
	}
	return z * sum * complex(h/3/math.Gamma(s), 0)
}

func TestPolylogRealOrderMatchesTheSeriesInsideTheUnitDisk(t *testing.T) {
	for _, s := range []float64{1.5, 0.5, -0.5, -1.5, -2.5, 0.7, 2.3, 3.7, -2.1, 1.3} {
		for _, z := range []complex128{complex(0.6, 0.3), complex(-0.8, 0.1), complex(0.2, -0.75), complex(0.55, 0), complex(-0.9, 0), complex(0.3, 0.1)} {
			got, ok := cmplxPolyLogRealOrder(s, z)
			if !ok {
				t.Fatalf("Li_%g(%v) not evaluated", s, z)
			}
			want := polylogSlowSeries(s, z)
			if cmplx.Abs(got-want) > 1e-11*(1+cmplx.Abs(want)) {
				t.Errorf("Li_%g(%v) = %v, series %v", s, z, got, want)
			}
		}
	}
}

func TestPolylogRealOrderMatchesTheIntegralOutsideTheUnitDisk(t *testing.T) {
	for _, s := range []float64{1.5, 0.5, 0.7, 2.3, 3.7} {
		for _, z := range []complex128{complex(-3, 0.5), complex(1.5, 1), complex(2, -2), complex(-6, -1), complex(0.2, 1.4)} {
			got, ok := cmplxPolyLogRealOrder(s, z)
			if !ok {
				t.Fatalf("Li_%g(%v) not evaluated", s, z)
			}
			want := polylogIntegralOracle(s, z)
			if cmplx.Abs(got-want) > 2e-7*(1+cmplx.Abs(want)) {
				t.Errorf("Li_%g(%v) = %v, integral %v", s, z, got, want)
			}
		}
	}
}

// z*d/dz Li_s = Li_(s-1) by a central difference, across the three regions and for negative orders.
func TestPolylogRealOrderDerivativeLowersTheOrder(t *testing.T) {
	for _, s := range []float64{1.5, -0.5, -2.5, 0.7, -1, -2, -3, 2.3} {
		for _, z := range []complex128{complex(0.3, 0.1), complex(-0.7, 0.4), complex(1.5, 1), complex(-4, 0.5), complex(0.02, 0.01)} {
			d, err := cdPolyLogRealOrderOf(s, cdual{z, 1})
			if err != nil {
				t.Fatalf("Li_%g(%v): %v", s, z, err)
			}
			h := complex(1e-5, 0)
			plus, ok1 := cmplxPolyLogRealOrder(s, z+h)
			minus, ok2 := cmplxPolyLogRealOrder(s, z-h)
			if !ok1 || !ok2 {
				t.Fatalf("Li_%g near %v not evaluated", s, z)
			}
			numeric := (plus - minus) / (2 * h)
			if cmplx.Abs(numeric-d.d) > 1e-6*(1+cmplx.Abs(d.d)) {
				t.Errorf("D Li_%g(%v) = %v, difference quotient %v", s, z, d.d, numeric)
			}
		}
	}
}

func TestPolylogNegativeIntegerClosedForms(t *testing.T) {
	z := complex(0.3, -0.2)
	want := map[int]complex128{
		0: z / (1 - z),
		1: z / ((1 - z) * (1 - z)),
		2: z * (1 + z) / ((1 - z) * (1 - z) * (1 - z)),
		3: z * (1 + 4*z + z*z) / cmplx.Pow(1-z, 4),
	}
	for k, w := range want {
		got, ok := polylogNegativeInteger(k, z)
		if !ok || cmplx.Abs(got-w) > 1e-13 {
			t.Errorf("Li_(-%d)(%v) = %v, want %v", k, z, got, w)
		}
		if series := polylogSlowSeries(float64(-k), z); cmplx.Abs(got-series) > 1e-11 {
			t.Errorf("Li_(-%d)(%v) = %v, series %v", k, z, got, series)
		}
	}
}

func TestPolylogRealOrderRefusesWhatItCannotEvaluate(t *testing.T) {
	if _, ok := cmplxPolyLogRealOrder(1.5, complex(500, 3)); ok {
		t.Errorf("a far argument must be outside the range")
	}
	if _, ok := cmplxPolyLogRealOrder(2.0000001, complex(0.9, 0.3)); ok {
		t.Errorf("an order next to an integer must be outside the range")
	}
	if _, ok := cmplxPolyLogRealOrder(-1, 1); ok {
		t.Errorf("the pole z = 1 of a negative order must be outside the range")
	}
}

// Below dilogSmallArgument the derivative is a series in z whose terms GROW first for a negative order
// (Codex P2 on PR 332: four terms gave 9.8e11 for D Li_(-39) at 9e-5, the value is 1.66e12). It must agree
// with Li_(s-1)(z)/z computed by the evaluator itself, for every supported order, and be continuous across
// the threshold.
func TestPolylogRealOrderSmallArgumentDerivativeIsOrderAware(t *testing.T) {
	orders := []float64{-39, -30, -20, -7, -1, -0.5, -12.5, -33.3, 0.7, 1.5, 3, 12.5, 40}
	points := []complex128{complex(9e-5, 0), complex(-9e-5, 0), complex(3e-5, 6e-5), complex(1e-7, -2e-7), complex(0, 9.9e-5)}
	for _, s := range orders {
		for _, z := range points {
			d, err := cdPolyLogRealOrderOf(s, cdual{z, 1})
			if err != nil {
				t.Fatalf("Li_%g(%v): %v", s, z, err)
			}
			lower, ok := cmplxPolyLogRealOrder(s-1, z)
			if !ok {
				t.Fatalf("Li_%g(%v) not evaluated", s-1, z)
			}
			want := lower / z
			if cmplx.Abs(d.d-want) > 1e-11*cmplx.Abs(want) {
				t.Errorf("D Li_%g(%v) = %v, Li_%g/z = %v", s, z, d.d, s-1, want)
			}
		}
		// continuity across the threshold
		below, errB := cdPolyLogRealOrderOf(s, cdual{complex(dilogSmallArgument*(1-1e-9), 0), 1})
		above, errA := cdPolyLogRealOrderOf(s, cdual{complex(dilogSmallArgument*(1+1e-9), 0), 1})
		if errB != nil || errA != nil {
			t.Fatalf("Li_%g at the threshold: %v %v", s, errB, errA)
		}
		if cmplx.Abs(below.d-above.d) > 1e-6*cmplx.Abs(above.d) {
			t.Errorf("D Li_%g jumps at the small-argument threshold: %v below, %v above", s, below.d, above.d)
		}
	}
	// the exact value of the reported case: Li_(-40)(x)/x at x = 9e-5 by direct summation in big floats
	x := 9e-5
	sum, power := 0.0, 1.0
	for k := 1; k <= 200; k++ {
		sum += math.Pow(float64(k), 40) * power
		power *= x
	}
	d, err := cdPolyLogRealOrderOf(-39, cdual{complex(x, 0), 1})
	if err != nil {
		t.Fatal(err)
	}
	if math.Abs(real(d.d)-sum) > 1e-11*sum || sum < 1.6e12 || sum > 1.7e12 {
		t.Errorf("D Li_(-39)(%g) = %v, direct sum %g", x, d.d, sum)
	}
	if at0 := polylogSmallArgumentSlope(-40, 0); at0 != 1 {
		t.Errorf("slope at 0 = %v, want 1", at0)
	}
}
