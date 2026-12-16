package polynomial

import (
	"math"
	"math/cmplx"
	"testing"

	"ferratica/parser"
)

// polylogReferenceSeries sums z^k/k^n far past float64 precision; valid for |z| < 1.
func polylogReferenceSeries(n int, z complex128) complex128 {
	sum := complex(0, 0)
	power := complex(1, 0)
	for k := 1; k <= 20000; k++ {
		power *= z
		sum += power / complex(math.Pow(float64(k), float64(n)), 0)
		if cmplx.Abs(power) < 1e-20 {
			break
		}
	}
	return sum
}

// polylogRayQuadrature integrates Li_n(z) = Li_n(z0) + int_{z0}^{z} Li_(n-1)(t)/t dt along the
// segment from z0 to z by composite Gauss-Legendre, with Li_(n-1) from the evaluator under test one
// order down (order 2 is the independent cmplxDilog).
func polylogSegmentQuadrature(t *testing.T, n int, z0, z complex128) complex128 {
	t.Helper()
	nodes := [...]float64{-0.9061798459386640, -0.5384693101056831, 0, 0.5384693101056831, 0.9061798459386640}
	weights := [...]float64{0.2369268850561891, 0.4786286704993665, 0.5688888888888889, 0.4786286704993665, 0.2369268850561891}
	const panels = 400
	sum := complex(0, 0)
	step := (z - z0) / panels
	for p := 0; p < panels; p++ {
		a := z0 + step*complex(float64(p), 0)
		for i, x := range nodes {
			pt := a + step*complex((x+1)/2, 0)
			lower, ok := cmplxPolyLog(n-1, pt)
			if !ok {
				t.Fatalf("Li_%d(%v) not evaluated", n-1, pt)
			}
			sum += complex(weights[i]/2, 0) * step * lower / pt
		}
	}
	return sum
}

func polylogClose(a, b complex128, tol float64) bool {
	return cmplx.Abs(a-b) <= tol*math.Max(1, cmplx.Abs(b))
}

func TestPolyLogHigherOrderMatchesSeriesInsideUnitDisc(t *testing.T) {
	points := []complex128{0.3, -0.45, 0.6, -0.9, 0.93, complex(0.5, 0.5), complex(-0.6, 0.7), complex(0.1, -0.94),
		complex(0.7, 0.6), complex(-0.2, -0.9), 0.51, 0.49, complex(0.35, 0.36)}
	for n := 3; n <= 8; n++ {
		for _, z := range points {
			got, ok := cmplxPolyLog(n, z)
			if !ok {
				t.Fatalf("Li_%d(%v) declined", n, z)
			}
			if want := polylogReferenceSeries(n, z); !polylogClose(got, want, 1e-13) {
				t.Errorf("Li_%d(%v) = %v, series %v", n, z, got, want)
			}
		}
	}
}

func TestPolyLogHigherOrderKnownValues(t *testing.T) {
	zeta3 := 1.2020569031595942854
	got, ok := cmplxPolyLog(3, 1)
	if !ok || !polylogClose(got, complex(zeta3, 0), 1e-15) {
		t.Errorf("Li_3(1) = %v, want zeta(3) = %v", got, zeta3)
	}
	// Li_n(-1) = -(1 - 2^(1-n)) zeta(n)  (NIST 25.12.. eta function).
	got, ok = cmplxPolyLog(3, -1)
	if !ok || !polylogClose(got, complex(-0.75*zeta3, 0), 1e-15) {
		t.Errorf("Li_3(-1) = %v, want %v", got, -0.75*zeta3)
	}
	// Li_3(1/2) = 7/8 zeta(3) - pi^2 ln2/12 + ln2^3/6.
	ln2 := math.Ln2
	want := 7.0/8*zeta3 - math.Pi*math.Pi*ln2/12 + ln2*ln2*ln2/6
	got, ok = cmplxPolyLog(3, 0.5)
	if !ok || !polylogClose(got, complex(want, 0), 1e-15) {
		t.Errorf("Li_3(1/2) = %v, want %v", got, want)
	}
	zeta4 := math.Pow(math.Pi, 4) / 90
	got, ok = cmplxPolyLog(4, 1)
	if !ok || !polylogClose(got, complex(zeta4, 0), 1e-15) {
		t.Errorf("Li_4(1) = %v, want %v", got, zeta4)
	}
}

// Outside the unit disc there is no series: integrate z*D Li_n = Li_(n-1) from a point inside along a
// path that stays off the cut [1, +inf).
func TestPolyLogHigherOrderMatchesQuadratureOutsideUnitDisc(t *testing.T) {
	type leg struct{ from, to complex128 }
	legs := []leg{
		{complex(0.2, 0.3), complex(1.5, 1.0)},
		{complex(0.2, 0.3), complex(3.0, 2.0)},
		{complex(0.2, -0.3), complex(1.2, -0.4)},
		{complex(0.2, -0.3), complex(5.0, -1.0)},
		{complex(-0.3, 0.1), complex(-4.0, 0.5)},
		{complex(-0.3, 0.1), complex(-1.9, 0.0)},
		{complex(-0.3, 0.1), complex(-2.1, 0.0)},
		{complex(0.1, 0.4), complex(0.3, 1.99)},
		{complex(0.1, 0.4), complex(0.3, 2.01)},
		{complex(0.2, 0.3), complex(1.01, 0.05)},
		{complex(0.2, -0.3), complex(1.01, -0.05)},
		{complex(0.2, 0.3), complex(40.0, 25.0)},
	}
	for n := 3; n <= 7; n++ {
		for _, l := range legs {
			start, ok := cmplxPolyLog(n, l.from)
			if !ok {
				t.Fatalf("Li_%d(%v) declined", n, l.from)
			}
			want := start + polylogSegmentQuadrature(t, n, l.from, l.to)
			got, ok := cmplxPolyLog(n, l.to)
			if !ok {
				t.Fatalf("Li_%d(%v) declined", n, l.to)
			}
			if !polylogClose(got, want, 1e-11) {
				t.Errorf("Li_%d(%v) = %v, quadrature %v", n, l.to, got, want)
			}
		}
	}
}

// On the cut the value is the limit from below, in every region.
func TestPolyLogHigherOrderCutIsLimitFromBelow(t *testing.T) {
	for n := 3; n <= 6; n++ {
		for _, x := range []float64{1.3, 1.9, 2.5, 17} {
			on, ok := cmplxPolyLog(n, complex(x, 0))
			below, okB := cmplxPolyLog(n, complex(x, -1e-9))
			above, okA := cmplxPolyLog(n, complex(x, 1e-9))
			if !ok || !okB || !okA {
				t.Fatalf("Li_%d near %v declined", n, x)
			}
			if !polylogClose(on, below, 1e-7) {
				t.Errorf("Li_%d(%v) = %v is not the limit from below %v", n, x, on, below)
			}
			// The jump across the cut is 2 pi i ln(x)^(n-1)/(n-1)!  (25.12.. discontinuity).
			factorial := 1.0
			for k := 2; k <= n-1; k++ {
				factorial *= float64(k)
			}
			jump := complex(0, 2*math.Pi*math.Pow(math.Log(x), float64(n-1))/factorial)
			if !polylogClose(above-below, jump, 1e-6) {
				t.Errorf("Li_%d jump at %v = %v, want %v", n, x, above-below, jump)
			}
		}
	}
}

func TestPolyLogHigherOrderContinuousAcrossRegionBoundaries(t *testing.T) {
	for n := 3; n <= 8; n++ {
		for _, radius := range []float64{polylogSeriesRadius, polylogInversionRadius} {
			for k := 0; k < 16; k++ {
				angle := 0.2 + 2*math.Pi*float64(k)/16
				dir := cmplx.Rect(1, angle)
				in, ok1 := cmplxPolyLog(n, dir*complex(radius*(1-1e-12), 0))
				out, ok2 := cmplxPolyLog(n, dir*complex(radius*(1+1e-12), 0))
				if !ok1 || !ok2 {
					t.Fatalf("Li_%d declined at radius %v angle %v", n, radius, angle)
				}
				if !polylogClose(in, out, 1e-10) {
					t.Errorf("Li_%d jumps at radius %v angle %v: %v vs %v", n, radius, angle, in, out)
				}
			}
		}
	}
}

// cdEval: the derivative of polylog(n, g(x)) is polylog(n-1, g)*g'/g, checked by a central difference.
func TestPolyLogHigherOrderEvaluatesInComplexAD(t *testing.T) {
	for _, src := range []string{"polylog(3, x)", "polylog(4, 2*x-1)", "polylog(5, 1/x)", "polylog(3, -3*x^2)"} {
		expr, errs := parser.Parse(src)
		if len(errs) > 0 {
			t.Fatalf("%s did not parse: %v", src, errs)
		}
		for _, x := range []complex128{complex(0.4, 0.3), complex(-1.7, 0.6), complex(2.5, -1.1)} {
			at := func(p complex128) cdual {
				d, err := cdEval(expr, "x", map[string]complex128{"x": p})
				if err != nil {
					t.Fatalf("%s at %v: %v", src, p, err)
				}
				return d
			}
			h := complex(1e-5, 0)
			numeric := (at(x+h).v - at(x-h).v) / (2 * h)
			if got := at(x).d; !polylogClose(got, numeric, 1e-7) {
				t.Errorf("D %s at %v = %v, central difference %v", src, x, got, numeric)
			}
		}
	}
}
