package polynomial

// Appell F1(al; be, bp; al+1; X, Y) for a COMPLEX al (Ferratica-3pgle), and complex be, bp
// (RUBI batch 25: exp(n*arctan(a*x)) = (1-i*a*x)^(i*n/2)*(1+i*a*x)^(-i*n/2) makes both binomial exponents
// complex). Every formula below is termwise in be and bp (16.13.1, the ray identity with principal powers
// (1-vX)^(-be), the contiguous relation), so it holds for complex values unchanged.
//
// The antiderivative of tan(a + b*log(x))^p is x * F1(-i/(2b); -p, p; 1 - i/(2b); X, -X) with
// X = exp(2*i*(a + b*log(x))) (Lemma A of integrate_binomial_hypergeometric.go with the complex exponent
// n = 2*i*b, see integrate_trig_log_power.go), so al = 1/n is complex. This is the complex-al
// counterpart of cmplxAppellF1Gamma1 (complex_special_functions.go), with the same three regimes,
// selected by Re al instead of the sign of al:
//
//  1. max(|X|,|Y|) <= 0.5: the series NIST Handbook 16.13.1 (p.413), with (al)_N/(al+1)_N = al/(al+N);
//  2. Re al > 0: the ray formula F1(X,Y) = t0^al F1(t0 X, t0 Y) + al * Int_{t0}^{1} v^(al-1) (1-vX)^(-be)
//     (1-vY)^(-bp) dv (|t0^al| = t0^Re(al) < 1, nothing is amplified; v^(al-1) is the principal power
//     of a positive real v, so the formula is the termwise identity d/dt[t^al F1(tX, tY)] =
//     al t^(al-1) (1-tX)^(-be) (1-tY)^(-bp) integrated over [t0, 1]);
//  3. Re al <= 0: the contiguous relation F1(al) = (1-X)^(-be)(1-Y)^(-bp) - (be X/(al+1)) F1(al+1; be+1)
//     - (bp Y/(al+1)) F1(al+1; bp+1), termwise from 16.13.1 for every complex al with al+m+k != 0,
//     applied until Re(al+K) > 0, with the same cancellation guard (a decline, never lost digits).
//
// al + N = 0 for an integer N >= 0 (16.13.1 needs gamma = al+1 outside {0, -1, -2, ...}) is declined.

import (
	"math"
	"math/cmplx"
)

func appellF1G1SeriesC(al, be, bp complex128, X, Y complex128) (complex128, bool) {
	const maxDeg = 200
	const tol = 1e-18
	a := make([]complex128, maxDeg+1)
	b := make([]complex128, maxDeg+1)
	a[0], b[0] = 1, 1
	for i := 0; i < maxDeg; i++ {
		fi := float64(i)
		a[i+1] = a[i] * X * (be + complex(fi, 0)) / complex(fi+1, 0)
		b[i+1] = b[i] * Y * (bp + complex(fi, 0)) / complex(fi+1, 0)
	}
	sum := complex(0, 0)
	small := 0
	for d := 0; d <= maxDeg; d++ {
		var block complex128
		for m := 0; m <= d; m++ {
			block += a[m] * b[d-m]
		}
		den := al + complex(float64(d), 0)
		if den == 0 {
			return 0, false
		}
		block *= al / den
		sum += block
		if cmplx.Abs(block) <= tol*cmplx.Abs(sum) {
			small++
		} else {
			small = 0
		}
		if small >= 3 {
			return sum, true
		}
	}
	return 0, false
}

func appellF1G1RayC(al, be, bp complex128, X, Y complex128, r float64) (complex128, bool) {
	t0 := 0.25 / r
	g0, ok := appellF1G1SeriesC(al, be, bp, complex(t0, 0)*X, complex(t0, 0)*Y)
	if !ok {
		return 0, false
	}
	// The contour and the conditioning guard of the real-al ray formula (appellRayIntegral): v^(al-1) is the
	// principal power, analytic on Re v > 0, where the half discs lie.
	f := func(v complex128) complex128 {
		return cmplx.Pow(v, al-1) * cmplx.Pow(1-v*X, -be) * cmplx.Pow(1-v*Y, -bp)
	}
	integral, absInt, ok := appellRayIntegral(f, t0, X, Y)
	if !ok {
		return 0, false
	}
	val := cmplx.Pow(complex(t0, 0), al)*g0 + al*integral
	if !appellRayWellConditioned(val, cmplx.Abs(al)*absInt) {
		return 0, false
	}
	return val, true
}

func appellF1G1ShiftedC(al, be, bp complex128, X, Y complex128, r float64) (complex128, bool) {
	const maxShift = 64
	const maxAmplification = 1e6
	K := int(math.Ceil(-real(al)))
	if real(al)+float64(K) <= 0 {
		K++
	}
	if K > maxShift {
		return 0, false
	}
	type node struct {
		val  complex128
		mag  float64
		done bool
		ok   bool
	}
	memo := make([][]node, K+1)
	for k := range memo {
		memo[k] = make([]node, k+1)
	}
	var eval func(k, i int) (complex128, float64, bool)
	eval = func(k, i int) (complex128, float64, bool) {
		nd := &memo[k][i]
		if nd.done {
			return nd.val, nd.mag, nd.ok
		}
		nd.done = true
		alk, bek, bpk := al+complex(float64(k), 0), be+complex(float64(i), 0), bp+complex(float64(k-i), 0)
		if k == K {
			v, ok := appellF1G1RayC(alk, bek, bpk, X, Y, r)
			nd.val, nd.mag, nd.ok = v, cmplx.Abs(v), ok
			return nd.val, nd.mag, nd.ok
		}
		if alk+1 == 0 {
			return 0, 0, false
		}
		base := cmplx.Pow(1-X, -bek) * cmplx.Pow(1-Y, -bpk)
		val, mag := base, cmplx.Abs(base)
		if bek != 0 {
			c, cm, ok := eval(k+1, i+1)
			if !ok {
				return 0, 0, false
			}
			coef := bek / (alk + 1) * X
			val -= coef * c
			mag += cmplx.Abs(coef) * cm
		}
		if bpk != 0 {
			c, cm, ok := eval(k+1, i)
			if !ok {
				return 0, 0, false
			}
			coef := bpk / (alk + 1) * Y
			val -= coef * c
			mag += cmplx.Abs(coef) * cm
		}
		nd.val, nd.mag, nd.ok = val, mag, true
		return val, mag, true
	}
	val, mag, ok := eval(0, 0)
	if !ok || cmplx.IsNaN(val) || cmplx.IsInf(val) || math.IsNaN(mag) || math.IsInf(mag, 0) {
		return 0, false
	}
	if a := cmplx.Abs(val); mag > 0 && (a == 0 || mag > maxAmplification*a) {
		return 0, false
	}
	return val, true
}

// cmplxAppellF1Gamma1C is cmplxAppellF1Gamma1 for a complex al (same principal branch: the
// continuation along the ray t -> (tX, tY) on (C \ [1,+infinity))^2).
func cmplxAppellF1Gamma1C(al, be, bp complex128, X, Y complex128) (complex128, bool) {
	if al == 0 {
		return 1, true
	}
	if imag(al) == 0 && real(al) == math.Round(real(al)) && real(al) < 0 {
		return 0, false
	}
	for _, z := range []complex128{X, Y} {
		if imag(z) == 0 && real(z) >= 1 {
			return 0, false
		}
		if cmplx.Abs(z-1) < 1e-6 {
			return 0, false
		}
	}
	r := math.Max(cmplx.Abs(X), cmplx.Abs(Y))
	if r <= 0.5 {
		return appellF1G1SeriesC(al, be, bp, X, Y)
	}
	if real(al) > 0 {
		return appellF1G1RayC(al, be, bp, X, Y, r)
	}
	return appellF1G1ShiftedC(al, be, bp, X, Y, r)
}

// cmplxAppellF1GradC is cmplxAppellF1Grad for a complex al.
func cmplxAppellF1GradC(al, be, bp complex128, X, Y complex128) (f, fx, fy complex128, ok bool) {
	f, ok = cmplxAppellF1Gamma1C(al, be, bp, X, Y)
	if !ok {
		return 0, 0, 0, false
	}
	if al == 0 {
		return 1, 0, 0, true
	}
	gx, ok := cmplxAppellF1Gamma1C(al+1, be+1, bp, X, Y)
	if !ok {
		return 0, 0, 0, false
	}
	gy, ok := cmplxAppellF1Gamma1C(al+1, be, bp+1, X, Y)
	if !ok {
		return 0, 0, 0, false
	}
	return f, al * be / (al + 1) * gx, al * bp / (al + 1) * gy, true
}
