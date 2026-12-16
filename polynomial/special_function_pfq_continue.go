package polynomial

// Analytic continuation of pFq with p = q+1 beyond the unit disc (|z| > pfqUnitRadius) by Taylor stepping
// the generalized hypergeometric differential equation along the ray from the origin (RUBI batch 24,
// the 3F2 remainders of by-parts integrals of x^m*arcsin(c*x)^2).
//
// NIST Handbook 16.8.3: w = pFq(a; b; z) satisfies
//
//	[ theta (theta+b_1-1) ... (theta+b_q-1) - z (theta+a_1) ... (theta+a_p) ] w = 0,   theta = z d/dz,
//
// and for p = q+1 its only singularities are z = 0, 1 and infinity, with the principal branch cut along
// [1, inf) (16.2(iii), DLMF 15.2 for p = 2): the ray from 0 to z stays in the cut plane unless z is real and
// > 1, so continuation along it is the principal branch, exactly as cmplxHyp2F1 does for 2F1. Writing
// theta^k = sum_j S(k,j) z^j D^j (Stirling numbers of the second kind) turns the operator into
// sum_j z^j (s_j - z t_j) D^j w = 0 with s_p = t_p = 1, and about a regular point z0 the Taylor
// coefficients w_k of w(z0 + tau) obey a recurrence solving for w_(k+p) (the leading coefficient
// z0^p (1 - z0) is nonzero). The start values w, w', ..., w^(p-1) at |z0| = 1/2 come from the series
// (16.3.1: D^k pFq = (a)_k/(b)_k pFq(a+k; b+k)). A decline is "not evaluable", never a value.

import (
	"math"
	"math/cmplx"
)

const (
	pfqContinueStart   = 0.5
	pfqContinueTerms   = 70
	pfqContinueMaxStep = 4000
)

// pfqStirling2 is S(n, k) for 0 <= k <= n <= p.
func pfqStirling2(p int) [][]float64 {
	s := make([][]float64, p+1)
	for n := range s {
		s[n] = make([]float64, p+1)
	}
	s[0][0] = 1
	for n := 1; n <= p; n++ {
		for k := 1; k <= n; k++ {
			s[n][k] = float64(k)*s[n-1][k] + s[n-1][k-1]
		}
	}
	return s
}

// pfqThetaPoly returns the coefficients (index = power of theta) of prod (theta + shifts[i]) times theta^lead.
func pfqThetaPoly(shifts []complex128, lead int) []complex128 {
	poly := make([]complex128, lead+1)
	poly[lead] = 1
	for _, c := range shifts {
		next := make([]complex128, len(poly)+1)
		for i, v := range poly {
			next[i+1] += v
			next[i] += v * c
		}
		poly = next
	}
	return poly
}

// pfqDerivCoeffs converts a theta polynomial into the coefficients t_j of z^j D^j, j = 0..p.
func pfqDerivCoeffs(poly []complex128, p int, stir [][]float64) []complex128 {
	out := make([]complex128, p+1)
	for k, c := range poly {
		for j := 0; j <= k && j <= p; j++ {
			out[j] += c * complex(stir[k][j], 0)
		}
	}
	return out
}

// pfqContinue evaluates pFq (p = q+1) at z by Taylor stepping along the ray from the origin.
func pfqContinue(a, b []complex128, z complex128) (complex128, bool) {
	p := len(a)
	if p != len(b)+1 || p < 2 || cmplx.IsNaN(z) || cmplx.IsInf(z) {
		return 0, false
	}
	r := cmplx.Abs(z)
	if imag(z) == 0 && real(z) >= 1 {
		return 0, false
	}
	dir := z / complex(r, 0)
	return pfqContinueAlong(a, b, dir*complex(pfqContinueStart, 0), []complex128{z})
}

// pfqContinueBelowCut is pFq (p = q+1 >= 3) at a z with Re z > 1 that is ON the cut [1, inf) or so close to
// it that the ray from the origin passes within the step guard of the singular point z = 1, where
// pfqContinue declines. On the cut it returns the limit from below, the side the repository's other cut
// conventions take for arguments on (1, inf) (polylog, Hypergeometric2F1, AppellF1; the answer evaluator's
// help text). The path leaves the origin towards exp(-i*pi/4), runs below z = 1 to Re z - i*rho with
// rho = min(1, Re z - 1)/2, and rises to z; it stays in the closed lower half plane, so the value is the
// continuation from Im z < 0. For Im z > 0 the mirrored path in the upper half plane is used, which is
// homotopic in the cut plane to the ray, so the value is the principal branch. Only the value evaluator
// calls it (answer_numeric_eval.go); pfqContinue itself is unchanged.
func pfqContinueBelowCut(a, b []complex128, z complex128) (complex128, bool) {
	p := len(a)
	if p != len(b)+1 || p < 3 || cmplx.IsNaN(z) || cmplx.IsInf(z) || !(real(z) > 1) {
		return 0, false
	}
	for _, v := range b {
		if _, isInt := pfqIsNonPositiveInteger(v); isInt {
			return 0, false
		}
	}
	rho := math.Min(1, real(z)-1) / 2
	if math.Abs(imag(z)) >= rho {
		return 0, false // the ray is clear of z = 1: pfqContinue's own domain
	}
	side := -1.0
	if imag(z) > 0 {
		side = 1
	}
	start := cmplx.Rect(pfqContinueStart, side*math.Pi/4)
	return pfqContinueAlong(a, b, start, []complex128{complex(real(z), side*rho), z})
}

// pfqContinueAlong Taylor-steps from z0 (inside the unit disc, where the series gives the start values)
// through the waypoints in order and returns the value at the last one.
func pfqContinueAlong(a, b []complex128, z0 complex128, waypoints []complex128) (complex128, bool) {
	p := len(a)
	// Start values w^(k)(z0), k = 0..p-1.
	w := make([]complex128, p)
	for k := 0; k < p; k++ {
		factor := complex(1, 0)
		up := make([]complex128, p)
		low := make([]complex128, len(b))
		for i, v := range a {
			up[i] = v
			for t := 0; t < k; t++ {
				factor *= v + complex(float64(t), 0)
			}
		}
		for i, v := range b {
			low[i] = v
			for t := 0; t < k; t++ {
				factor /= v + complex(float64(t), 0)
			}
		}
		for i := range up {
			up[i] += complex(float64(k), 0)
		}
		for i := range low {
			low[i] += complex(float64(k), 0)
		}
		val, ok := cmplxHypergeometricPFQ(up, low, z0)
		if !ok {
			return 0, false
		}
		w[k] = factor * val
	}
	stir := pfqStirling2(p)
	s := pfqDerivCoeffs(pfqThetaPoly(b1Shifts(b), 1), p, stir)
	t := pfqDerivCoeffs(pfqThetaPoly(a, 0), p, stir)
	zc := z0
	leg := 0
	for step := 0; step < pfqContinueMaxStep; step++ {
		z := waypoints[leg]
		r := cmplx.Abs(z)
		remaining := z - zc
		dist := math.Min(cmplx.Abs(zc), cmplx.Abs(1-zc))
		if dist < 1e-3 {
			return 0, false
		}
		h := remaining
		if cmplx.Abs(h) > 0.4*dist {
			h = remaining / complex(cmplx.Abs(remaining), 0) * complex(0.4*dist, 0)
		}
		coefs := pfqTaylorCoefficients(w, s, t, zc, p)
		if coefs == nil {
			return 0, false
		}
		// Evaluate the Taylor series and its first p-1 derivatives at tau = h.
		next := make([]complex128, p)
		for d := 0; d < p; d++ {
			var sum complex128
			pow := complex(1, 0)
			for k := 0; k < len(coefs)-d; k++ {
				fall := 1.0
				for u := 0; u < d; u++ {
					fall *= float64(k + d - u)
				}
				sum += coefs[k+d] * complex(fall, 0) * pow
				pow *= h
			}
			next[d] = sum
		}
		w = next
		zc += h
		if cmplx.Abs(z-zc) < 1e-14*math.Max(1, r) {
			if cmplx.IsNaN(w[0]) || cmplx.IsInf(w[0]) {
				return 0, false
			}
			if leg == len(waypoints)-1 {
				return w[0], true
			}
			zc = z // the waypoint itself, so that the last leg ends exactly on its target
			leg++
		}
	}
	return 0, false
}

func b1Shifts(b []complex128) []complex128 {
	out := make([]complex128, len(b))
	for i, v := range b {
		out[i] = v - 1
	}
	return out
}

// pfqTaylorCoefficients returns w_k, k = 0..pfqContinueTerms, of w(zc + tau), from the start values and
// the operator sum_j z^j (s_j - z t_j) D^j.
func pfqTaylorCoefficients(w0, s, t []complex128, zc complex128, p int) []complex128 {
	n := pfqContinueTerms + p
	coef := make([]complex128, n+1)
	fact := complex(1, 0)
	for k := 0; k < p; k++ {
		if k > 0 {
			fact *= complex(float64(k), 0)
		}
		coef[k] = w0[k] / fact
	}
	// P_j(tau) = (zc+tau)^j (s_j - (zc+tau) t_j), as a polynomial in tau of degree j+1.
	polys := make([][]complex128, p+1)
	for j := 0; j <= p; j++ {
		zp := []complex128{1}
		for u := 0; u < j; u++ {
			nz := make([]complex128, len(zp)+1)
			for i, v := range zp {
				nz[i] += v * zc
				nz[i+1] += v
			}
			zp = nz
		}
		lin := []complex128{s[j] - zc*t[j], -t[j]}
		prod := make([]complex128, len(zp)+1)
		for i, v := range zp {
			prod[i] += v * lin[0]
			prod[i+1] += v * lin[1]
		}
		polys[j] = prod
	}
	for k := 0; k+p <= n; k++ {
		// Coefficient of tau^k: sum_j sum_i P_{j,i} (k-i+j)!/(k-i)! w_{k-i+j} = 0.
		var rest complex128
		for j := 0; j <= p; j++ {
			for i, pc := range polys[j] {
				if pc == 0 || k-i < 0 {
					continue
				}
				if j == p && i == 0 {
					continue
				}
				idx := k - i + j
				if idx > k+p-1 {
					continue
				}
				fall := 1.0
				for u := 0; u < j; u++ {
					fall *= float64(k - i + j - u)
				}
				rest += pc * complex(fall, 0) * coef[idx]
			}
		}
		lead := polys[p][0]
		if lead == 0 {
			return nil
		}
		fall := 1.0
		for u := 0; u < p; u++ {
			fall *= float64(k + p - u)
		}
		coef[k+p] = -rest / (lead * complex(fall, 0))
	}
	return coef
}
