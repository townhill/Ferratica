package polynomial

// Analytic continuation of the generalized hypergeometric function p+1 F p (p = q+1 >= 2) outside the unit
// disc, on the PRINCIPAL branch (b25i; NIST Handbook 16.2(iii), 16.8.3-16.8.4, DLMF 15.2 for p = 2).
//
// PRINCIPAL BRANCH. The series 16.2.1 converges in |z| < 1 and pFq(a; b; z) with p = q+1 continues
// analytically to C \ [1, +infinity) (the only finite singularity of the ODE below besides 0 is z = 1, and
// 0 is regular for the solution given by the series). That domain is star-shaped about 0, so the
// continuation is unique and is the one obtained along the ray t -> t*z, 0 <= t <= 1. On the cut itself
// (z real, >= 1) the function is not defined here: the evaluator declines.
//
// METHOD. The ODE (16.8.3), with theta = z d/dz,
//
//	theta*(theta+b_1-1)...(theta+b_q-1) y = z*(theta+a_1)...(theta+a_p) y,
//
// rewritten as sum_m (P_m - z*Q_m) z^m y^(m) = 0 by theta^k = sum_m S2(k,m) z^m D^m (S2: Stirling numbers of
// the second kind), is stepped along the ray: at a centre c with radius R = min(|c|, |c-1|) (distance to the
// singularities 0 and 1) the Taylor coefficients of y at c follow from the coefficients 0..p-1 by the
// recurrence of the ODE, are summed at the step h = R/2 and re-expanded at c+h. The start is the direct
// series at |c0| = 1/2. A decline (ok = false) is "not evaluable", never a value.

import (
	"math"
	"math/cmplx"
)

const (
	pfqContStartRadius = 0.5
	pfqContTerms       = 90   // Taylor terms per step; the step ratio is 1/2
	pfqContMaxSteps    = 2000 // steps along the ray
	pfqContMaxModulus  = 1e3  // |z| bound
	pfqContMinRadius   = 1e-9 // distance to z = 1 below which the evaluator declines
)

// pfqPolyFromRoots returns the coefficients (index = power of theta) of prod (theta + roots[i]).
func pfqPolyFromRoots(roots []complex128) []complex128 {
	poly := []complex128{1}
	for _, r := range roots {
		next := make([]complex128, len(poly)+1)
		for i, c := range poly {
			next[i+1] += c
			next[i] += c * r
		}
		poly = next
	}
	return poly
}

// pfqThetaToDiff converts sum_k coef[k]*theta^k into sum_m out[m]*z^m D^m.
func pfqThetaToDiff(coef []complex128) []complex128 {
	n := len(coef)
	// stirling[k][m] = S2(k, m).
	stirling := make([][]float64, n)
	for k := range stirling {
		stirling[k] = make([]float64, n)
	}
	stirling[0][0] = 1
	for k := 1; k < n; k++ {
		for m := 1; m <= k; m++ {
			stirling[k][m] = float64(m)*stirling[k-1][m] + stirling[k-1][m-1]
		}
	}
	out := make([]complex128, n)
	for k, c := range coef {
		for m := 0; m <= k; m++ {
			out[m] += c * complex(stirling[k][m], 0)
		}
	}
	return out
}

// pfqBinomial is C(n, k) as a float64.
func pfqBinomial(n, k int) float64 {
	if k < 0 || k > n {
		return 0
	}
	out := 1.0
	for i := 1; i <= k; i++ {
		out = out * float64(n-k+i) / float64(i)
	}
	return out
}

// pfqContState is the Taylor coefficients u_m = y^(m)(c)/m!, m = 0..p-1, at the centre c.
type pfqContState struct {
	c complex128
	u []complex128
}

// pfqContStart sums the series at c0 (|c0| < 1) and its derivatives: y^(m)/m! = sum_j t_j * C(j, m) * c0^(j-m).
func pfqContStart(a, b []complex128, c0 complex128, order int) ([]complex128, bool) {
	u := make([]complex128, order)
	term := complex128(1)
	for j := 0; j < 4000; j++ {
		for m := 0; m < order && m <= j; m++ {
			u[m] += term * complex(pfqBinomial(j, m), 0) * cmplx.Pow(c0, complex(float64(j-m), 0))
		}
		num := complex128(1)
		for _, v := range a {
			num *= v + complex(float64(j), 0)
		}
		den := complex(float64(j+1), 0)
		for _, v := range b {
			den *= v + complex(float64(j), 0)
		}
		if den == 0 {
			return nil, false
		}
		term *= num / den
		if cmplx.Abs(term)*math.Pow(cmplx.Abs(c0), float64(j+1))*math.Pow(float64(j+1), float64(order)) < 1e-18*cmplx.Abs(u[0]) && j > 30 {
			break
		}
		if cmplx.IsNaN(term) || cmplx.IsInf(term) {
			return nil, false
		}
	}
	return u, true
}

// pfqContStep advances the state by h with the ODE's Taylor recurrence at c.
func pfqContStep(st pfqContState, h complex128, pm, qm []complex128) (pfqContState, bool) {
	n := len(st.u) // = order of the ODE
	radius := math.Min(cmplx.Abs(st.c), cmplx.Abs(st.c-1))
	rho := complex(radius, 0)
	// A'_{m,j} = A_{m,j} * rho^(n+j-m), A_{m,j} = P_m*C(m,j)*c^(m-j) - Q_m*C(m+1,j)*c^(m+1-j).
	type coefficient struct {
		m, j int
		v    complex128
	}
	var coefs []coefficient
	for m := 0; m <= n; m++ {
		for j := 0; j <= m+1; j++ {
			var v complex128
			if j <= m {
				v += pm[m] * complex(pfqBinomial(m, j), 0) * cmplx.Pow(st.c, complex(float64(m-j), 0))
			}
			v -= qm[m] * complex(pfqBinomial(m+1, j), 0) * cmplx.Pow(st.c, complex(float64(m+1-j), 0))
			v *= cmplx.Pow(rho, complex(float64(n+j-m), 0))
			coefs = append(coefs, coefficient{m, j, v})
		}
	}
	lead := complex128(0)
	for _, co := range coefs {
		if co.m == n && co.j == 0 {
			lead = co.v
		}
	}
	if lead == 0 || cmplx.IsNaN(lead) {
		return st, false
	}
	// Scaled coefficients: ut[k] = u_k * radius^k.
	ut := make([]complex128, pfqContTerms+n+1)
	for m := 0; m < n; m++ {
		ut[m] = st.u[m] * cmplx.Pow(rho, complex(float64(m), 0))
	}
	for k := 0; k+n < len(ut); k++ {
		var acc complex128
		for _, co := range coefs {
			if co.m == n && co.j == 0 {
				continue
			}
			r := k - co.j
			if r < 0 {
				continue
			}
			idx := r + co.m
			ff := 1.0 // (r+m)!/r!
			for t := 1; t <= co.m; t++ {
				ff *= float64(r + t)
			}
			acc += co.v * complex(ff, 0) * ut[idx]
		}
		ff := 1.0
		for t := 1; t <= n; t++ {
			ff *= float64(k + t)
		}
		ut[k+n] = -acc / (lead * complex(ff, 0))
		if cmplx.IsNaN(ut[k+n]) || cmplx.IsInf(ut[k+n]) {
			return st, false
		}
	}
	s := h / rho
	next := pfqContState{c: st.c + h, u: make([]complex128, n)}
	for m := 0; m < n; m++ {
		var sum complex128
		sp := complex128(1)
		for k := m; k < len(ut); k++ {
			sum += ut[k] * complex(pfqBinomial(k, m), 0) * sp
			sp *= s
		}
		next.u[m] = sum / cmplx.Pow(rho, complex(float64(m), 0))
	}
	return next, true
}

// cmplxPFQContinued is pFq(a; b; z) and its z-derivative for p = q+1 >= 2 at any z off [1, +infinity), on the
// principal branch (the file comment). ok = false: not evaluable.
func cmplxPFQContinued(a, b []complex128, z complex128) (val, dz complex128, ok bool) {
	p, q := len(a), len(b)
	if p != q+1 || p < 2 || cmplx.IsNaN(z) || cmplx.IsInf(z) {
		return 0, 0, false
	}
	r := cmplx.Abs(z)
	if r > pfqContMaxModulus || (imag(z) == 0 && real(z) >= 1) {
		return 0, 0, false
	}
	for _, v := range b {
		if _, isInt := pfqIsNonPositiveInteger(v); isInt {
			return 0, 0, false
		}
	}
	// ODE data: theta*prod(theta+b_j-1) and prod(theta+a_i).
	lowRoots := make([]complex128, 0, q+1)
	lowRoots = append(lowRoots, 0)
	for _, v := range b {
		lowRoots = append(lowRoots, v-1)
	}
	pm := pfqThetaToDiff(pfqPolyFromRoots(lowRoots))
	qm := pfqThetaToDiff(pfqPolyFromRoots(a))
	dir := z / complex(r, 0)
	if r <= pfqContStartRadius {
		dir = 1
	}
	c0 := dir * complex(math.Min(pfqContStartRadius, r), 0)
	u, okS := pfqContStart(a, b, c0, p)
	if !okS {
		return 0, 0, false
	}
	st := pfqContState{c: c0, u: u}
	for step := 0; step < pfqContMaxSteps; step++ {
		remaining := z - st.c
		dist := cmplx.Abs(remaining)
		if dist < 1e-15*math.Max(1, r) {
			break
		}
		radius := math.Min(cmplx.Abs(st.c), cmplx.Abs(st.c-1))
		if radius < pfqContMinRadius {
			return 0, 0, false
		}
		h := remaining
		if dist > radius/2 {
			h = remaining / complex(dist, 0) * complex(radius/2, 0)
		}
		var okT bool
		st, okT = pfqContStep(st, h, pm, qm)
		if !okT {
			return 0, 0, false
		}
		if step == pfqContMaxSteps-1 {
			return 0, 0, false
		}
	}
	if cmplx.IsNaN(st.u[0]) || cmplx.IsInf(st.u[0]) {
		return 0, 0, false
	}
	return st.u[0], st.u[1], true
}
