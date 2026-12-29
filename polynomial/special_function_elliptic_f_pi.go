package polynomial

// Complex128 values and forward-mode derivatives of the incomplete elliptic integrals of the first and
// third kind, for cdEval (complex_ad_verifier.go), in the PARAMETER convention (m = k^2) and the
// RUBI/Maxima argument order that buildEllipticE and special_function_dilog_elliptic.go use:
//
//	F(phi | m)     = int_0^phi dt / sqrt(1 - m sin(t)^2)                     (NIST 19.2.4)
//	Pi(n; phi | m) = int_0^phi dt / ((1 - n sin(t)^2) sqrt(1 - m sin(t)^2))  (NIST 19.2.7; the handbook
//	                 writes Pi(phi, alpha^2, k) with alpha^2 = n and k^2 = m)
//
// Carlson forms (NIST 19.25.5 and 19.25.14), s = sin phi, c = cos phi, D = 1 - m s^2:
//
//	F  = s R_F(c^2, D, 1)
//	Pi = s R_F(c^2, D, 1) + (n/3) s^3 R_J(c^2, D, 1, 1 - n s^2)
//
// R_F is cmplxCarlsonRF; R_J is computed here by Carlson's duplication (NIST 19.36.1 with the R_C
// terms 19.36.1, R_C(x, y) = R_F(x, y, y) by 19.16.6).
//
// The branch conventions are EXACTLY those of E(phi | m) documented in special_function_dilog_elliptic.go:
// in the strip |Re phi| < pi/2 the principal square root of D is taken (on the real segments where
// D < 0 that is +i sqrt|D|), the value is the integral of that root along the ray from 0, and outside
// the strip F(phi + k pi) = F(phi) + 2k F(pi/2), Pi(n; phi + k pi) = Pi(n; phi) + 2k Pi(n; pi/2); the
// lines Re phi = pi/2 + k pi off the real axis put c^2 on Carlson's cut and are declined.
//
// COMPLEX m (RUBI 7.6: acsch beside sqrt(d+e*x) has the branch points +-i/c, so m = 2*i*e/(c*d+i*e)). The
// Carlson forms above are taken as the DEFINITION, with principal square roots in the duplication
// (NIST 19.36.1 holds for arguments in the plane cut along the negative real axis, at most one of them 0).
// On the strip, s*R_F(c^2, D, 1) is analytic in phi wherever D = 1 - m s^2 is off the closed negative real
// axis, its phi-derivative is 1/sqrt(D) with the principal root there (cos phi has positive real part, so
// sqrt(c^2) = cos phi), and it is the integral 19.2.4 of the principal root along the straight path from 0
// whenever D(t) stays off that axis on the path. The function is DISCONTINUOUS exactly on the curves
//
//	{phi : m sin(phi)^2 in [1, +inf)}      (D on the closed negative real axis),
//
// across which the principal root of D changes sign, and (declined) on the lines Re phi = pi/2 + k pi off the
// real axis. For a non-real m a point within rounding of such a curve is DECLINED (ellipticCutBand); the real-m
// convention (+i sqrt|D| on the real segments) is unchanged, and a real m is declined only where rounding noise in
// D would choose the side (ellipticOnUndecidedCut).
// The quasi-period rule F(phi + k pi) = F(phi) + 2k F(pi/2) is kept: the integrand is pi-periodic and for a
// non-real m the real path never meets D <= 0. Declined as before: m = 1 beyond F on the strip, R_J where
// 1 - n s^2 is on the closed negative real axis (poles on the path, Cauchy principal values), and every
// duplication that does not converge (carlsonMaxSteps) or whose R_J fails its cross-check.
//
// n may be complex (a conjugate pair of Pi terms arises from an unsplit quadratic factor); then 1 - n s^2 is off
// the real axis along the whole ray unless n s^2 is real, and the same endpoint test applies. Declined (never
// approximated): complex or non-constant m, non-constant n; Pi where 1 - n s^2 lies on the closed
// negative real axis, R_J's cut, which is where the integrand has its poles on the path or where a
// Cauchy principal value would be needed (so n > 1 on the real axis past arcsin(1/sqrt n); the quasi-period
// for real n > 1 is the principal value of NIST 19.6.5, ellipticCompletePiPrincipalValue; and the
// complete integral Pi(1 | m)); m = 1 except F on the strip (F(phi | 1) = atanh(sin phi),
// whose complete integral is infinite).
//
// Derivatives in phi are the principal-root integrands: D_phi F = 1/sqrt(D) and
// D_phi Pi = 1/((1 - n s^2) sqrt(D)).

import (
	"math"
	"math/cmplx"
	"sort"

	"ferratica/ast"
)

// cmplxCarlsonRC computes R_C(x, y) = R_F(x, y, y) (NIST 19.16.6) for y != 0.
func cmplxCarlsonRC(x, y complex128) (complex128, bool) {
	if y == 0 {
		return 0, false
	}
	return cmplxCarlsonRF(x, y, y)
}

// cmplxCarlsonRJ computes R_J(x, y, z, p) by duplication and the series of NIST 19.36.1. At most one
// of x, y, z may vanish; p must be nonzero and off the closed negative real axis. Callers pass
// cmplxPlusZeroImag values.
func cmplxCarlsonRJ(x, y, z, p complex128) (complex128, bool) {
	if p == 0 || (x == 0 && y == 0) || (y == 0 && z == 0) || (x == 0 && z == 0) {
		return 0, false
	}
	a := (x + y + z + 2*p) / 5
	bound := math.Pow(carlsonRelTolerance/4, -1.0/6) * carlsonSpread(a, x, y, z, p)
	scale := 1.0
	var sum complex128
	for step := 0; bound > cmplx.Abs(a); step++ {
		if step == carlsonMaxSteps {
			return 0, false
		}
		sx, sy, sz := cmplx.Sqrt(x), cmplx.Sqrt(y), cmplx.Sqrt(z)
		lambda := sx*sy + sy*sz + sz*sx
		alpha := p*(sx+sy+sz) + sx*sy*sz
		alpha *= alpha
		beta := p * (p + lambda) * (p + lambda)
		rc, ok := cmplxCarlsonRC(alpha, beta)
		if !ok {
			return 0, false
		}
		sum += complex(scale, 0) * rc
		x, y, z, p, a = (x+lambda)/4, (y+lambda)/4, (z+lambda)/4, (p+lambda)/4, (a+lambda)/4
		scale /= 4
		bound /= 4
	}
	if a == 0 || !carlsonUsable(a, x, y, z, p, sum) {
		return 0, false
	}
	bx, by, bz := (a-x)/a, (a-y)/a, (a-z)/a
	bp := -(bx + by + bz) / 2
	xyz := bx * by * bz
	e2 := bx*by + bx*bz + by*bz - 3*bp*bp
	e3 := xyz + 2*e2*bp + 4*bp*bp*bp
	e4 := (2*xyz + e2*bp + 3*bp*bp*bp) * bp
	e5 := xyz * bp * bp
	series := 1 - 3*e2/14 + e3/6 + 9*e2*e2/88 - 3*e4/22 - 9*e2*e3/52 + 3*e5/26
	return complex(scale, 0)*series/(a*cmplx.Sqrt(a)) + 3*sum, true
}

// gauss16Nodes and gauss16Weights are the 16-point Gauss-Legendre rule on [-1, 1].
var gauss16Nodes = [...]float64{-0.9894009349916499, -0.9445750230732326, -0.8656312023878318, -0.7554044083550030,
	-0.6178762444026438, -0.4580167776572274, -0.2816035507792589, -0.0950125098376374,
	0.0950125098376374, 0.2816035507792589, 0.4580167776572274, 0.6178762444026438,
	0.7554044083550030, 0.8656312023878318, 0.9445750230732326, 0.9894009349916499}

var gauss16Weights = [...]float64{0.0271524594117541, 0.0622535239386479, 0.0951585116824928, 0.1246289712555339,
	0.1495959888165767, 0.1691565193950025, 0.1826034150449236, 0.1894506104550685,
	0.1894506104550685, 0.1826034150449236, 0.1691565193950025, 0.1495959888165767,
	0.1246289712555339, 0.0951585116824928, 0.0622535239386479, 0.0271524594117541}

func gauss16(f func(float64) complex128, lo, hi float64) complex128 {
	var sum complex128
	half, mid := (hi-lo)/2, (hi+lo)/2
	for i, x := range gauss16Nodes {
		sum += complex(gauss16Weights[i]*half, 0) * f(mid+x*half)
	}
	return sum
}

// adaptiveGauss16 integrates f over [lo, hi] by bisection until a panel agrees with its two halves to
// relTol * |total| (absTol as a floor); ok is false when the depth budget runs out first.
func adaptiveGauss16(f func(float64) complex128, lo, hi float64, relTol float64) (complex128, bool) {
	const maxDepth, maxPanels = 40, 4000
	panels := 0
	total := gauss16(f, lo, hi)
	absTol := relTol * cmplx.Abs(total) / 8
	converged := true
	var rec func(lo, hi float64, whole complex128, depth int) complex128
	rec = func(lo, hi float64, whole complex128, depth int) complex128 {
		mid := (lo + hi) / 2
		panels += 2
		if panels > maxPanels {
			converged = false
			return whole
		}
		l, r := gauss16(f, lo, mid), gauss16(f, mid, hi)
		if cmplx.Abs(l+r-whole) <= absTol*(hi-lo)/(1-0) || cmplx.Abs(l+r-whole) <= 1e-300 {
			return l + r
		}
		if depth >= maxDepth {
			converged = false
			return l + r
		}
		return rec(lo, mid, l, depth+1) + rec(mid, hi, r, depth+1)
	}
	val := rec(lo, hi, total, 0)
	return val, converged
}

// cmplxCarlsonRJQuadrature evaluates the defining integral (NIST 19.16.2)
//
//	R_J(x, y, z, p) = (3/2) int_0^inf dt / ((t + p) sqrt((t+x)(t+y)(t+z)))
//
// with principal roots, for p off the closed negative real axis, by adaptive Gauss-Legendre. It is the
// reference the duplication result is checked against, and the value used where the two disagree.
//
// x, y and z may be 0 (at most one of them) or lie on the negative real axis, any number of them: such an
// argument w is read with arg = +pi (the callers pass cmplxPlusZeroImag values), so sqrt(t + w) is
// i sqrt(-w - t) for t < -w, which is the limit of the integral at w + i0. Each t_k = -w_k is then an
// integrable 1/sqrt singularity on the path. The path [0, inf) is cut at those points; every finite piece
// is halved, the left half taken with t = a + u^2 and the right half with t = b - u^2, which cancel a root
// that vanishes at the end exactly (the vanishing root is formed as u or i*u, never as a difference that
// cancels), and the tail beyond the last point with t = c + u^2, u = v/(1-v). With no negative argument
// that is the substitution t = u^2 over the whole path, which also removes the 1/sqrt(t + x) peak of a
// small x. Two negative arguments at the same point make the integral diverge and are declined.
//
// p on the negative real axis is read the same way, as p + i0: the pole t = -p is then just below the path.
// That limit is taken when x, y and z also lie in the closed upper half-plane (cmplxCarlsonRJRotated), and
// declined otherwise; p = 0 is declined.
func cmplxCarlsonRJQuadrature(x, y, z, p complex128, relTol float64) (complex128, bool) {
	if imag(p) == 0 && real(p) <= 0 {
		if real(p) < 0 && imag(x) >= 0 && imag(y) >= 0 && imag(z) >= 0 {
			return cmplxCarlsonRJRotated(x, y, z, p, relTol)
		}
		return 0, false
	}
	args := [3]complex128{x, y, z}
	singular := [3]bool{}
	cuts := []float64{0}
	for i, w := range args {
		if imag(w) == 0 && real(w) < 0 {
			singular[i] = true
			cuts = append(cuts, -real(w))
		}
	}
	sort.Float64s(cuts)
	for i := 1; i < len(cuts); i++ {
		if cuts[i]-cuts[i-1] <= 1e-12*cuts[i] {
			return 0, false // two singular points at one place: 1/|t - t_k|, not integrable
		}
	}
	root := func(w, t complex128) complex128 { return cmplx.Sqrt(cmplxPlusZeroImag(t + w)) }
	// The integrand times jac at t, with the root of the argument that vanishes at the end `at` of the piece
	// given as `vanishing` (u or i*u for the substitution of the piece); every other root is formed directly.
	piece := func(t complex128, at float64, vanishing, jac complex128) complex128 {
		den := t + p
		for i, w := range args {
			if singular[i] && -real(w) == at {
				den *= vanishing
				continue
			}
			den *= root(w, t)
		}
		return jac / den
	}
	var total complex128
	for i := 0; i+1 < len(cuts); i++ {
		a, b := cuts[i], cuts[i+1]
		half := math.Sqrt((b - a) / 2)
		// [a, (a+b)/2]: t = a + u^2, dt = 2u du, and t + w = u^2 for the argument with -w = a.
		left, ok := adaptiveGauss16(func(u float64) complex128 {
			return piece(complex(a+u*u, 0), a, complex(u, 0), complex(2*u, 0))
		}, 0, half, relTol)
		if !ok {
			return 0, false
		}
		// [(a+b)/2, b]: t = b - u^2, dt = -2u du over the reversed range, and t + w = -u^2 for -w = b,
		// whose root (arg +pi) is i*u.
		right, ok := adaptiveGauss16(func(u float64) complex128 {
			return piece(complex(b-u*u, 0), b, complex(0, u), complex(2*u, 0))
		}, 0, half, relTol)
		if !ok {
			return 0, false
		}
		total += left + right
	}
	c := cuts[len(cuts)-1]
	tail, ok := adaptiveGauss16(func(v float64) complex128 {
		oneMinus := 1 - v
		u := v / oneMinus
		return piece(complex(c+u*u, 0), c, complex(u, 0), complex(2*u/(oneMinus*oneMinus), 0))
	}, 0, 1, relTol)
	if !ok || !carlsonUsable(total+tail) {
		return 0, false
	}
	return 1.5 * (total + tail), true
}

// cmplxCarlsonRJRotated is R_J(x, y, z, p) for x, y, z, p in the closed upper half-plane, a real value read as
// its limit from above (w + i0). Every singular point t = -w of the integrand of NIST 19.16.2 then lies in the
// closed LOWER half-plane, and the path [0, inf), which passes above those on the positive real axis, may be
// turned to the positive imaginary axis t = i s: the quarter-plane between the two holds no singular point,
// and the integrand is O(|t|^(-5/2)), so the arc at infinity contributes nothing (Cauchy). Along t = i s every
// t + w stays in the closed upper half-plane, so the principal roots are continuous on the new path and agree
// at s = 0 with the w + i0 reading; t + p does not vanish for p != 0. s = u^2 removes the 1/sqrt peak of a
// small argument and u = v/(1-v) maps [0, inf) to [0, 1).
func cmplxCarlsonRJRotated(x, y, z, p complex128, relTol float64) (complex128, bool) {
	if p == 0 || imag(p) < 0 || imag(x) < 0 || imag(y) < 0 || imag(z) < 0 ||
		(x == 0 && y == 0) || (y == 0 && z == 0) || (x == 0 && z == 0) {
		return 0, false
	}
	integrand := func(v float64) complex128 {
		oneMinus := 1 - v
		u := v / oneMinus
		t := complex(0, u*u)
		den := (t + p) * cmplx.Sqrt(t+x) * cmplx.Sqrt(t+y) * cmplx.Sqrt(t+z)
		return complex(0, 2*u/(oneMinus*oneMinus)) / den
	}
	val, ok := adaptiveGauss16(integrand, 0, 1, relTol)
	if !ok || !carlsonUsable(val) {
		return 0, false
	}
	return 1.5 * val, true
}

// cmplxCarlsonRJChecked is R_J by duplication (cmplxCarlsonRJ), cross-checked against the defining
// integral. The duplication step R_C(alpha, beta) with beta = p (p + lambda)^2 is a principal-branch
// function, and beta can wind across its cut as p moves through the cut plane, so for such p the
// duplication value is on another sheet; there the defining integral is used.
func cmplxCarlsonRJChecked(x, y, z, p complex128) (complex128, bool) {
	quad, quadOK := cmplxCarlsonRJQuadrature(x, y, z, p, 1e-9)
	dup, dupOK := cmplxCarlsonRJ(x, y, z, p)
	if dupOK && quadOK && cmplx.Abs(dup-quad) <= 1e-6*cmplx.Abs(quad) {
		return dup, true
	}
	if quadOK {
		if refined, ok := cmplxCarlsonRJQuadrature(x, y, z, p, 1e-13); ok {
			return refined, true
		}
		return quad, true
	}
	return 0, false
}

// ellipticSnapToZero is the size of cos(p)^2 below which it is rounding noise around 0 (|cos| < 1e-15), and
// ellipticCutBand the relative distance from the negative real axis within which c^2 is declined.
const (
	ellipticSnapToZero = 1e-30
	ellipticCutBand    = 1e-12
)

// ellipticFPiOnStrip evaluates F(p | m) (withPi false) or Pi(n; p | m) for |Re p| <= pi/2.
func ellipticFPiOnStrip(p, n complex128, m complex128, withPi bool) (complex128, bool) {
	s, c := cmplx.Sin(p), cmplx.Cos(p)
	x := cmplxPlusZeroImag(c * c)
	if cmplx.Abs(x) < ellipticSnapToZero {
		x = 0 // cos(pi/2) = 6e-17 in floating point: the complete integral is the case x = 0
	}
	if real(x) < 0 && math.Abs(imag(x)) <= ellipticCutBand*math.Abs(real(x)) {
		return 0, false // Re p = +-pi/2 off the real axis: c^2 is on, or within rounding of, Carlson's cut
	}
	if m == 1 {
		if withPi || real(x) == 0 && imag(x) == 0 {
			return 0, false
		}
		return cmplxAtanh(s), true
	}
	d := cmplxPlusZeroImag(1 - m*s*s)
	if ellipticOnUndecidedCut(d, m) {
		return 0, false
	}
	rf, ok := cmplxCarlsonRF(x, d, 1)
	if !ok {
		return 0, false
	}
	if !withPi {
		return s * rf, true
	}
	q := cmplxPlusZeroImag(1 - n*s*s)
	if imag(q) == 0 && real(q) <= 0 {
		return 0, false
	}
	rj, ok := cmplxCarlsonRJChecked(x, d, 1, q)
	if !ok {
		return 0, false
	}
	return s*rf + n/3*s*s*s*rj, true
}

// cmplxEllipticFPi returns F(phi | m) or Pi(n; phi | m) for complex phi and real m, n on the branch
// described at the top of this file; ok is false where the evaluator declines.
func cmplxEllipticFPi(phi, n complex128, m float64, withPi bool) (complex128, bool) {
	return cmplxEllipticFPiComplexM(phi, n, complex(m, 0), withPi)
}

// ellipticOnUndecidedCut reports D on, or within rounding of, the closed negative real axis where no convention
// decides the side: for a non-real m the discontinuity of the file comment, and for a real m a D whose imaginary
// part is rounding noise. A real m with D exactly real keeps its convention.
func ellipticOnUndecidedCut(d, m complex128) bool {
	return (imag(m) != 0 || imag(d) != 0) && real(d) <= 0 && math.Abs(imag(d)) <= ellipticCutBand*math.Abs(real(d))
}

// ellipticRadicand is D = 1 - m*sin(phi)^2, whose principal root is the derivative of the integrals. It is computed at
// the angle in the strip, as the value is: at phi = i*y - pi the rounding error of sin(phi) would choose the sign of the
// root of a negative D (Ferratica-uvrv3).
func ellipticRadicand(phi, m complex128) complex128 {
	s := cmplx.Sin(phi - complex(math.Ceil(real(phi)/math.Pi-0.5)*math.Pi, 0))
	return cmplxPlusZeroImag(1 - m*s*s)
}

// cmplxEllipticFPiComplexM is cmplxEllipticFPi for a complex parameter m; see the file comment.
func cmplxEllipticFPiComplexM(phi, n, m complex128, withPi bool) (complex128, bool) {
	if cmplx.IsNaN(phi) || cmplx.IsInf(phi) || cmplx.IsNaN(m) || cmplx.IsInf(m) || cmplx.IsNaN(n) || cmplx.IsInf(n) {
		return 0, false
	}
	periods := math.Ceil(real(phi)/math.Pi - 0.5)
	val, ok := ellipticFPiOnStrip(phi-complex(periods*math.Pi, 0), n, m, withPi)
	if !ok {
		return 0, false
	}
	if periods != 0 {
		complete, ok := ellipticFPiOnStrip(complex(math.Pi/2, 0), n, m, withPi)
		if !ok && withPi {
			complete, ok = ellipticCompletePiPrincipalValue(n, m)
		}
		if !ok {
			return 0, false
		}
		val += complex(2*periods, 0) * complete
	}
	if !carlsonUsable(val) {
		return 0, false
	}
	return val, true
}

// ellipticCompletePiPrincipalValue returns the Cauchy principal value of the complete integral Pi(n | m)
// for real n > 1 and real m != 1, in this file's convention (+i sqrt|D| where D < 0): the quasi-period of
// Pi(n; phi | m) from one strip to the next when the integrand has its poles sin(t)^2 = 1/n on the real
// path. The pole is simple, so the period is finite; it differs from the period along a path indented
// around the pole by an imaginary constant, which no derivative sees. n = 1 (a double pole), n = m (the
// pole on the branch point of the root), non-real n or m, and m = 1 stay declined.
func ellipticCompletePiPrincipalValue(n, m complex128) (complex128, bool) {
	if imag(n) != 0 || imag(m) != 0 || real(n) <= 1 {
		return 0, false
	}
	return ellipticCompletePiReal(real(n), real(m))
}

// ellipticCompletePiBelowOne is the complete Pi(n | m) for real n != 1 and real m < 1, the principal value
// of NIST 19.6.5 when n > 1: Pi(alpha^2, k) = K(k) - Pi(k^2/alpha^2, k).
func ellipticCompletePiBelowOne(n, m float64) (complex128, bool) {
	if n == 1 || m >= 1 {
		return 0, false
	}
	half := complex(math.Pi/2, 0)
	if n < 1 {
		return ellipticFPiOnStrip(half, complex(n, 0), complex(m, 0), true)
	}
	k, ok := ellipticFPiOnStrip(half, 0, complex(m, 0), false)
	if !ok {
		return 0, false
	}
	pi, ok := ellipticFPiOnStrip(half, complex(m/n, 0), complex(m, 0), true)
	if !ok {
		return 0, false
	}
	return k - pi, true
}

// ellipticCompletePiReal is the complete Pi(n | m) for real n != 1 and real m != 1, a principal value
// where n > 1. For m > 1 the path splits at t1 = arcsin(1/sqrt m), where D = 1 - m sin(t)^2 changes sign:
//
//	on [0, t1], sqrt(m) sin t = sin(beta) (the reciprocal-modulus change of NIST 19.7.4) gives
//	    Pi(n/m | 1/m)/sqrt(m);
//	on [t1, pi/2], where the root is +i sqrt|D|, cos t = kappa sin(theta) with kappa^2 = 1 - 1/m gives
//	    (i/(sqrt(m) (n - 1))) Pi(nu | kappa^2),   nu = n (m - 1)/(m (n - 1)).
//
// Both pieces have a parameter below 1, and the pole lies in the first when n > m and in the second when
// n < m (then nu > 1), where 19.6.5 gives the principal value.
func ellipticCompletePiReal(n, m float64) (complex128, bool) {
	if m < 1 {
		return ellipticCompletePiBelowOne(n, m)
	}
	if m == 1 || n == 1 || n == m {
		return 0, false
	}
	first, ok := ellipticCompletePiBelowOne(n/m, 1/m)
	if !ok {
		return 0, false
	}
	second, ok := ellipticCompletePiBelowOne(n*(m-1)/(m*(n-1)), 1-1/m)
	if !ok {
		return 0, false
	}
	return (first + complex(0, 1/(n-1))*second) / complex(math.Sqrt(m), 0), true
}

// cdEvalEllipticF evaluates elliptic_f(phi, m): D_phi F = 1/sqrt(1 - m sin(phi)^2), principal root.
func cdEvalEllipticF(n *ast.CallExpr, variable string, env map[string]complex128) (cdual, error) {
	m, err := cdConstantEllipticParameter(n.Args[1], variable, env)
	if err != nil {
		return cdual{}, err
	}
	phi, err := cdEval(n.Args[0], variable, env)
	if err != nil {
		return cdual{}, err
	}
	val, ok := cmplxEllipticFPiComplexM(phi.v, 0, m, false)
	if !ok {
		return cdual{}, cdUndefined{"elliptic_f outside the evaluator's range"}
	}
	root := cmplx.Sqrt(ellipticRadicand(phi.v, m))
	if root == 0 {
		return cdual{}, cdUndefined{"elliptic_f at a branch point of its integrand"}
	}
	return cdual{val, phi.d / root}, nil
}

// cdEvalEllipticPi evaluates elliptic_pi(n, phi, m): D_phi Pi = 1/((1 - n sin(phi)^2) sqrt(D)).
func cdEvalEllipticPi(call *ast.CallExpr, variable string, env map[string]complex128) (cdual, error) {
	n, err := cdConstantComplex(call.Args[0], variable, env)
	if err != nil {
		return cdual{}, err
	}
	m, err := cdConstantEllipticParameter(call.Args[2], variable, env)
	if err != nil {
		return cdual{}, err
	}
	phi, err := cdEval(call.Args[1], variable, env)
	if err != nil {
		return cdual{}, err
	}
	val, ok := cmplxEllipticFPiComplexM(phi.v, n, m, true)
	if !ok {
		return cdual{}, cdUndefined{"elliptic_pi outside the evaluator's range"}
	}
	s := cmplx.Sin(phi.v)
	root := cmplx.Sqrt(ellipticRadicand(phi.v, m))
	q := 1 - n*s*s
	if root == 0 || q == 0 {
		return cdual{}, cdUndefined{"elliptic_pi at a pole of its integrand"}
	}
	return cdual{val, phi.d / (q * root)}, nil
}

// cdConstantEllipticParameter evaluates the parameter m of an elliptic integral, which must be a constant.
// An imaginary part within rounding of 0 is dropped, as cdConstantRealOrder accepted it, so that a real m
// keeps the real-parameter conventions exactly.
func cdConstantEllipticParameter(e ast.Expr, variable string, env map[string]complex128) (complex128, error) {
	m, err := cdEval(e, variable, env)
	if err != nil {
		return 0, err
	}
	if m.d != 0 {
		return 0, cdUndefined{"elliptic parameter is not a constant"}
	}
	if math.Abs(imag(m.v)) <= 1e-15 {
		return complex(real(m.v), 0), nil
	}
	return m.v, nil
}
