package polynomial

// Complex values of the special functions RUBI chapter 8 integrates and of the reciprocal inverse
// hyperbolic functions, for the branch-aware complex-AD check (cdEval). Only values and derivatives
// are computed here; which integrals these functions express is decided elsewhere.
//
// Sources: NIST Handbook of Mathematical Functions (CAS New Math Sources/Advanced special-function
// universe/NIST/), chapters 4 (4.13 Lambert W, 4.37 inverse hyperbolic), 5 (gamma, polygamma), 6 and 8
// (exponential integrals, incomplete gamma), 25 (Hurwitz zeta).

import (
	"math"
	"math/cmplx"
)

// cmplxExpIntE1Series is E_1(z) = -gamma - ln z - sum_{k>=1} (-z)^k/(k*k!) (NIST 6.6.2), principal
// log, cut on the negative real axis.
func cmplxExpIntE1Series(z complex128) (complex128, bool) {
	if abs := cmplx.Abs(z); abs > cmplxEiMaxAbs || abs < 1e-13 {
		return 0, false
	}
	sum := complex(0, 0)
	term := complex(1, 0)
	for k := 1; k < 400; k++ {
		term *= -z / complex(float64(k), 0)
		add := term / complex(float64(k), 0)
		sum += add
		if cmplx.Abs(add) < 1e-18*(1+cmplx.Abs(sum)) {
			break
		}
	}
	v := -complex(eulerGammaDigits, 0) - cmplx.Log(z) - sum
	if cmplx.IsNaN(v) || cmplx.IsInf(v) {
		return 0, false
	}
	return v, true
}

// cmplxExpIntE1 is E_1(z): the series, or for Re z large the continued fraction of Gamma(0, z), which
// does not cancel (NIST 8.9.2 with E_1(z) = Gamma(0, z), 8.19.1).
func cmplxExpIntE1(z complex128) (complex128, bool) {
	if real(z) > cmplxGammaCFThreshold {
		return cmplxGammaCF(0, z)
	}
	return cmplxExpIntE1Series(z)
}

// cmplxExpIntE is the generalized exponential integral E_n(z) for an integer n, from E_1 by the
// recurrence n*E_{n+1}(z) = exp(-z) - z*E_n(z) (NIST 8.19.12) in both directions, E_0(z) = exp(-z)/z
// (8.19.5). For n > |z| the forward recurrence damps errors, and every n this file sees is small.
func cmplxExpIntE(n int, z complex128) (complex128, bool) {
	if cmplx.Abs(z) < 1e-13 || n > cmplxMaxShift || n < -cmplxMaxShift {
		return 0, false
	}
	if n <= 0 {
		v := cmplx.Exp(-z) / z // E_0
		for k := -1; k >= n; k-- {
			v = (cmplx.Exp(-z) - complex(float64(k), 0)*v) / z
		}
		return v, !cmplx.IsNaN(v) && !cmplx.IsInf(v)
	}
	v, ok := cmplxExpIntE1(z)
	if !ok {
		return 0, false
	}
	for k := 1; k < n; k++ {
		v = (cmplx.Exp(-z) - z*v) / complex(float64(k), 0)
	}
	return v, !cmplx.IsNaN(v) && !cmplx.IsInf(v)
}

// cmplxGammaUpperAnyOrder is Gamma(s, z) for every real s the Gamma function can reach, the
// nonpositive integers included: Gamma(0, z) = E_1(z) (NIST 8.19.1) and
// Gamma(s, z) = (Gamma(s+1, z) - z^s*exp(-z))/s (8.8.2).
func cmplxGammaUpperAnyOrder(s float64, z complex128) (complex128, bool) {
	if math.IsNaN(s) || math.IsInf(s, 0) || math.Abs(s) > 170 {
		return 0, false
	}
	abs := cmplx.Abs(z)
	// Past |z| = cmplxGammaUpperMaxAbs only the continued fraction of NIST 8.9.2 is used, which is accurate for
	// Re z above cmplxGammaCFThreshold (and checks its own convergence).
	farCF := abs <= cmplxGammaFarMaxAbs
	if (abs > cmplxGammaUpperMaxAbs && !farCF) || abs < 1e-13 {
		return 0, false
	}
	if s > 0 || math.Abs(s-math.Round(s)) > 1e-12 {
		if real(z) > cmplxGammaCFThreshold || abs > cmplxGammaUpperMaxAbs {
			return cmplxGammaCF(s, z)
		}
		return complex(math.Gamma(s), 0) - cmplxGammaSeriesLower(s, z), true
	}
	var v complex128
	var ok bool
	if abs > cmplxGammaUpperMaxAbs {
		v, ok = cmplxGammaCF(0, z)
	} else {
		v, ok = cmplxExpIntE1(z)
	}
	if !ok {
		return 0, false
	}
	for k := -1; k >= int(math.Round(s)); k-- {
		sk := complex(float64(k), 0)
		v = (v - cmplx.Pow(z, sk)*cmplx.Exp(-z)) / sk
	}
	return v, !cmplx.IsNaN(v) && !cmplx.IsInf(v)
}

// bernoulliEvenDigits are B_2, B_4, ..., B_20 (NIST table 24.2.1).
var bernoulliEvenDigits = []float64{
	1.0 / 6, -1.0 / 30, 1.0 / 42, -1.0 / 30, 5.0 / 66, -691.0 / 2730, 7.0 / 6, -3617.0 / 510,
	43867.0 / 798, -174611.0 / 330,
}

// cmplxShiftRealPart is how far Re z is pushed up by the recurrences before an asymptotic series is
// summed. At Re z >= 16 the terms through B_20 are below 1e-17.
const cmplxShiftRealPart = 16.0

// cmplxOnGammaPole reports z at a nonpositive integer, a pole of Gamma and of every psi^(n).
func cmplxOnGammaPole(z complex128) bool {
	return real(z) <= 0 && math.Abs(imag(z)) < 1e-13 && math.Abs(real(z)-math.Round(real(z))) < 1e-13
}

// cmplxMaxShift bounds the steps the recurrences take to reach cmplxShiftRealPart. A larger shift is out of
// the evaluator's range: at Re z <= -2^53, z+1 is z and the recurrence would not end.
const cmplxMaxShift = 4096

// cmplxShiftable reports z finite and within cmplxMaxShift of cmplxShiftRealPart.
func cmplxShiftable(z complex128) bool {
	return !cmplx.IsNaN(z) && !cmplx.IsInf(z) && real(z) > cmplxShiftRealPart-cmplxMaxShift
}

// cmplxLogGamma is the analytic logarithm of the gamma function, lnGamma(z) (Mathematica's LogGamma,
// RUBI's lnGAMMA): analytic on the plane cut along the nonpositive reals. Stirling's series (NIST
// 5.11.1) above cmplxShiftRealPart, moved there by lnGamma(z) = lnGamma(z+1) - ln z with principal
// logarithms, which is the analytic continuation off the cut.
func cmplxLogGamma(z complex128) (complex128, bool) {
	if cmplxOnGammaPole(z) || !cmplxShiftable(z) {
		return 0, false
	}
	shift := complex(0, 0)
	for real(z) < cmplxShiftRealPart {
		shift += cmplx.Log(z)
		z++
	}
	inv := 1 / z
	inv2 := inv * inv
	sum := complex(0, 0)
	power := inv
	for j, b := range bernoulliEvenDigits {
		k := float64(2 * (j + 1))
		sum += complex(b/(k*(k-1)), 0) * power
		power *= inv2
	}
	v := (z-0.5)*cmplx.Log(z) - z + complex(0.5*math.Log(2*math.Pi), 0) + sum - shift
	return v, !cmplx.IsNaN(v) && !cmplx.IsInf(v)
}

// cmplxPolyGammaLostDigits is the ratio of the largest term of the recurrence to the value beyond which
// cmplxPolyGamma declines: at a negative half-integer and even n the terms cancel in pairs near 2^n * n!, and
// fewer than eight digits would be left (none at psi(30, -7/2)).
const cmplxPolyGammaLostDigits = 1e8

// cmplxPolyGamma is psi^(n)(z) for n >= 0 (digamma at n = 0). The recurrence
// psi^(n)(z+1) = psi^(n)(z) + (-1)^n n! z^(-n-1) (NIST 5.15.5) moves z above cmplxShiftRealPart, where
// the asymptotic series 5.11.2 (n = 0) and 5.15.8 (n >= 1) are summed.
func cmplxPolyGamma(n int, z complex128) (complex128, bool) {
	if n < 0 || n > 30 || cmplxOnGammaPole(z) || !cmplxShiftable(z) {
		return 0, false
	}
	fact := math.Gamma(float64(n) + 1)
	sign := 1.0
	if n%2 == 1 {
		sign = -1
	}
	shift, largest := complex(0, 0), 0.0
	for real(z) < cmplxShiftRealPart {
		term := complex(sign*fact, 0) * cmplx.Pow(z, complex(float64(-n-1), 0))
		largest = math.Max(largest, cmplx.Abs(term))
		shift += term
		z++
	}
	var v complex128
	if n == 0 {
		v = cmplx.Log(z) - 1/(2*z)
		for j, b := range bernoulliEvenDigits {
			k := 2 * (j + 1)
			v -= complex(b/float64(k), 0) * cmplx.Pow(z, complex(float64(-k), 0))
		}
	} else {
		// psi^(n)(z) ~ (-1)^(n+1) [ (n-1)!/z^n + n!/(2 z^(n+1)) + sum_k B_2k (2k+n-1)!/((2k)! z^(2k+n)) ]
		sum := complex(math.Gamma(float64(n)), 0)*cmplx.Pow(z, complex(float64(-n), 0)) +
			complex(fact/2, 0)*cmplx.Pow(z, complex(float64(-n-1), 0))
		for j, b := range bernoulliEvenDigits {
			k := 2 * (j + 1)
			ratio := math.Exp(lgammaOf(float64(k+n)) - lgammaOf(float64(k+1)))
			sum += complex(b*ratio, 0) * cmplx.Pow(z, complex(float64(-k-n), 0))
		}
		v = complex(-sign, 0) * sum
	}
	v -= shift
	if largest > cmplxPolyGammaLostDigits*cmplx.Abs(v) {
		return 0, false
	}
	return v, !cmplx.IsNaN(v) && !cmplx.IsInf(v)
}

func lgammaOf(x float64) float64 {
	v, _ := math.Lgamma(x)
	return v
}

// cmplxTanhSinh01 integrates g over (0, 1) by the double-exponential rule, which keeps working
// precision at a logarithmic endpoint singularity.
func cmplxTanhSinh01(g func(t float64) (complex128, bool)) (complex128, bool) {
	const h = 1.0 / 16
	sum := complex(0, 0)
	for k := -96; k <= 96; k++ {
		s := h * float64(k)
		u := math.Pi / 2 * math.Sinh(s)
		t := 1 / (1 + math.Exp(-2*u))
		if t <= 1e-300 || t >= 1 {
			continue
		}
		c := math.Cosh(u)
		w := math.Pi / 2 * math.Cosh(s) / (2 * c * c)
		if w == 0 || math.IsNaN(w) {
			continue
		}
		v, ok := g(t)
		if !ok {
			return 0, false
		}
		sum += complex(w, 0) * v
	}
	return complex(h, 0) * sum, true
}

// cmplxPolyGammaNegative is the iterated primitive of lnGamma for n <= -2 with zero constants at the
// origin, psi^(-m)(z) = 1/(m-2)! * integral_0^z (z-w)^(m-2) lnGamma(w) dw, m = -n (Cauchy's formula for
// repeated integration). D psi^(n)(z) = psi^(n+1)(z) holds by construction. lnGamma is analytic off the cut
// (-inf, 0], so every path in the cut plane gives the same value: the ray from 0 to z for Re z >= 0, and otherwise
// the segments from 0 to p = +-i*|z| and from p to z, on the side of z. The ray would pass close to the poles
// -1, -2, ... when z is near the axis, and the quadrature loses its digits there (Ferratica-2j83o); of the
// two segments only the end z can be near a pole, where the double-exponential rule keeps its precision.
func cmplxPolyGammaNegative(n int, z complex128) (complex128, bool) {
	if n > -2 || n < -20 || cmplx.Abs(z) < 1e-13 {
		return 0, false
	}
	if real(z) <= 0 && math.Abs(imag(z)) < 1e-13 {
		return 0, false
	}
	m := -n
	corner := z
	if real(z) < 0 {
		corner = complex(0, math.Copysign(cmplx.Abs(z), imag(z)))
	}
	logCorner := cmplx.Log(corner)
	power := complex(float64(m-2), 0)
	v, ok := cmplxTanhSinh01(func(t float64) (complex128, bool) {
		// lnGamma(w) = lnGamma(1+w) - ln w with ln(t*p) = ln t + ln p on the ray, so a tiny w near the
		// pole at 0 loses nothing.
		w := complex(t, 0) * corner
		lg, ok := cmplxLogGamma(1 + w)
		if !ok {
			return 0, false
		}
		return cmplx.Pow(z-w, power) * (lg - complex(math.Log(t), 0) - logCorner), true
	})
	if !ok {
		return 0, false
	}
	v *= corner
	if corner != z {
		rest, ok := cmplxTanhSinh01(func(t float64) (complex128, bool) {
			lg, ok := cmplxLogGamma(corner + complex(t, 0)*(z-corner))
			return cmplx.Pow(complex(1-t, 0)*(z-corner), power) * lg, ok
		})
		if !ok {
			return 0, false
		}
		v += rest * (z - corner)
	}
	v *= complex(1/math.Gamma(float64(m-1)), 0)
	return v, !cmplx.IsNaN(v) && !cmplx.IsInf(v)
}

// cmplxPolyGammaAnyOrder is psi^(n)(z) for every integer n: psi^(-1) = lnGamma, and the iterated
// primitives below it.
func cmplxPolyGammaAnyOrder(n int, z complex128) (complex128, bool) {
	switch {
	case n >= 0:
		return cmplxPolyGamma(n, z)
	case n == -1:
		return cmplxLogGamma(z)
	default:
		return cmplxPolyGammaNegative(n, z)
	}
}

// cmplxGammaFunction is Gamma(z) = exp(lnGamma(z)).
func cmplxGammaFunction(z complex128) (complex128, bool) {
	lg, ok := cmplxLogGamma(z)
	if !ok {
		return 0, false
	}
	v := cmplx.Exp(lg)
	return v, !cmplx.IsNaN(v) && !cmplx.IsInf(v)
}

// cmplxHurwitzZeta is zeta(s, z) by Euler-Maclaurin summation (NIST 25.11.5 with the Bernoulli tail),
// principal powers of z+k. d/dz zeta(s, z) = -s*zeta(s+1, z) (25.11.17) holds term by term. s = 1 is
// the pole, and z on a pole of the sum is out of range.
func cmplxHurwitzZeta(s, z complex128) (complex128, bool) {
	if cmplx.Abs(s-1) < 1e-13 || !cmplxShiftable(z) {
		return 0, false
	}
	sum := complex(0, 0)
	for real(z) < cmplxShiftRealPart {
		if cmplx.Abs(z) < 1e-13 {
			return 0, false
		}
		sum += cmplx.Pow(z, -s)
		z++
	}
	sum += cmplx.Pow(z, 1-s)/(s-1) + cmplx.Pow(z, -s)/2
	rising := s
	power := cmplx.Pow(z, -s-1)
	fact := 2.0
	inv2 := 1 / (z * z)
	for j, b := range bernoulliEvenDigits {
		k := float64(2 * (j + 1))
		sum += complex(b/fact, 0) * rising * power
		rising *= (s + complex(k-1, 0)) * (s + complex(k, 0))
		fact *= (k + 1) * (k + 2)
		power *= inv2
	}
	return sum, !cmplx.IsNaN(sum) && !cmplx.IsInf(sum)
}

// cmplxLambertW is the principal branch W_0(z) (NIST 4.13.1), cut along (-inf, -1/e], by Halley's
// iteration on w*exp(w) = z. The start is the branch-point series near -1/e (4.13.6) or log(1+z), and
// the limit is checked to lie in the region of W_0: Im w in (-pi, pi) and Re w > -Im w * cot(Im w)
// (4.13, the curve bounding the principal branch).
func cmplxLambertW(z complex128) (complex128, bool) {
	if z == 0 {
		return 0, true
	}
	var w complex128
	branch := cmplx.Sqrt(2 * (math.E*z + 1))
	switch {
	case cmplx.Abs(math.E*z+1) < 0.3:
		w = -1 + branch - branch*branch/3
	case cmplx.Abs(z) > 3:
		l := cmplx.Log(z)
		w = l - cmplx.Log(l)
	default:
		w = cmplx.Log(1 + z)
	}
	for i := 0; i < 80; i++ {
		e := cmplx.Exp(w)
		f := w*e - z
		den := e*(w+1) - (w+2)*f/(2*w+2)
		if cmplx.Abs(den) < 1e-300 {
			return 0, false
		}
		step := f / den
		w -= step
		if cmplx.Abs(step) <= 1e-16*(1+cmplx.Abs(w)) {
			if cmplx.IsNaN(w) || cmplx.IsInf(w) {
				return 0, false
			}
			y := imag(w)
			if math.Abs(y) >= math.Pi {
				return 0, false
			}
			if math.Abs(y) > 1e-12 && real(w) <= -y/math.Tan(y) {
				return 0, false
			}
			return w, true
		}
	}
	return 0, false
}

// cmplxReciprocalInverseHyperbolic evaluates asech and acsch through the principal branches
// arcsech z = arccosh(1/z), arccsch z = arcsinh(1/z) (NIST 4.37.7, 4.37.8), on the counter-clockwise
// branch of the base function when 1/z lies on its cut (cmplxInverseFunction, Ferratica-bmhw9).
// The derivative comes from the value, -1/(z tanh v) and -tanh(v)/z, so the pair is one branch; off the
// cuts it is the radicals sqrt(w-1)*sqrt(w+1) of arccosh, which merged into sqrt(w^2-1) are off by a sign
// on the left half plane.
func cmplxReciprocalInverseHyperbolic(name string, u cdual) (cdual, error) {
	if cmplx.Abs(u.v) < 1e-13 {
		return cdual{}, cdUndefined{"reciprocal inverse hyperbolic at zero"}
	}
	w := cmplxReciprocalExact(u.v)
	if name == "asech" || name == "arcsech" || name == "arsech" {
		r := cmplx.Sqrt(w-1) * cmplx.Sqrt(w+1)
		if cmplx.Abs(r) < 1e-13 {
			return cdual{}, cdUndefined{"arcsech at a branch point"}
		}
		return cdInverseDual("asech", u), nil
	}
	r := cmplx.Sqrt(1 + w*w)
	if cmplx.Abs(r) < 1e-13 {
		return cdual{}, cdUndefined{"arccsch at a branch point"}
	}
	return cdInverseDual("acsch", u), nil
}

// cmplxGammaFarMaxAbs bounds |z| for the continued-fraction evaluation of Gamma(s, z) beyond cmplxGammaUpperMaxAbs.
const cmplxGammaFarMaxAbs = 600.0
