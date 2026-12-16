package polynomial

// Principal-branch complex evaluators for erf, erfc, erfi, the Fresnel integrals C and S, and the
// Gauss hypergeometric function 2F1. These feed cdEval (complex_ad_verifier.go) so that answers
// containing these functions can be checked region-by-region by complex automatic differentiation
// instead of having every sample excluded. Ferratica-g1ha, part A.
//
// Source: DLMF, https://dlmf.nist.gov (primary, NIST). Specific citations are given at each
// function below. Formulas are re-derived from the defining integrals/series rather than merely
// copied, per CLAUDE.md; the derivations are recorded in comments next to the code that uses them.

import (
	"math"
	"math/big"
	"math/cmplx"
)

// ---------------------------------------------------------------------------------------------
// Complex arithmetic on pairs of big.Float, used only for the erf/Fresnel power series, where the
// terms peak near e^{|z|^2} (erf) or e^{(pi/2)|z|^2} (Fresnel) in magnitude before decaying, so a
// plain complex128 (53-bit) accumulator loses the answer to cancellation once |z| is more than a
// couple of units. math/big has no native complex type, so a real/imaginary pair of big.Float is
// carried by hand through the four arithmetic operations the series recurrences need (add,
// subtract, multiply by another complex value, and scale by a real big.Float).
// ---------------------------------------------------------------------------------------------

type cbig struct{ re, im *big.Float }

func newCbig(prec uint) cbig {
	return cbig{re: new(big.Float).SetPrec(prec), im: new(big.Float).SetPrec(prec)}
}

func cbigFromComplex(z complex128, prec uint) cbig {
	c := newCbig(prec)
	c.re.SetFloat64(real(z))
	c.im.SetFloat64(imag(z))
	return c
}

func (c cbig) toComplex128() complex128 {
	re, _ := c.re.Float64()
	im, _ := c.im.Float64()
	return complex(re, im)
}

func cbigAdd(a, b cbig, prec uint) cbig {
	c := newCbig(prec)
	c.re.Add(a.re, b.re)
	c.im.Add(a.im, b.im)
	return c
}

func cbigMul(a, b cbig, prec uint) cbig {
	// (a.re + i*a.im)(b.re + i*b.im) = (a.re*b.re - a.im*b.im) + i*(a.re*b.im + a.im*b.re)
	t1 := new(big.Float).SetPrec(prec).Mul(a.re, b.re)
	t2 := new(big.Float).SetPrec(prec).Mul(a.im, b.im)
	t3 := new(big.Float).SetPrec(prec).Mul(a.re, b.im)
	t4 := new(big.Float).SetPrec(prec).Mul(a.im, b.re)
	c := newCbig(prec)
	c.re.Sub(t1, t2)
	c.im.Add(t3, t4)
	return c
}

// cbigScaleReal multiplies a complex big value by a real big.Float scalar.
func cbigScaleReal(a cbig, s *big.Float, prec uint) cbig {
	c := newCbig(prec)
	c.re.Mul(a.re, s)
	c.im.Mul(a.im, s)
	return c
}

func cbigAbs(a cbig, prec uint) *big.Float {
	t1 := new(big.Float).SetPrec(prec).Mul(a.re, a.re)
	t2 := new(big.Float).SetPrec(prec).Mul(a.im, a.im)
	s := new(big.Float).SetPrec(prec).Add(t1, t2)
	return new(big.Float).SetPrec(prec).Sqrt(s)
}

func ratioBig(num, den int64, prec uint) *big.Float {
	n := new(big.Float).SetPrec(prec).SetInt64(num)
	d := new(big.Float).SetPrec(prec).SetInt64(den)
	return new(big.Float).SetPrec(prec).Quo(n, d)
}

// pow2Big returns 2^exp as a big.Float at the given precision, exact for any exp >= 0.
func pow2Big(exp, prec uint) *big.Float {
	n := new(big.Int).Lsh(big.NewInt(1), exp)
	return new(big.Float).SetPrec(prec).SetInt(n)
}

// bigPi computes pi to prec bits using the Gauss-Legendre (Brent-Salamin) AGM algorithm, which
// converges quadratically: each iteration roughly doubles the number of correct bits. This is a
// numerical utility (computing the constant pi), not a DLMF-sourced formula, so it needs no DLMF
// citation; 16 iterations take the ~2-bit initial accuracy of the AGM seed past 2^16 correct bits,
// far more than the few hundred bits ever requested by cmplxErf/cmplxFresnelC/cmplxFresnelS below.
func bigPi(prec uint) *big.Float {
	wp := prec + 64
	one := new(big.Float).SetPrec(wp).SetInt64(1)
	two := new(big.Float).SetPrec(wp).SetInt64(2)
	four := new(big.Float).SetPrec(wp).SetInt64(4)

	a := new(big.Float).SetPrec(wp).Set(one)
	b := new(big.Float).SetPrec(wp).Sqrt(two)
	b.Quo(one, b)
	t := new(big.Float).SetPrec(wp).Quo(one, four)
	p := new(big.Float).SetPrec(wp).Set(one)

	for i := 0; i < 16; i++ {
		aNext := new(big.Float).SetPrec(wp).Add(a, b)
		aNext.Quo(aNext, two)
		prod := new(big.Float).SetPrec(wp).Mul(a, b)
		bNext := new(big.Float).SetPrec(wp).Sqrt(prod)
		diff := new(big.Float).SetPrec(wp).Sub(a, aNext)
		diff.Mul(diff, diff)
		diff.Mul(diff, p)
		t.Sub(t, diff)
		p.Mul(p, two)
		a, b = aNext, bNext
	}
	sum := new(big.Float).SetPrec(wp).Add(a, b)
	sum.Mul(sum, sum)
	denom := new(big.Float).SetPrec(wp).Mul(four, t)
	return new(big.Float).SetPrec(prec).Quo(sum, denom)
}

// ---------------------------------------------------------------------------------------------
// erf, erfc, erfi -- DLMF §7.2, eqs 7.2.1, 7.2.2; §7.6, eq 7.6.1.
// ---------------------------------------------------------------------------------------------

// cmplxErf evaluates erf(z) = (2/sqrt(pi)) * integral_0^z e^{-t^2} dt (DLMF 7.2.1) via the entire
// power series DLMF 7.6.1:
//
//	erf z = (2/sqrt(pi)) * sum_{n>=0} (-1)^n z^(2n+1) / (n! (2n+1))
//
// which is that integral definition expanded term by term (e^{-t^2} = sum (-1)^n t^(2n)/n!,
// integrated term by term). erf, erfc, C and S are entire (DLMF §7.2), so the series converges for
// every finite z; only the WORKING PRECISION needed to see that convergence in finite arithmetic
// grows with |z|, since the terms peak near e^{|z|^2} before they decay.
//
// term_0 = z. For n>=1,
//
//	term_n / term_{n-1} = (-1) * z^2 * (2n-1) / (n*(2n+1))
//
// (from n!/(n-1)! = n and (2n+1) vs (2n-1) in the two denominators), which lets each term be built
// from the last by one complex multiply and one real (rational) scale, rather than recomputing
// z^(2n+1) and n! from scratch every time.
//
// RANGE. The series is summed at 64 + 2|z|^2/ln 2 bits, enough for every finite z, but the value is returned
// as a complex128: |erf z| reaches e^(|z|^2)/(sqrt(pi)|z|) on the imaginary axis, which overflows float64 near
// |z| = 26.6. The evaluator therefore returns ok=false for |z| > cmplxErfMaxAbs = 26 (the result type's limit,
// not a limit of erf, which is entire; a caller reads it as "not evaluated"). The bound was 6 until the
// certificate of f^(a+b*x+c*x^2)*sinh(d+e*x)^3 needed erfi at |z| about 9 on one parameter set and could check
// neither the engine's answer nor RUBI's (Ferratica-hoebr).
const cmplxErfMaxAbs = 26

func cmplxErf(z complex128) (complex128, bool) {
	result, ok := cmplxErfBig(z)
	if !ok {
		return 0, false
	}
	return result.toComplex128(), true
}

// cmplxErfBig is erf(z) at the working precision of the series, before rounding to complex128.
func cmplxErfBig(z complex128) (cbig, bool) {
	if cmplx.Abs(z) > cmplxErfMaxAbs {
		return cbig{}, false
	}
	absZ2 := real(z)*real(z) + imag(z)*imag(z)
	prec := uint(64 + int(math.Ceil(2*absZ2/math.Ln2)))

	zc := cbigFromComplex(z, prec)
	z2 := cbigMul(zc, zc, prec)

	sum := newCbig(prec)
	term := zc // term_0 = z
	sum = cbigAdd(sum, term, prec)
	maxTerm := cbigAbs(term, prec)
	divisor := pow2Big(prec+8, prec)

	for n := int64(1); n < 1_000_000; n++ {
		coeff := ratioBig(-(2*n - 1), n*(2*n+1), prec) // -(2n-1)/(n(2n+1))
		term = cbigMul(term, cbigScaleReal(z2, coeff, prec), prec)
		sum = cbigAdd(sum, term, prec)

		at := cbigAbs(term, prec)
		if at.Cmp(maxTerm) > 0 {
			maxTerm = at
		}
		// Stop when a term is below 2^-(prec+8) times the running maximum term.
		threshold := new(big.Float).SetPrec(prec).Quo(maxTerm, divisor)
		if at.Cmp(threshold) < 0 {
			break
		}
	}

	prefactor := new(big.Float).SetPrec(prec).Quo(
		new(big.Float).SetPrec(prec).SetInt64(2),
		new(big.Float).SetPrec(prec).Sqrt(bigPi(prec)),
	)
	return cbigScaleReal(sum, prefactor, prec), true
}

// cmplxErfc(z) = 1 - erf(z) (DLMF 7.2.2), the difference taken at the series' working precision. Rounded to
// complex128 first, erf(z) is 1 to every bit once Re z exceeds about 6, and 1 - erf(z) kept no correct digit of
// erfc(z) ~ exp(-z^2)/(sqrt(pi)*z): the certificate of x^2*erfc(d*(a+b*log(c*x^n))) then failed at a relative
// error of 3e-5 (Ferratica-rz05c). The working precision exceeds the cancellation, about
// |z|^2/ln 2 bits, by 64 bits, so the difference is good to about 64 bits before rounding.
func cmplxErfc(z complex128) (complex128, bool) {
	e, ok := cmplxErfBig(z)
	if !ok {
		return 0, false
	}
	prec := e.re.Prec()
	one := cbig{re: new(big.Float).SetPrec(prec).SetInt64(1), im: new(big.Float).SetPrec(prec)}
	minusOne := new(big.Float).SetPrec(prec).SetInt64(-1)
	return cbigAdd(one, cbigScaleReal(e, minusOne, prec), prec).toComplex128(), true
}

// cmplxErfi(z) = -i*erf(i*z). DLMF does not name erfi; this is the standard "imaginary error
// function" obtained from the DLMF 7.2.1 definition erf z = (2/sqrt(pi)) integral_0^z e^{-t^2} dt
// by substituting t = i*s: erf(i z) = (2/sqrt(pi)) integral_0^z i*e^{s^2} ds = i * (2/sqrt(pi))
// integral_0^z e^{s^2} ds, so (2/sqrt(pi)) integral_0^z e^{s^2} ds = -i*erf(i z) =: erfi(z).
func cmplxErfi(z complex128) (complex128, bool) {
	e, ok := cmplxErf(complex(0, 1) * z)
	if !ok {
		return 0, false
	}
	return -complex(0, 1) * e, true
}

// erfDerivative = (2/sqrt(pi)) e^{-z^2}, from differentiating DLMF 7.2.1 under the integral sign.
func erfDerivative(z complex128) complex128 {
	return complex(2/math.Sqrt(math.Pi), 0) * cmplx.Exp(-z*z)
}

// erfiDerivative = (2/sqrt(pi)) e^{z^2} = -i * erf'(iz) * i = erf'(iz) with the two i's cancelling
// (chain rule on erfi(z) = -i erf(iz): d/dz = -i * erf'(iz) * i = erf'(iz)), matching the direct
// derivative of (2/sqrt(pi)) integral_0^z e^{s^2} ds.
func erfiDerivative(z complex128) complex128 {
	return complex(2/math.Sqrt(math.Pi), 0) * cmplx.Exp(z*z)
}

// ---------------------------------------------------------------------------------------------
// Fresnel integrals C, S -- DLMF §7.2, eqs 7.2.7, 7.2.8; §7.6, eqs 7.6.4, 7.6.6.
// ---------------------------------------------------------------------------------------------

// cmplxFresnelMaxAbs is the largest |z| for which cmplxFresnelC and cmplxFresnelS evaluate. C and S are
// entire (DLMF §7.2), so this is the limit of the result type, not of the functions: by 7.2.7-7.2.8 and
// |cos w|, |sin w| <= e^{|w|}, |C(z)| and |S(z)| are at most |z|*e^{(pi/2)|z|^2}, which is e^695.8 at |z| = 21,
// below the float64 maximum e^709.78. The bound was 6 until the certificates of
// x^k*FresnelS(d*(a+b*log(c*x^n))), whose arguments reach |z| ~ 10 at the verifier's parameter sets, needed
// it (Ferratica-at9jm.1); the series and its precision rule are exact for every |z|.
const cmplxFresnelMaxAbs = 21

// cmplxFresnelC evaluates C(z) = integral_0^z cos(pi t^2 / 2) dt (DLMF 7.2.7) via the entire power
// series DLMF 7.6.4:
//
//	C(z) = sum_{n>=0} (-1)^n (pi/2)^(2n) z^(4n+1) / ((2n)! (4n+1))
//
// (cos(pi t^2/2) = sum (-1)^n (pi/2)^(2n) t^(4n) / (2n)!, integrated term by term). term_0 = z.
// For n>=1,
//
//	term_n / term_{n-1} = (-1) * (pi/2)^2 * z^4 * (4n-3) / ((2n)(2n-1)(4n+1))
//
// (from (2n-2)!/(2n)! = 1/((2n)(2n-1)) and (4n+1) vs (4n-3) in the two denominators). Checked at
// n=1: term_1 should be -(pi/2)^2 z^5/(2!*5) = -(pi/2)^2 z^5/10; the ratio formula gives
// term_0 * [-(pi/2)^2 z^4 * 1/(2*1*5)] = z * [-(pi/2)^2 z^4/10], which matches.
//
// Same working-precision and range rationale as cmplxErf (see its comment): the terms of this series
// peak near e^{(pi/2)|z|^2} before decaying, which the working precision below absorbs for every z, and
// the value, at most |z|*e^{(pi/2)|z|^2}, is returned as a complex128, which bounds |z| by
// cmplxFresnelMaxAbs.
func cmplxFresnelC(z complex128) (complex128, bool) {
	if cmplx.Abs(z) > cmplxFresnelMaxAbs {
		return 0, false
	}
	absZ2 := real(z)*real(z) + imag(z)*imag(z)
	prec := uint(64 + int(math.Ceil((math.Pi/2)*absZ2/math.Ln2)))

	halfPi := new(big.Float).SetPrec(prec).Quo(bigPi(prec), new(big.Float).SetPrec(prec).SetInt64(2))
	halfPi2 := new(big.Float).SetPrec(prec).Mul(halfPi, halfPi) // (pi/2)^2

	zc := cbigFromComplex(z, prec)
	z2 := cbigMul(zc, zc, prec)
	z4 := cbigMul(z2, z2, prec)

	sum := newCbig(prec)
	term := zc // term_0 = z
	sum = cbigAdd(sum, term, prec)
	maxTerm := cbigAbs(term, prec)
	divisor := pow2Big(prec+8, prec)

	for n := int64(1); n < 1_000_000; n++ {
		rat := ratioBig(-(4*n - 3), (2*n)*(2*n-1)*(4*n+1), prec)
		coeff := new(big.Float).SetPrec(prec).Mul(halfPi2, rat)
		term = cbigMul(term, cbigScaleReal(z4, coeff, prec), prec)
		sum = cbigAdd(sum, term, prec)

		at := cbigAbs(term, prec)
		if at.Cmp(maxTerm) > 0 {
			maxTerm = at
		}
		threshold := new(big.Float).SetPrec(prec).Quo(maxTerm, divisor)
		if at.Cmp(threshold) < 0 {
			break
		}
	}
	return sum.toComplex128(), true
}

// cmplxFresnelS evaluates S(z) = integral_0^z sin(pi t^2 / 2) dt (DLMF 7.2.8) via the entire power
// series DLMF 7.6.6:
//
//	S(z) = sum_{n>=0} (-1)^n (pi/2)^(2n+1) z^(4n+3) / ((2n+1)! (4n+3))
//
// term_0 = (pi/2) z^3/3. For n>=1,
//
//	term_n / term_{n-1} = (-1) * (pi/2)^2 * z^4 * (4n-1) / ((2n+1)(2n)(4n+3))
//
// (from (2n-1)!/(2n+1)! = 1/((2n+1)(2n)) and (4n+3) vs (4n-1)). Checked at n=1: term_1 should be
// -(pi/2)^3 z^7/(3!*7) = -(pi/2)^3 z^7/42; the ratio formula gives
// term_0 * [-(pi/2)^2 z^4 * 3/((3)(2)(7))] = [(pi/2)z^3/3] * [-(pi/2)^2 z^4/14], which matches.
func cmplxFresnelS(z complex128) (complex128, bool) {
	if cmplx.Abs(z) > cmplxFresnelMaxAbs {
		return 0, false
	}
	absZ2 := real(z)*real(z) + imag(z)*imag(z)
	prec := uint(64 + int(math.Ceil((math.Pi/2)*absZ2/math.Ln2)))

	halfPi := new(big.Float).SetPrec(prec).Quo(bigPi(prec), new(big.Float).SetPrec(prec).SetInt64(2))
	halfPi2 := new(big.Float).SetPrec(prec).Mul(halfPi, halfPi) // (pi/2)^2

	zc := cbigFromComplex(z, prec)
	z2 := cbigMul(zc, zc, prec)
	z3 := cbigMul(z2, zc, prec)
	z4 := cbigMul(z2, z2, prec)

	// term_0 = (pi/2) * z^3 / 3
	three := new(big.Float).SetPrec(prec).SetInt64(3)
	c0 := new(big.Float).SetPrec(prec).Quo(halfPi, three)
	term := cbigScaleReal(z3, c0, prec)

	sum := newCbig(prec)
	sum = cbigAdd(sum, term, prec)
	maxTerm := cbigAbs(term, prec)
	divisor := pow2Big(prec+8, prec)

	for n := int64(1); n < 1_000_000; n++ {
		rat := ratioBig(-(4*n - 1), (2*n+1)*(2*n)*(4*n+3), prec)
		coeff := new(big.Float).SetPrec(prec).Mul(halfPi2, rat)
		term = cbigMul(term, cbigScaleReal(z4, coeff, prec), prec)
		sum = cbigAdd(sum, term, prec)

		at := cbigAbs(term, prec)
		if at.Cmp(maxTerm) > 0 {
			maxTerm = at
		}
		threshold := new(big.Float).SetPrec(prec).Quo(maxTerm, divisor)
		if at.Cmp(threshold) < 0 {
			break
		}
	}
	return sum.toComplex128(), true
}

// ---------------------------------------------------------------------------------------------
// Gauss hypergeometric function 2F1 -- DLMF §15.2, eq 15.2.1; §15.10, eq 15.10.1; §15.4 (closed
// forms, used only in tests); §15.5, eq 15.5.1 (used only in tests as a cross-check).
// ---------------------------------------------------------------------------------------------

// hyp2F1DirectSeries sums DLMF 15.2.1,
//
//	F(a,b;c;z) = sum_{s>=0} (a)_s (b)_s / ((c)_s s!) z^s,
//
// valid for |z| < 1, together with the termwise-differentiated series for w' = dF/dz. Writing
// term_s for the s-th summand above,
//
//	term_{s+1} = term_s * z * (a+s)(b+s) / ((c+s)(s+1))            [term_0 = 1]
//
// (Pochhammer step (a)_{s+1} = (a)_s(a+s), and (c)_{s+1}(s+1)! = (c)_s(s+1)(c+s)s!). The
// derivative series is d/dz sum term_s z^{s} in un-multiplied-out form: writing dterm_s for the
// derivative of the s-th term (s>=1), dterm_s = s * term_s / z, but dividing by z is unsafe at
// z=0, so instead dterm_1 = a*b/c directly (the s=1 term of the original series is (ab/c) z, whose
// derivative is ab/c), and for s>=1,
//
//	dterm_{s+1} = dterm_s * z * (a+s)(b+s) / (s*(c+s))
//
// (same Pochhammer-step derivation as above, applied to the derivative coefficients, which is
// itself DLMF 15.2.1 differentiated with respect to a and b each shifted by 1 — consistent with,
// but derived independently of, the cross-check identity DLMF 15.5.1 used only in the tests).
func hyp2F1DirectSeries(a, b, c float64, z complex128) (w, dw complex128, ok bool) {
	wSum := complex(1, 0) // term_0
	wTerm := complex(1, 0)
	dSum := complex(0, 0)
	dTerm := complex(a*b/c, 0) // dterm_1

	const maxIter = 100000
	const tol = 1e-18
	for n := 0; n < maxIter; n++ {
		if n > 0 {
			wSum += wTerm
		}
		dSum += dTerm

		wMag := cmplx.Abs(wTerm)
		dMag := cmplx.Abs(dTerm)
		wThresh := tol * math.Max(1, cmplx.Abs(wSum))
		dThresh := tol * math.Max(1, cmplx.Abs(dSum))
		if n > 0 && wMag < wThresh && dMag < dThresh {
			return wSum, dSum, true
		}

		fn := float64(n)
		wTerm = wTerm * z * complex(a+fn, 0) * complex(b+fn, 0) /
			(complex(c+fn, 0) * complex(fn+1, 0))
		dTerm = dTerm * z * complex(a+fn+1, 0) * complex(b+fn+1, 0) /
			(complex(fn+1, 0) * complex(c+fn+1, 0))
	}
	return wSum, dSum, false
}

// hyp2F1TaylorCoeffsAndSum performs one Taylor step of the hypergeometric ODE DLMF 15.10.1,
//
//	z(1-z) w'' + (c - (a+b+1)z) w' - ab w = 0,
//
// centred at z0 (z0 != 0, z0 != 1), given the value w0 = w(z0) and derivative w1 = w'(z0), and
// returns w(z0+h), w'(z0+h).
//
// Writing z = z0 + t and expanding the ODE's coefficients about z0:
//
//	z(1-z) = z0(1-z0) + (1-2z0) t - t^2 =: p0 + p1 t - t^2
//	c - (a+b+1) z = [c - (a+b+1) z0] - (a+b+1) t =: q0 + q1 t
//
// With w(z0+t) = sum_n w_n t^n, matching the coefficient of t^n in the ODE gives (derivation: the
// t^n coefficient of p(t) w”(t) is p0 (n+2)(n+1) w_{n+2} + p1 (n+1) n w_{n+1} - (n)(n-1) w_n; of
// q(t) w'(t) is q0 (n+1) w_{n+1} + q1 n w_n; of -ab w(t) is r w_n with r = -ab; summing to zero and
// solving for w_{n+2}):
//
//	w_{n+2} = -[ (n+1)(p1 n + q0) w_{n+1} + (-n(n-1) + q1 n + r) w_n ] / (p0 (n+2)(n+1))
//
// CHECK at n=0: the ODE evaluated at z0 itself gives p0 w”(z0) + q0 w'(z0) - ab w(z0) = 0, i.e.
// w”(z0) = (ab w0 - q0 w1)/p0 = -(r w0 + q0 w1)/p0 (using ab = -r), so w_2 = w”(z0)/2! =
// -(q0 w1 + r w0)/(2 p0). The n=0 case of the general formula above is
// w_2 = -[(1)(q0) w1 + (r) w0] / (p0*2*1) = -(q0 w1 + r w0)/(2 p0): matches.
//
// Terms are summed until both the w-series term and the derivative-series term fall below
// 1e-18 * max(1, running magnitude) of their respective partial sums, capped at 200 terms; hitting
// the cap is reported via ok=false (per spec, a §7-style guardrail against an under-converged
// step, e.g. |h| chosen too close to the singular points).
func hyp2F1TaylorStep(a, b, c float64, z0, w0, w1, h complex128) (wNew, dwNew complex128, ok bool) {
	p0 := z0 * (1 - z0)
	p1 := 1 - 2*z0
	q0 := complex(c, 0) - complex(a+b+1, 0)*z0
	q1 := complex(-(a + b + 1), 0)
	r := complex(-a*b, 0)

	wSum := complex(0, 0)
	dSum := complex(0, 0)
	hPow := complex(1, 0) // h^n

	wn := w0  // w_n, starting at n=0
	wn1 := w1 // w_{n+1}, starting at n=0 (so w_1)

	const maxTerms = 200
	const tol = 1e-18
	smallRun := 0
	for n := 0; n <= maxTerms; n++ {
		term := wn * hPow
		wSum += term
		var dterm complex128
		if n >= 1 {
			dterm = complex(float64(n), 0) * wn * hPow / h
			dSum += dterm
		}

		wThresh := tol * math.Max(1, cmplx.Abs(wSum))
		dThresh := tol * math.Max(1, cmplx.Abs(dSum))
		// Stop only after TWO consecutive negligible terms. The recurrence is three-term, so a
		// single Taylor coefficient can vanish at a particular centre (w''(z0) = 0 makes w_2 = 0)
		// while later ones do not. Stopping at the first small term would drop the rest of the
		// series without any sign.
		if n >= 1 && cmplx.Abs(term) < wThresh && cmplx.Abs(dterm) < dThresh {
			smallRun++
		} else {
			smallRun = 0
		}
		if smallRun >= 2 {
			return wSum, dSum, true
		}
		if n == maxTerms {
			return wSum, dSum, false
		}

		fn := float64(n)
		num := complex(fn+1, 0)*(p1*complex(fn, 0)+q0)*wn1 +
			(complex(-fn*(fn-1), 0)+q1*complex(fn, 0)+r)*wn
		wNext := -num / (p0 * complex(float64((n+2)*(n+1)), 0))

		wn, wn1 = wn1, wNext
		hPow *= h
	}
	return wSum, dSum, false
}

// cmplxHyp2F1 evaluates F(a,b;c;z) and its derivative F'(z) on the PRINCIPAL branch: the cut runs
// from 1 to +infinity, i.e. the sector |ph(1-z)| <= pi (DLMF §15.2, just before eq 15.2.2).
//
// For |z| <= 0.5 the series DLMF 15.2.1 is summed directly. Otherwise, analytic continuation is
// carried out along the straight ray from 0 through z: starting at z_s = 0.25 * z/|z| (a point
// safely inside the disk of convergence, on the ray toward z), the value and derivative are
// stepped along the straight segment [z_s, z] by repeatedly re-expanding the ODE DLMF 15.10.1
// about the current point (hyp2F1TaylorStep) and marching forward. Because the ray from 0 through
// z meets the cut [1, +infinity) only when z is real and > 1 -- a case already excluded below as
// "on the cut" -- the whole segment [z_s, z] stays inside the simply connected cut plane
// C \ [1,+infinity). Analytic continuation along any path within a simply connected domain gives
// the same (unique) analytic continuation of the principal-branch series, so this construction
// reaches the principal branch value at z, not some other branch.
func cmplxHyp2F1(a, b, c float64, z complex128) (w, dw complex128, ok bool) {
	// F does not exist when c = 0, -1, -2, ... (DLMF §15.2, just after eq 15.2.2). A c within rounding of such a
	// value (a symbolic c = 2+(2-n)/n evaluated at n = -0.4 gives -4 + 1e-15) is the same degenerate point: the
	// series would divide by a Pochhammer factor of size 1e-15 and return a meaningless number, so it is declined
	// like the exact value, and the complex-AD verifier re-samples such a degenerate parameter set.
	if math.Round(c) <= 0 && math.Abs(c-math.Round(c)) <= slaterIntegerTol*math.Max(1, math.Abs(c)) {
		return 0, 0, false
	}
	// On the cut: Im z == 0 and Re z >= 1.
	if imag(z) == 0 && real(z) >= 1 {
		return 0, 0, false
	}

	if cmplx.Abs(z) <= 0.5 {
		return hyp2F1DirectSeries(a, b, c, z)
	}

	// Defensive guard on the target itself, mirroring the per-step check below: reject a target
	// too close to the branch point 1 for complex128 to resolve reliably.
	if cmplx.Abs(z-1) < 1e-6 {
		return 0, 0, false
	}

	absZ := cmplx.Abs(z)
	zs := complex(0.25, 0) * z / complex(absZ, 0)

	w0, dw0, ok := hyp2F1DirectSeries(a, b, c, zs)
	if !ok {
		return 0, 0, false
	}

	z0 := zs
	steps := 0
	for cmplx.Abs(z-z0) > 1e-15 {
		if steps > 2000 {
			return 0, 0, false
		}
		if cmplx.Abs(z0-1) < 1e-6 {
			return 0, 0, false
		}
		remaining := z - z0
		dist := cmplx.Abs(remaining)
		hmax := 0.5 * math.Min(cmplx.Abs(z0), cmplx.Abs(z0-1))
		var h complex128
		if dist <= hmax {
			h = remaining
		} else {
			h = remaining / complex(dist, 0) * complex(hmax, 0)
		}

		w0, dw0, ok = hyp2F1TaylorStep(a, b, c, z0, w0, dw0, h)
		if !ok {
			return 0, 0, false
		}
		z0 += h
		steps++
	}
	return w0, dw0, true
}

// ---------------------------------------------------------------------------------------------
// Appell's F1 on the gamma = alpha+1 family -- NIST Handbook of Mathematical Functions (2010),
// Ch.16 (Askey & Olde Daalhuis; pdf/NIST_Handbook_2010_Ch16_..., PDF page N = printed 402+N):
// eq 16.13.1 (p.413) the double series, eq 16.15.1 (p.414) the Euler integral. Ferratica-swnq.
// ---------------------------------------------------------------------------------------------

// appellF1G1Series sums the Appell series 16.13.1 for gamma = alpha+1,
//
//	F1(al; be, bp; al+1; X, Y) = sum_{m,k>=0} (al)_{m+k}/(al+1)_{m+k} (be)_m/m! (bp)_k/k! X^m Y^k,
//
// where (al)_N/(al+1)_N = al/(al+N) telescopes the Pochhammer quotient. Terms are grouped by total
// degree d = m+k and the sum stops after three consecutive degree blocks fall below 1e-18*|sum|;
// with max(|X|,|Y|) <= 0.5 the blocks decay geometrically, and reaching the cap d = 200 is reported
// as ok=false rather than returned as a value.
func appellF1G1Series(al, be, bp float64, X, Y complex128) (complex128, bool) {
	const maxDeg = 200
	const tol = 1e-18
	// a[m] = (be)_m/m! X^m and b[k] = (bp)_k/k! Y^k, built by the Pochhammer step
	// (s)_{m+1}/(m+1)! = (s)_m/m! * (s+m)/(m+1).
	a := make([]complex128, maxDeg+1)
	b := make([]complex128, maxDeg+1)
	a[0], b[0] = 1, 1
	for i := 0; i < maxDeg; i++ {
		fi := float64(i)
		a[i+1] = a[i] * X * complex((be+fi)/(fi+1), 0)
		b[i+1] = b[i] * Y * complex((bp+fi)/(fi+1), 0)
	}
	sum := complex(0, 0)
	small := 0
	for d := 0; d <= maxDeg; d++ {
		var block complex128
		for m := 0; m <= d; m++ {
			block += a[m] * b[d-m]
		}
		block *= complex(al/(al+float64(d)), 0)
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

// cmplxAppellF1Gamma1 evaluates the PRINCIPAL branch of Appell's F1(al; be, bp; al+1; X, Y) for
// real parameters: the analytic continuation along the ray t -> (tX, tY), t in [0,1], defined on
// (C \ [1,+infinity))^2 (the convention recorded in CLAUDE.md §2).
//
// Only the gamma = al+1 family is covered, which is exactly the family produced by integrating
// x^m (A1+B1 x^n)^p (A2+B2 x^n)^q (and it is closed under differentiation, see cmplxAppellF1Grad).
// A target on the cut, or within 1e-6 of the branch point 1, is declined, as in cmplxHyp2F1.
//
// Three regimes, by max(|X|,|Y|) and the sign of al:
//
//  1. max(|X|,|Y|) <= 0.5: the series 16.13.1 is summed directly (appellF1G1Series), for every
//     al -- there is no cancellation inside the disk.
//
//  2. al > 0: the ray formula (appellF1G1Ray). Termwise from 16.13.1,
//
//     d/dt [ t^al F1(al; be, bp; al+1; tX, tY) ] = al * t^(al-1) (1-tX)^(-be) (1-tY)^(-bp),
//
//     (the coefficient al/(al+N) of t^(al+N) differentiates to al t^(al+N-1), and the remaining
//     double sum is the product of the two binomial series 15.4.6), so integrating over [t0, 1],
//
//     F1(X, Y) = t0^al F1(t0 X, t0 Y) + al * Int_{t0}^{1} v^(al-1) (1-vX)^(-be) (1-vY)^(-bp) dv,
//
//     with t0 = 0.25/max(|X|,|Y|). For Re al > 0 and t0 -> 0 this is the Euler integral 16.15.1
//     with gamma-al = 1. Along v in [0,1] the point 1-vX never crosses (-infinity,0] when X is not
//     in [1,+infinity): Im(1-vX) = -v Im X keeps one sign, and for real X < 1 the value 1-vX stays
//     positive, so the principal powers are the continuation.
//
//  3. al < 0 (non-integer): the ray formula is NOT used. Its weight t0^al is huge (t0 < 0.5) and
//     cancels almost entirely against the integral, so digits are lost catastrophically
//     (Ferratica-swnq: al = -91/3 returned 6.5-0.39i for the exact 0.1727-0.1034i).
//     Instead the contiguous relation is applied,
//
//     F1(al; be, bp; al+1; X, Y) = (1-X)^(-be) (1-Y)^(-bp)
//     - (be X/(al+1)) F1(al+1; be+1, bp; al+2; X, Y)
//     - (bp Y/(al+1)) F1(al+1; be, bp+1; al+2; X, Y),
//
//     which is termwise from 16.13.1: with b_m = (be)_m/m! and c_k = (bp)_k/k!, the coefficient of
//     X^m Y^k on the left is b_m c_k al/(al+m+k) = b_m c_k [1 - m/(al+m+k) - k/(al+m+k)], and
//     the three summands are exactly the three pieces (using be (be+1)_{m-1}/(m-1)! = m b_m, and
//     al+1+(m-1)+k = al+m+k). It is a formal series identity on the bidisk, hence holds on the
//     whole principal domain by analytic continuation (principal powers, same cut rules). Both
//     shifted F1's stay in the gamma = alpha+1 family, so the relation is re-applied K =
//     ceil(-al) times until the shifted al+K > 0, and the leaves are evaluated by regime 2.
//     Nodes are memoized by (level k, number i of be-increments; bp gets k-i), so there are
//     O(K^2) evaluations rather than 2^K; K > 64 is declined.
//
// Cancellation guard (regime 3): a magnitude is carried beside every value -- |value| at a leaf,
// |(1-X)^(-be)(1-Y)^(-bp)| + |be X/(al+1)| mag(child1) + |bp Y/(al+1)| mag(child2) at a node -- and
// if the final magnitude exceeds 1e6 * |value| (or the value is 0 with magnitude > 0) the call
// returns ok=false: a typed decline, never a number with lost digits. A child whose coefficient
// be (or bp) is exactly 0 is skipped, since the term is exactly 0.
func cmplxAppellF1Gamma1(al, be, bp float64, X, Y complex128) (complex128, bool) {
	// gamma = al+1 must not be a nonpositive integer (16.13.1 needs gamma not in {0,-1,-2,...});
	// al = 0 is the constant 1.
	if al == 0 {
		return 1, true
	}
	if al == math.Round(al) && al < 0 {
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
		return appellF1G1Series(al, be, bp, X, Y)
	}
	if al > 0 {
		return appellF1G1Ray(al, be, bp, X, Y, r)
	}
	return appellF1G1Shifted(al, be, bp, X, Y, r)
}

// appellF1G1Ray is regime 2 of cmplxAppellF1Gamma1: the ray formula for al > 0 and r =
// max(|X|,|Y|) > 0.5. t0 = 0.25/r puts (t0 X, t0 Y) inside the disk of convergence, and the integral
// is done by adaptive Gauss-Kronrod quadrature (appellQuadGK), adaptive because v = 1/X or 1/Y can
// lie close to the path. For al > 0 the weight t0^al < 1, so nothing is amplified.
func appellF1G1Ray(al, be, bp float64, X, Y complex128, r float64) (complex128, bool) {
	t0 := 0.25 / r
	g0, ok := appellF1G1Series(al, be, bp, complex(t0, 0)*X, complex(t0, 0)*Y)
	if !ok {
		return 0, false
	}
	f := func(v complex128) complex128 {
		return cmplx.Pow(v, complex(al-1, 0)) * cmplx.Pow(1-v*X, complex(-be, 0)) * cmplx.Pow(1-v*Y, complex(-bp, 0))
	}
	integral, absInt, ok := appellRayIntegral(f, t0, X, Y)
	if !ok {
		return 0, false
	}
	val := complex(math.Pow(t0, al), 0)*g0 + complex(al, 0)*integral
	if !appellRayWellConditioned(val, math.Abs(al)*absInt) {
		return 0, false
	}
	return val, true
}

// appellRayMaxAmplification bounds Int |f| |dv| / |F1| on the path of the ray formula, as the cancellation guard of
// regime 3 does for the contiguous relation: beyond it the call is a typed decline, never a number with lost digits.
const appellRayMaxAmplification = 1e6

// appellRayDeformAbove: a straight-ray integral whose Int |f| exceeds this multiple of |Int f| is retried on a
// deformed contour (appellRayIntegral).
const appellRayDeformAbove = 1e3

func appellRayWellConditioned(val complex128, absWork float64) bool {
	if cmplx.IsNaN(val) || cmplx.IsInf(val) || math.IsNaN(absWork) || math.IsInf(absWork, 0) {
		return false
	}
	a := cmplx.Abs(val)
	return absWork == 0 || a != 0 && absWork <= appellRayMaxAmplification*a
}

// appellRayIntegral is Int_{t0}^{1} f(v) dv for the integrand f(v) = v^(al-1) (1-vX)^(-be) (1-vY)^(-bp) of the ray
// formula, with Int |f| |dv| on the path used (the conditioning of the result: float64 loses about
// log10(Int|f| / |Int f|) digits).
//
// THE DEFECT THIS REPAIRS (Ferratica-um4m5, RUBI 4.3.0 row 360, cot(e+f*x)^6*(b*sec(e+f*x))^m). With
// X = w/2, Y = w and w = 1.982+0.031i the singularity v = 1/Y = 0.504-0.008i of (1-vY)^(-6) lies 0.008 from the
// real path. |f| reaches 1e10 there and the pieces cancel to O(1), so the quadrature stopped at its noise floor
// and the bare identity d/dw[w^(q+1)/(q+1) F1(q+1; -q, 6; q+2; w/2, w)] = w^q (1-w/2)^q (1-w)^(-6), q = 3.55,
// was off by 9.95 in relative terms: a correct antiderivative was reported refuted.
//
// THE DEFORMATION. f is analytic in v off the two cut rays {lambda/X : lambda >= 1} and {lambda/Y : lambda >= 1}
// (where 1-vX or 1-vY is in (-inf, 0]) and off (-inf, 0] (the cut of v^(al-1)). Let H be the closed half disc
// with diameter [t0, 1] on one side of the real axis. It lies in Re v >= t0 > 0. If neither cut ray meets H
// (appellArcAdmissible), the principal powers are analytic on a neighbourhood of H, and by Cauchy's theorem the
// integral over the diameter equals the integral over the semicircle
//
//	v(theta) = c - rho*exp(-i*sigma*theta), theta in [0, pi], c = (1+t0)/2, rho = (1-t0)/2, sigma = +-1,
//
// which stays rho away from the middle of the diameter. A cut ray lambda*s (s = 1/X or 1/Y) has Im of one sign,
// so the half disc on the other side is always admissible for it. With a singularity on each side of the path no
// single half disc is admissible; the path is then cut at the midpoint of Re(1/X) and Re(1/Y) and each part is
// deformed on its own side (the same argument on [t0, m] and [m, 1]). On every part the path with the smallest
// Int |f| |dv| is used. The deformation changes no branch: the value is the same analytic continuation along the
// ray t -> (tX, tY) (the convention of cmplxAppellF1Gamma1).
func appellRayIntegral(f func(v complex128) complex128, t0 float64, X, Y complex128) (complex128, float64, bool) {
	best, bestAbs, bestOK := appellPathIntegral(f, t0, 1, X, Y)
	if bestOK && bestAbs <= appellRayDeformAbove*cmplx.Abs(best) {
		return best, bestAbs, true
	}
	if X == 0 || Y == 0 {
		return best, bestAbs, bestOK
	}
	m := 0.5 * (real(1/X) + real(1/Y))
	if !(m > t0 && m < 1) {
		return best, bestAbs, bestOK
	}
	left, leftAbs, ok1 := appellPathIntegral(f, t0, m, X, Y)
	right, rightAbs, ok2 := appellPathIntegral(f, m, 1, X, Y)
	if ok1 && ok2 && (!bestOK || leftAbs+rightAbs < bestAbs) {
		return left + right, leftAbs + rightAbs, true
	}
	return best, bestAbs, bestOK
}

// appellPathIntegral is Int_a^b f(v) dv (0 < a < b real) over the straight segment or, when that is ill
// conditioned, over an admissible semicircle on [a, b], whichever has the smaller Int |f| |dv|.
func appellPathIntegral(f func(v complex128) complex128, a, b float64, X, Y complex128) (complex128, float64, bool) {
	straight := func(v float64) complex128 { return f(complex(v, 0)) }
	best, bestAbs, bestOK := appellQuadGKAbs(straight, a, b, 1e-14, 4000)
	if bestOK && bestAbs <= appellRayDeformAbove*cmplx.Abs(best) {
		return best, bestAbs, true
	}
	c, rho := 0.5*(a+b), 0.5*(b-a)
	for _, sigma := range []float64{1, -1} {
		if !appellArcAdmissible(sigma, c, rho, X, Y) {
			continue
		}
		arc := func(theta float64) complex128 {
			e := cmplx.Exp(complex(0, -sigma*theta))
			return f(complex(c, 0)-complex(rho, 0)*e) * complex(0, sigma*rho) * e
		}
		val, abs, ok := appellQuadGKAbs(arc, 0, math.Pi, 1e-14, 4000)
		if ok && (!bestOK || abs < bestAbs) {
			best, bestAbs, bestOK = val, abs, true
		}
	}
	return best, bestAbs, bestOK
}

// appellArcAdmissible reports that the closed half disc of centre c and radius rho on the side sigma of the real
// axis meets neither cut ray {lambda/Z : lambda >= 1}, Z = X, Y. A ray with Im of the other sign cannot meet it.
// For a ray on the same side the nearest point to c is at lambda = max(1, c*Re(s)/|s|^2), s = 1/Z, and the ray
// misses the disc exactly when that point is farther than rho (a 1e-9 margin keeps a tangent ray out). A real ray
// lies on the real axis and meets the half disc only in its diameter; that needs 0 < s <= 1, i.e. Z >= 1 on the
// cut, which the callers decline, and it is refused here too.
func appellArcAdmissible(sigma, c, rho float64, zs ...complex128) bool {
	for _, z := range zs {
		if z == 0 {
			continue
		}
		s := 1 / z
		side := sigma * imag(s)
		if side < 0 {
			continue
		}
		if side == 0 {
			if real(s) > 0 && real(s) <= 1 {
				return false
			}
			continue
		}
		lambda := math.Max(1, c*real(s)/(real(s)*real(s)+imag(s)*imag(s)))
		if cmplx.Abs(complex(lambda, 0)*s-complex(c, 0)) <= rho*(1+1e-9) {
			return false
		}
	}
	return true
}

// appellF1G1Shifted is regime 3 of cmplxAppellF1Gamma1: non-integer al < 0 and r > 0.5, by the
// contiguous relation with a cancellation guard (see the doc comment there).
func appellF1G1Shifted(al, be, bp float64, X, Y complex128, r float64) (complex128, bool) {
	const maxShift = 64
	const maxAmplification = 1e6
	K := int(math.Ceil(-al))
	if al+float64(K) <= 0 {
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
		alk, bek, bpk := al+float64(k), be+float64(i), bp+float64(k-i)
		if k == K {
			v, ok := appellF1G1Ray(alk, bek, bpk, X, Y, r)
			nd.val, nd.mag, nd.ok = v, cmplx.Abs(v), ok
			return nd.val, nd.mag, nd.ok
		}
		base := cmplx.Pow(1-X, complex(-bek, 0)) * cmplx.Pow(1-Y, complex(-bpk, 0))
		val, mag := base, cmplx.Abs(base)
		if bek != 0 {
			c, cm, ok := eval(k+1, i+1)
			if !ok {
				return 0, 0, false
			}
			coef := complex(bek/(alk+1), 0) * X
			val -= coef * c
			mag += cmplx.Abs(coef) * cm
		}
		if bpk != 0 {
			c, cm, ok := eval(k+1, i)
			if !ok {
				return 0, 0, false
			}
			coef := complex(bpk/(alk+1), 0) * Y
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

// cmplxAppellF1Grad returns F = F1(al; be, bp; al+1; X, Y) and its partial derivatives, from the
// series 16.13.1 differentiated termwise:
//
//	dF1/dX = (al*be/gamma) F1(al+1; be+1, bp; gamma+1; X, Y),
//	dF1/dY = (al*bp/gamma) F1(al+1; be, bp+1; gamma+1; X, Y),
//
// with gamma = al+1, so gamma+1 = (al+1)+1 keeps both shifted functions inside the same family.
func cmplxAppellF1Grad(al, be, bp float64, X, Y complex128) (f, fx, fy complex128, ok bool) {
	f, ok = cmplxAppellF1Gamma1(al, be, bp, X, Y)
	if !ok {
		return 0, 0, 0, false
	}
	if al == 0 {
		return 1, 0, 0, true
	}
	gx, ok := cmplxAppellF1Gamma1(al+1, be+1, bp, X, Y)
	if !ok {
		return 0, 0, 0, false
	}
	gy, ok := cmplxAppellF1Gamma1(al+1, be, bp+1, X, Y)
	if !ok {
		return 0, 0, 0, false
	}
	return f, complex(al*be/(al+1), 0) * gx, complex(al*bp/(al+1), 0) * gy, true
}

// Gauss-Kronrod G7-K15 nodes and weights (QUADPACK qk15). xgk[0..6] are the Kronrod-only and
// Gauss nodes in decreasing order, xgk[7] = 0; the Gauss nodes are xgk[1], xgk[3], xgk[5] and 0.
var (
	appellXGK = [8]float64{
		0.991455371120812639206854697526329,
		0.949107912342758524526189684047851,
		0.864864423359769072789712788640926,
		0.741531185599394439863864773280788,
		0.586087235467691130294144838258730,
		0.405845151377397166906606412076961,
		0.207784955007898467600689403773245,
		0.000000000000000000000000000000000,
	}
	appellWGK = [8]float64{
		0.022935322010529224963732008058970,
		0.063092092629978553290700663189204,
		0.104790010322250183839876322541518,
		0.140653259715525918745189590510238,
		0.169004726639267902826583426598550,
		0.190350578064785409913256402421014,
		0.204432940075298892414161999234649,
		0.209482141084727828012999174891714,
	}
	appellWG = [4]float64{
		0.129484966168869693270611432679082,
		0.279705391489276667901467771423780,
		0.381830050505118944950369775488975,
		0.417959183673469387755102040816327,
	}
)

// appellQK15 applies the 15-point Kronrod rule (with the embedded 7-point Gauss rule) on [a,b] and
// returns the Kronrod value, the QUADPACK error estimate and the integral of |f| (for the noise
// floor). The error estimate is |K15 - G7| sharpened by QUADPACK's (200 err/resasc)^(3/2) rule.
func appellQK15(f func(float64) complex128, a, b float64) (result complex128, abserr, resabs float64) {
	const eps = 2.220446049250313e-16
	centr := 0.5 * (a + b)
	hl := 0.5 * (b - a)
	fc := f(centr)
	resg := complex(appellWG[3], 0) * fc
	resk := complex(appellWGK[7], 0) * fc
	resabs = cmplx.Abs(resk)
	var fv1, fv2 [7]complex128
	for j := 0; j < 3; j++ {
		jtw := 2*j + 1
		absc := hl * appellXGK[jtw]
		f1, f2 := f(centr-absc), f(centr+absc)
		fv1[jtw], fv2[jtw] = f1, f2
		fsum := f1 + f2
		resg += complex(appellWG[j], 0) * fsum
		resk += complex(appellWGK[jtw], 0) * fsum
		resabs += appellWGK[jtw] * (cmplx.Abs(f1) + cmplx.Abs(f2))
	}
	for j := 0; j < 4; j++ {
		jtwm1 := 2 * j
		absc := hl * appellXGK[jtwm1]
		f1, f2 := f(centr-absc), f(centr+absc)
		fv1[jtwm1], fv2[jtwm1] = f1, f2
		fsum := f1 + f2
		resk += complex(appellWGK[jtwm1], 0) * fsum
		resabs += appellWGK[jtwm1] * (cmplx.Abs(f1) + cmplx.Abs(f2))
	}
	reskh := resk * 0.5
	resasc := appellWGK[7] * cmplx.Abs(fc-reskh)
	for j := 0; j < 7; j++ {
		resasc += appellWGK[j] * (cmplx.Abs(fv1[j]-reskh) + cmplx.Abs(fv2[j]-reskh))
	}
	result = resk * complex(hl, 0)
	dh := math.Abs(hl)
	resabs *= dh
	resasc *= dh
	abserr = cmplx.Abs((resk - resg) * complex(hl, 0))
	if resasc != 0 && abserr != 0 {
		abserr = resasc * math.Min(1, math.Pow(200*abserr/resasc, 1.5))
	}
	// Noise floor: 8 eps |f| (QUADPACK uses 50 eps, too coarse for a 1e-14 target).
	if floor := 8 * eps * resabs; abserr < floor {
		abserr = floor
	}
	return result, abserr, resabs
}

// appellQuadGK integrates a complex function over [a,b] by globally adaptive G7-K15 bisection: the
// subinterval with the largest error estimate is split until the summed estimate is below
// max(relTol*|integral|, the summed noise floor). Exceeding maxIntervals reports ok=false.
func appellQuadGK(f func(float64) complex128, a, b, relTol float64, maxIntervals int) (complex128, bool) {
	val, _, ok := appellQuadGKAbs(f, a, b, relTol, maxIntervals)
	return val, ok
}

// appellQuadGKAbs is appellQuadGK returning also the quadrature of |f| over [a,b]. The loop accepts a result at
// the noise floor 16*eps*Int|f|, so Int|f| / |Int f| is the number of digits a caller must assume lost.
func appellQuadGKAbs(f func(float64) complex128, a, b, relTol float64, maxIntervals int) (complex128, float64, bool) {
	type seg struct {
		a, b   float64
		val    complex128
		err    float64
		absInt float64
	}
	mk := func(lo, hi float64) seg {
		v, e, ra := appellQK15(f, lo, hi)
		return seg{lo, hi, v, e, ra}
	}
	segs := []seg{mk(a, b)}
	for {
		var total complex128
		var errSum, absSum float64
		worst := 0
		for i, s := range segs {
			total += s.val
			errSum += s.err
			absSum += s.absInt
			if s.err > segs[worst].err {
				worst = i
			}
		}
		if math.IsNaN(errSum) || cmplx.IsNaN(total) || cmplx.IsInf(total) {
			return 0, 0, false
		}
		if errSum <= math.Max(relTol*cmplx.Abs(total), 16*2.220446049250313e-16*absSum) {
			return total, absSum, true
		}
		if len(segs) >= maxIntervals {
			return 0, 0, false
		}
		s := segs[worst]
		mid := 0.5 * (s.a + s.b)
		if mid <= s.a || mid >= s.b {
			return 0, 0, false
		}
		segs[worst] = mk(s.a, mid)
		segs = append(segs, mk(mid, s.b))
	}
}
