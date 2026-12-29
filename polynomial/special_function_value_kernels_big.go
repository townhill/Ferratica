package polynomial

// Arbitrary-precision values of the special functions the value evaluator needs and the other big kernels
// do not cover: Ei, li, Si, Ci, Shi, Chi, erf, erfc, erfi, FresnelS, FresnelC,
// the principal Lambert W and the upper incomplete gamma function of a real order.
//
// They are used ONLY by the value evaluator (rsBigEnv.valueKernels, answer_numeric_eval.go). Every verifier
// keeps the lifted float64 values it had, so no verdict of the integrator depends on this file.
//
// CONVENTIONS are those of the float64 evaluators they replace (complex_ad_verifier.go,
// complex_special_functions.go, special_function_values.go), which the integrator's answers are verified in:
//
//	Ei(z)  = gamma + Log z + sum_(k>=1) z^k/(k k!)        NIST Handbook 6.6.1, continued with the principal Log,
//	                                                      so Ei(-1) = -0.2194 + i*pi
//	li(z)  = Ei(Log z)                                    6.2.8
//	Si(z)  = sum (-1)^k z^(2k+1)/((2k+1)(2k+1)!)          6.6.5
//	Ci(z)  = gamma + Log z + sum (-1)^k z^(2k)/(2k (2k)!) 6.6.6
//	Shi, Chi                                              6.6.7, 6.6.8 (the same without the signs)
//	erf(z) = 2/sqrt(pi) sum (-1)^k z^(2k+1)/(k! (2k+1))   DLMF 7.6.1; erfc = 1 - erf, erfi(z) = -i erf(iz)
//	C(z) + i S(z) = (1+i)/2 erf(sqrt(pi)/2 (1-i) z)       DLMF 7.5.1 with 7.2.7-7.2.8 (the pi/2 normalisation)
//	W(z) exp(W(z)) = z, principal branch                  NIST 4.13; on the cut (-inf, -1/e) the value from above
//	Gamma(s, z) = Gamma(s) - z^s sum (-z)^k/(k! (s+k))    NIST 8.7.1, 8.2.3, with the principal z^s
//
// METHOD. Each function is entire, or entire apart from a Log z or z^s factor, so its power series converges
// everywhere and the only cost of a large argument is cancellation: the terms reach e^|z| (e^(|z|^2) for erf)
// before they decay. The series is therefore summed at the requested precision plus the bits the largest term
// stands above the result (1.4427 bits per unit of |z|, counted again where the result is itself
// exponentially small). Beyond a radius where that becomes expensive, and wherever a function is
// exponentially small, the Poincare asymptotic expansion is used instead (NIST 6.12.1, DLMF 7.12.1, NIST
// 8.11.2), truncated at its smallest term, which there is below e^(-80) of the expansion's leading factor.
//
// LIMIT OF THE ASYMPTOTIC FORM. Beyond the series radius (|z| > 2000 for the exponential integrals, 40 for
// erf, 500 for the incomplete gamma) and within a narrow sector about the Stokes line of each expansion (the
// negative real axis for E1 and Gamma(s, .), the imaginary axis for erf), the recessive constant (a multiple
// of pi*i, of 1, of Gamma(s)) is not resolved. The function is there larger than e^300, so the value is
// still correct to far more than the 256 bits returned, but a sum in which such values cancel to O(1) is not.
//
// A decline (ok=false) is never a value.

import (
	"math"
	"math/big"
	"math/cmplx"
	"strings"

	"ferratica/ast"
)

const (
	// bigKernelGuard is the number of guard bits of every kernel of this file.
	bigKernelGuard = 64
	// bigKernelBitsPerUnit is 1/ln 2: the bits by which e^x stands above 1, per unit of x.
	bigKernelBitsPerUnit = 1.4427
	// bigKernelMaxTerms bounds every series of this file.
	bigKernelMaxTerms = 200000
	// bigExpIntSeriesRadius, bigErfSeriesRadius and bigGammaSeriesRadius: the power series is used up to
	// this modulus of the argument.
	bigExpIntSeriesRadius = 2000.0
	bigErfSeriesRadius    = 40.0
	bigGammaSeriesRadius  = 500.0
	// bigErfOneRadius: for a real x beyond it erf(x) is 1 or -1 to 256 bits, since erfc(x) < e^(-x^2).
	bigErfOneRadius = 900.0
	// bigAsymptoticRadius: from this modulus on, an asymptotic expansion in its exact sector is accurate
	// to e^(-80), about 1e-35, of its leading factor.
	bigAsymptoticRadius = 80.0
	// bigExpMaxArgument bounds |Re z| and |Im z| of bigCExp.
	bigExpMaxArgument = 1e6
)

// eulerGamma100Digits is Euler's constant to 100 decimals (NIST Handbook 5.2.3), 332 bits.
const eulerGamma100Digits = "0.5772156649015328606065120900824024310421593359399235988057672348848677267776646709369470632917467495"

// catalan100Digits is Catalan's constant to 100 decimals (NIST Handbook 25.11.40).
const catalan100Digits = "0.9159655941772190150546035149323841107741493742816721342664981196217630197762547694793565129261151062"

const catalanConstant = 0.91596559417721901505460351

func bigCatalan() *big.Float {
	g, _, _ := big.ParseFloat(catalan100Digits, 10, 340, big.ToNearestEven)
	return g
}

func bigEulerGamma(prec uint) *big.Float {
	g, _, _ := big.ParseFloat(eulerGamma100Digits, 10, 340, big.ToNearestEven)
	return new(big.Float).SetPrec(prec).Set(g)
}

func bigCReal(f *big.Float) bigC { return bigC{f, new(big.Float).SetPrec(f.Prec())} }

func (a bigC) neg() bigC { return bigC{new(big.Float).Neg(a.re), new(big.Float).Neg(a.im)} }

// mulI is i*a.
func (a bigC) mulI() bigC { return bigC{new(big.Float).Neg(a.im), new(big.Float).Copy(a.re)} }

// half is a/2.
func (a bigC) half() bigC {
	return bigC{new(big.Float).SetMantExp(a.re, -1), new(big.Float).SetMantExp(a.im, -1)}
}

func (a bigC) scaleReal(f *big.Float) bigC {
	return bigC{new(big.Float).Mul(a.re, f), new(big.Float).Mul(a.im, f)}
}

// bigCModulus is |a| as a float64 (possibly +Inf), for choosing a method and a precision.
func bigCModulus(a bigC) float64 {
	c := a.complex128()
	return cmplx.Abs(c)
}

// bigCExp is exp(z) to about prec bits: z is halved m times, exp of the small argument is its Taylor
// series, and the result is squared m times. Each squaring doubles the relative error, so m more bits are
// carried.
func bigCExp(z bigC, prec uint) (bigC, bool) {
	c := z.complex128()
	if cmplx.IsNaN(c) || math.Abs(real(c)) > bigExpMaxArgument || math.Abs(imag(c)) > bigExpMaxArgument {
		return bigC{}, false
	}
	m := 0
	if mag := cmplx.Abs(c); mag > 0 {
		m = int(math.Ceil(math.Log2(mag))) + int(math.Sqrt(float64(prec)))
		if m < 0 {
			m = 0
		}
	}
	work := prec + uint(m) + bigKernelGuard
	r := z.withPrec(work)
	r = bigC{new(big.Float).SetMantExp(r.re, -m), new(big.Float).SetMantExp(r.im, -m)}
	sum, term := bigCInt(work, 1), bigCInt(work, 1)
	for k := int64(1); k < bigKernelMaxTerms; k++ {
		term = term.mul(r)
		kf := new(big.Float).SetPrec(work).SetInt64(k)
		term = bigC{term.re.Quo(term.re, kf), term.im.Quo(term.im, kf)}
		sum = sum.add(term)
		if term.isZero() || term.log2Abs() < -float64(work)-2 {
			break
		}
	}
	for i := 0; i < m; i++ {
		sum = sum.mul(sum)
	}
	return sum.withPrec(prec), true
}

// bigCLog is the principal logarithm to about prec bits, closed on the top of its cut (Corless-Jeffrey
// 1996, p.28): a negative real has imaginary part +pi whatever the sign of its zero imaginary part. It is
// Newton's iteration y <- y + z exp(-y) - 1 on exp(y) = z from the float64 logarithm; the iteration converges
// to the root of exp(y) = z nearest its start, which is the principal one because the start is within 1e-15
// of it and the other roots are 2*pi away.
func bigCLog(z bigC, prec uint) (bigC, bool) {
	if z.isZero() {
		return bigC{}, false
	}
	work := prec + bigKernelGuard
	if z.im.Sign() == 0 && z.re.Sign() < 0 {
		l, ok := bigCLog(bigC{new(big.Float).Neg(z.re), new(big.Float).SetPrec(work)}, prec)
		if !ok {
			return bigC{}, false
		}
		return bigC{l.re, bigPi(prec)}, true
	}
	z = z.withPrec(work)
	// Seed: scale z by a power of two into float64 range, take the float64 log, and add the exponent back.
	exp := z.re.MantExp(nil)
	if z.re.Sign() == 0 || (z.im.Sign() != 0 && z.im.MantExp(nil) > exp) {
		exp = z.im.MantExp(nil)
	}
	scaled := bigC{new(big.Float).SetMantExp(z.re, -exp), new(big.Float).SetMantExp(z.im, -exp)}
	seed := cmplx.Log(scaled.complex128()) + complex(float64(exp)*math.Ln2, 0)
	if cmplx.IsNaN(seed) || cmplx.IsInf(seed) {
		return bigC{}, false
	}
	y := newBigC(work, seed)
	one := bigCInt(work, 1)
	for it := 0; it < 40; it++ {
		e, ok := bigCExp(y.neg(), work)
		if !ok {
			return bigC{}, false
		}
		delta := z.mul(e).sub(one)
		y = y.add(delta).withPrec(work)
		if delta.isZero() || delta.log2Abs() < -float64(work)/2-8 {
			// Quadratic convergence: the next correction is below 2^-work. Apply it once more.
			if e, ok = bigCExp(y.neg(), work); !ok {
				return bigC{}, false
			}
			y = y.add(z.mul(e).sub(one))
			return y.withPrec(prec), true
		}
	}
	return bigC{}, false
}

// bigCPow is the principal z^s = exp(s Log z) for a real s.
func bigCPow(z bigC, s *big.Float, prec uint) (bigC, bool) {
	l, ok := bigCLog(z, prec+bigKernelGuard)
	if !ok {
		return bigC{}, false
	}
	return bigCExp(l.scaleReal(new(big.Float).SetPrec(prec+bigKernelGuard).Set(s)), prec)
}

// --- exponential integrals ---------------------------------------------------------------------------

// bigExpIntSeries sums, at precision work,
//
//	odd(w)  = sum_(k>=0) w^(2k+1)/((2k+1)(2k+1)!),    even(w) = sum_(k>=1) w^(2k)/(2k (2k)!),
//
// the odd and even parts of Ein-type series (NIST Handbook 6.6.1-6.6.8): Ei(z) = gamma + Log z + odd(z) +
// even(z), Shi = odd, Chi = gamma + Log z + even, and Si(z) = -i odd(iz), Ci(z) = gamma + Log z + even(iz).
func bigExpIntSeries(w bigC, work uint) (odd, even bigC, ok bool) {
	w = w.withPrec(work)
	odd, even = bigCInt(work, 0), bigCInt(work, 0)
	term := bigCInt(work, 1) // w^k/k!
	mag := bigCModulus(w)
	for k := int64(1); k < bigKernelMaxTerms; k++ {
		kf := new(big.Float).SetPrec(work).SetInt64(k)
		term = term.mul(w)
		term = bigC{term.re.Quo(term.re, kf), term.im.Quo(term.im, kf)}
		part := bigC{new(big.Float).Quo(term.re, kf), new(big.Float).Quo(term.im, kf)}
		if k%2 == 1 {
			odd = odd.add(part)
		} else {
			even = even.add(part)
		}
		if term.isZero() {
			return odd, even, true
		}
		if float64(k) > mag && part.log2Abs() < math.Max(odd.log2Abs(), even.log2Abs())-float64(work)-2 {
			return odd, even, true
		}
	}
	return bigC{}, bigC{}, false
}

// bigExpIntAsymptotic is the expansion exp(-w)/w sum_(k>=0) (-1)^k k!/w^k of E1(w) (NIST Handbook 6.12.1),
// truncated at its smallest term.
func bigExpIntAsymptotic(w bigC, prec uint) (bigC, bool) {
	work := prec + bigKernelGuard
	w = w.withPrec(work)
	sum, term := bigCInt(work, 1), bigCInt(work, 1)
	last := 0.0
	for k := int64(1); k < bigKernelMaxTerms; k++ {
		next, ok := term.scaleInt(-k).div(w)
		if !ok {
			return bigC{}, false
		}
		size := next.log2Abs()
		if k > 1 && size >= last {
			break // the terms have started to grow
		}
		term, last = next, size
		sum = sum.add(term)
		if size < -float64(work) {
			break
		}
	}
	e, ok := bigCExp(w.neg(), work)
	if !ok {
		return bigC{}, false
	}
	out, ok := e.mul(sum).div(w)
	if !ok {
		return bigC{}, false
	}
	return out.withPrec(prec), true
}

// bigE1 is the principal E1(w) = -gamma - Log w - sum_(k>=1) (-w)^k/(k k!) (NIST Handbook 6.6.2), closed on
// the top of its cut along the negative real axis.
//
// In the right half plane and beyond bigAsymptoticRadius it is the asymptotic expansion, exact there to
// e^(-|w|) of itself. Elsewhere up to bigExpIntSeriesRadius it is the series, summed with the bits that the
// largest term e^|w| stands above the result (which in the right half plane is of size e^(-Re w)). Beyond
// that radius in the left half plane it is the expansion again: see the file comment for its limit there.
// On the negative real axis the expansion is real and the value from above is it minus i*pi (6.5.7 with
// 6.2.6).
func bigE1(w bigC, prec uint) (bigC, bool) {
	if w.isZero() {
		return bigC{}, false
	}
	mag := bigCModulus(w)
	if math.IsInf(mag, 0) || math.IsNaN(mag) {
		return bigC{}, false
	}
	if mag >= bigAsymptoticRadius && w.re.Sign() >= 0 {
		return bigExpIntAsymptotic(w, prec)
	}
	if mag > bigExpIntSeriesRadius {
		out, ok := bigExpIntAsymptotic(w, prec)
		if ok && w.im.Sign() == 0 {
			out = bigC{out.re, new(big.Float).Neg(bigPi(prec))}
		}
		return out, ok
	}
	re, _ := w.re.Float64()
	extra := bigKernelBitsPerUnit * (mag + math.Max(re, 0))
	work := prec + bigKernelGuard + uint(extra) + 16
	odd, even, ok := bigExpIntSeries(w.neg(), work)
	if !ok {
		return bigC{}, false
	}
	l, ok := bigCLog(w, prec+bigKernelGuard)
	if !ok {
		return bigC{}, false
	}
	gamma := bigCReal(bigEulerGamma(prec + bigKernelGuard))
	return gamma.add(l).add(odd).add(even).neg().withPrec(prec), true
}

// bigLogDifference is Log z - Log(-z): +i*pi on the upper half plane and on the negative real axis, -i*pi
// on the lower half plane and on the positive real axis (both logarithms closed on top).
func bigLogDifference(z bigC, prec uint) bigC {
	pi := bigPi(prec)
	upper := z.im.Sign() > 0 || (z.im.Sign() == 0 && z.re.Sign() < 0)
	if !upper {
		pi.Neg(pi)
	}
	return bigC{new(big.Float).SetPrec(prec), pi}
}

// bigExpIntegral is Ei, Si, Ci, Shi or Chi at z (name in lower case). See the file comment.
func bigExpIntegral(name string, z bigC, prec uint) (bigC, bool) {
	if z.isZero() {
		if name == "si" || name == "shi" {
			return bigCInt(prec, 0), true
		}
		return bigC{}, false
	}
	mag := bigCModulus(z)
	if math.IsInf(mag, 0) || math.IsNaN(mag) {
		return bigC{}, false
	}
	work := prec + bigKernelGuard
	trig := name == "si" || name == "ci"
	w := z
	if trig {
		w = z.mulI()
	}
	if mag < bigAsymptoticRadius {
		odd, even, ok := bigExpIntSeries(w, work+uint(bigKernelBitsPerUnit*2*mag)+16)
		if !ok {
			return bigC{}, false
		}
		switch name {
		case "shi":
			return odd.withPrec(prec), true
		case "si":
			return odd.mulI().neg().withPrec(prec), true
		}
		l, ok := bigCLog(z, work)
		if !ok {
			return bigC{}, false
		}
		out := bigCReal(bigEulerGamma(work)).add(l).add(even)
		if name == "ei" {
			out = out.add(odd)
		}
		return out.withPrec(prec), true
	}
	// Large |z|: through E1, with Euler's constant cancelled analytically.
	//	Ei(z)  = -E1(-z) + Log z - Log(-z)
	//	Shi(z) = (E1(z) - E1(-z) + Log z - Log(-z))/2,    Chi(z) = (-E1(z) - E1(-z) + Log z - Log(-z))/2
	//	Si(z)  = -i (E1(iz) - E1(-iz) + Log(iz) - Log(-iz))/2
	//	Ci(z)  = -(E1(iz) + E1(-iz))/2 + Log z - (Log(iz) + Log(-iz))/2
	minus, ok := bigE1(w.neg(), work)
	if !ok {
		return bigC{}, false
	}
	if name == "ei" {
		return minus.neg().add(bigLogDifference(z, work)).withPrec(prec), true
	}
	plus, ok := bigE1(w, work)
	if !ok {
		return bigC{}, false
	}
	switch name {
	case "shi":
		return plus.sub(minus).add(bigLogDifference(z, work)).half().withPrec(prec), true
	case "chi":
		return plus.add(minus).neg().add(bigLogDifference(z, work)).half().withPrec(prec), true
	case "si":
		return plus.sub(minus).add(bigLogDifference(w, work)).half().mulI().neg().withPrec(prec), true
	case "ci":
		lz, ok1 := bigCLog(z, work)
		lp, ok2 := bigCLog(w, work)
		lm, ok3 := bigCLog(w.neg(), work)
		if !ok1 || !ok2 || !ok3 {
			return bigC{}, false
		}
		return lz.sub(lp.add(lm).half()).sub(plus.add(minus).half()).withPrec(prec), true
	}
	return bigC{}, false
}

// --- error functions ---------------------------------------------------------------------------------

// bigErfSeries is erf(z) by DLMF 7.6.1 at precision work.
func bigErfSeries(z bigC, work uint) (bigC, bool) {
	z = z.withPrec(work)
	mz2 := z.mul(z).neg()
	term := bigCInt(work, 1) // (-z^2)^k/k!
	sum := bigCInt(work, 1)
	mag := bigCModulus(z)
	for k := int64(1); k < bigKernelMaxTerms; k++ {
		kf := new(big.Float).SetPrec(work).SetInt64(k)
		term = term.mul(mz2)
		term = bigC{term.re.Quo(term.re, kf), term.im.Quo(term.im, kf)}
		odd := new(big.Float).SetPrec(work).SetInt64(2*k + 1)
		part := bigC{new(big.Float).Quo(term.re, odd), new(big.Float).Quo(term.im, odd)}
		sum = sum.add(part)
		if term.isZero() || (float64(k) > mag*mag && part.log2Abs() < -float64(work)-2) {
			two := new(big.Float).SetPrec(work).SetInt64(2)
			scale := two.Quo(two, new(big.Float).SetPrec(work).Sqrt(bigPi(work)))
			return sum.mul(z).scaleReal(scale), true
		}
	}
	return bigC{}, false
}

// bigErfcAsymptotic is the expansion exp(-z^2)/(z sqrt(pi)) sum_(k>=0) (-1)^k (2k-1)!!/(2 z^2)^k (DLMF
// 7.12.1), truncated at its smallest term. It is erfc(z) for Re z > 0, erfc(z) - 2 for Re z < 0 and
// erfc(z) - 1 on the imaginary axis.
func bigErfcAsymptotic(z bigC, prec uint) (bigC, bool) {
	work := prec + bigKernelGuard
	z = z.withPrec(work)
	z2 := z.mul(z)
	twoZ2 := z2.scaleInt(2)
	sum, term := bigCInt(work, 1), bigCInt(work, 1)
	last := 0.0
	for k := int64(1); k < bigKernelMaxTerms; k++ {
		next, ok := term.scaleInt(-(2*k - 1)).div(twoZ2)
		if !ok {
			return bigC{}, false
		}
		size := next.log2Abs()
		if k > 1 && size >= last {
			break
		}
		term, last = next, size
		sum = sum.add(term)
		if size < -float64(work) {
			break
		}
	}
	e, ok := bigCExp(z2.neg(), work)
	if !ok {
		return bigC{}, false
	}
	root := new(big.Float).SetPrec(work).Sqrt(bigPi(work))
	out, ok := e.mul(sum).div(z.scaleReal(root))
	if !ok {
		return bigC{}, false
	}
	return out.withPrec(prec), true
}

// bigErf is erf(z); with complement it is erfc(z) = 1 - erf(z), computed so that an exponentially small
// erfc keeps its relative accuracy.
func bigErf(z bigC, prec uint, complement bool) (bigC, bool) {
	mag := bigCModulus(z)
	if math.IsInf(mag, 0) || math.IsNaN(mag) {
		return bigC{}, false
	}
	one := bigCInt(prec+bigKernelGuard, 1)
	if mag <= bigErfSeriesRadius {
		c := z.complex128()
		extra := bigKernelBitsPerUnit * mag * mag
		if complement {
			// erfc is of size exp(-Re z^2) where that is small: those bits cancel in 1 - erf.
			extra += bigKernelBitsPerUnit * math.Max(real(c*c), 0)
		}
		erf, ok := bigErfSeries(z, prec+bigKernelGuard+uint(extra)+16)
		if !ok {
			return bigC{}, false
		}
		if complement {
			return one.withPrec(erf.re.Prec()).sub(erf).withPrec(prec), true
		}
		return erf.withPrec(prec), true
	}
	tail, ok := bigErfcAsymptotic(z, prec+bigKernelGuard)
	if !ok {
		return bigC{}, false
	}
	// erfc(z) = shift + tail with shift 0, 1, 2 for Re z > 0, = 0, < 0.
	shift := int64(1 - z.re.Sign())
	if complement {
		return bigCInt(prec+bigKernelGuard, shift).add(tail).withPrec(prec), true
	}
	return bigCInt(prec+bigKernelGuard, 1-shift).sub(tail).withPrec(prec), true
}

// bigFresnel is the Fresnel integrals C(z) and S(z) of DLMF 7.2.7-7.2.8, from
//
//	C(z) + i S(z) = (1+i)/2 erf(a (1-i) z),    C(z) - i S(z) = (1-i)/2 erf(a (1+i) z),    a = sqrt(pi)/2
//
// (DLMF 7.5.1 with erf z = 1 - erfc z). For small z, S(z) = pi z^3/6 + ... is the difference of two
// values of size z, so twice the bits of 1/|z| are carried.
func bigFresnel(z bigC, prec uint) (c, s bigC, ok bool) {
	if z.isZero() {
		return bigCInt(prec, 0), bigCInt(prec, 0), true
	}
	mag := bigCModulus(z)
	if math.IsInf(mag, 0) || math.IsNaN(mag) {
		return bigC{}, bigC{}, false
	}
	extra := 0.0
	if mag < 1 {
		extra = math.Min(-2*z.log2Abs()+4, 4096)
	}
	work := prec + bigKernelGuard + uint(math.Max(extra, 0))
	z = z.withPrec(work)
	a := new(big.Float).SetPrec(work).Sqrt(bigPi(work))
	a.SetMantExp(a, -1)
	onePlusI := bigC{new(big.Float).SetPrec(work).SetInt64(1), new(big.Float).SetPrec(work).SetInt64(1)}
	oneMinusI := bigC{new(big.Float).SetPrec(work).SetInt64(1), new(big.Float).SetPrec(work).SetInt64(-1)}
	e1, ok1 := bigErf(z.mul(oneMinusI).scaleReal(a), work, false)
	e2, ok2 := bigErf(z.mul(onePlusI).scaleReal(a), work, false)
	if !ok1 || !ok2 {
		return bigC{}, bigC{}, false
	}
	A := onePlusI.mul(e1).half()
	B := oneMinusI.mul(e2).half()
	c = A.add(B).half().withPrec(prec)
	s = A.sub(B).half().mulI().neg().withPrec(prec)
	return c, s, true
}

// bigArctan is the principal arctan z = (i/2)(Log(1 - iz) - Log(1 + iz)) (NIST Handbook 4.23.26, the two
// logarithms taken separately, which is the principal value off the cuts). On the cuts, the imaginary axis beyond +-i, one logarithm has
// a negative real argument and bigCLog gives it the imaginary part +pi: arctan(i*y) has real part +pi/2 for
// y > 1 and -pi/2 for y < -1, the counter-clockwise values cdEval returns there. At +-i it declines.
// For a small z the two logarithms cancel, so the Maclaurin series 4.24.3 is summed instead.
func bigArctan(z bigC, prec uint) (bigC, bool) {
	work := prec + bigKernelGuard
	z = z.withPrec(work)
	if z.isZero() {
		return bigCInt(prec, 0), true
	}
	if z.log2Abs() < -8 {
		z2 := z.mul(z).neg()
		sum, power := z, z
		for k := int64(1); k < bigKernelMaxTerms; k++ {
			power = power.mul(z2)
			odd := new(big.Float).SetPrec(work).SetInt64(2*k + 1)
			part := bigC{new(big.Float).Quo(power.re, odd), new(big.Float).Quo(power.im, odd)}
			sum = sum.add(part)
			if part.isZero() || part.log2Abs() < sum.log2Abs()-float64(work)-2 {
				return sum.withPrec(prec), true
			}
		}
		return bigC{}, false
	}
	one := bigCInt(work, 1)
	iz := z.mulI()
	lm, ok1 := bigCLog(one.sub(iz), work+16)
	lp, ok2 := bigCLog(one.add(iz), work+16)
	if !ok1 || !ok2 {
		return bigC{}, false
	}
	return lm.sub(lp).half().mulI().withPrec(prec), true
}

// --- Lambert W ---------------------------------------------------------------------------------------

// lambertWPrincipalRegion reports whether w lies in the image of the principal branch W_0: |Im w| < pi and
// Re w > -Im w cot(Im w) (NIST Handbook 4.13, the curve bounding the principal branch), with the upper
// boundary curve included when onCut, the value from above on the cut (-inf, -1/e). W_0 maps each open half
// plane into itself, so Im w must not have the sign opposite to Im z. The bounds carry the rounding of a
// float64 limit: a point within 1e-12 of the cut may be read on it.
func lambertWPrincipalRegion(z, w complex128, onCut bool) bool {
	y := imag(w)
	if math.Abs(y) >= math.Pi {
		return false
	}
	// Enforce the sheet before applying any tolerance near the real axis.
	if onCut && y <= 0 || imag(z) > 0 && y < 0 || imag(z) < 0 && y > 0 {
		return false
	}
	if !onCut && math.Abs(y) < 1e-12 {
		return real(w) >= -1-1e-7
	}
	bound := -y / math.Tan(y)
	slack := 1e-12 * (1 + math.Abs(bound))
	if onCut {
		return math.Abs(real(w)-bound) <= 1e-9*(1+math.Abs(bound))
	}
	return real(w) > bound-slack
}

// lambertWSeed is W_0(z) to float64 accuracy by Halley's iteration, tried from the starts that are good
// near the branch point (NIST 4.13.6), far from the origin (4.13.10) and in between; each limit is accepted
// only inside the region of the principal branch.
func lambertWSeed(z complex128, onCut bool) (complex128, bool) {
	p := cmplx.Sqrt(2 * (math.E*z + 1))
	l := cmplx.Log(z)
	starts := []complex128{-1 + p - p*p/3 + 11*p*p*p/72, l - cmplx.Log(l), cmplx.Log(1 + z), l, z}
	if cmplx.Abs(z) > 3 {
		starts[0], starts[1] = starts[1], starts[0]
	} else if cmplx.Abs(math.E*z+1) >= 0.3 && !onCut {
		starts[0], starts[2] = starts[2], starts[0]
	}
	for _, w := range starts {
		if cmplx.IsNaN(w) || cmplx.IsInf(w) {
			continue
		}
		for i := 0; i < 200; i++ {
			e := cmplx.Exp(w)
			f := w*e - z
			den := e*(w+1) - (w+2)*f/(2*w+2)
			if den == 0 || cmplx.IsNaN(den) {
				break
			}
			step := f / den
			w -= step
			if cmplx.IsNaN(w) || cmplx.IsInf(w) {
				break
			}
			if cmplx.Abs(step) <= 4e-16*(1+cmplx.Abs(w)) {
				// The two boundary values are conjugates for real z.
				if onCut && imag(w) < 0 {
					w = cmplx.Conj(w)
				}
				if lambertWPrincipalRegion(z, w, onCut) {
					return w, true
				}
				break
			}
		}
	}
	return 0, false
}

// lambertWBranchSeed starts Newton on the principal sheet with -1+p,
// p = sqrt(2(1+ez)) (DLMF §4.13, branch point expansion). Compute the larger component of p
// without cancellation, then use Re(p) Im(p) = Im(1+ez) for the other.
// A real negative offset takes the upper lip, including signed zero.
func lambertWBranchSeed(z bigC, work uint) (bigC, bool, bool) {
	one := bigCInt(work, 1)
	e, ok := bigCExp(one, work)
	if !ok {
		return bigC{}, false, false
	}
	d := one.add(z.mul(e))
	if d.isZero() {
		return bigC{}, false, false
	}
	r := new(big.Float).Mul(d.re, d.re)
	r.Add(r, new(big.Float).Mul(d.im, d.im))
	r.Sqrt(r)
	a := new(big.Float).Abs(d.re)
	a.Add(a, r)
	a.Sqrt(a)
	b := new(big.Float).Quo(d.im, a)
	p := bigC{a, b}
	if d.re.Sign() < 0 {
		if d.im.Sign() < 0 {
			a.Neg(a)
		}
		p = bigC{b.Abs(b), a}
	}
	return p.sub(one), d.re.Sign() < 0 && d.im.Sign() == 0, true
}

// bigLambertW is the principal branch W_0(z) (NIST Handbook 4.13.1): Newton's iteration on w exp(w) = z from
// the local expansion or a float64 seed. On the cut (-inf, -1/e) it is the value from above, Im W in (0, pi). At the branch
// point -1/e the root is double and the iteration only linear, so the count of steps is generous.
func bigLambertW(z bigC, prec uint) (bigC, bool) {
	if z.isZero() {
		return bigCInt(prec, 0), true
	}
	c := z.complex128()
	if cmplx.IsNaN(c) || cmplx.IsInf(c) {
		return bigC{}, false
	}
	work := prec + bigKernelGuard
	var w bigC
	var onCut, ok bool
	// The float64 distance selects the algorithm only. Near the double
	// root cancellation in 1+ez and the Newton residual costs up to the
	// input precision. Keep those bits in addition to the requested ones.
	if cmplx.Abs(1+math.E*c) < 0.01 {
		work += z.re.Prec()
		z = z.withPrec(work)
		w, onCut, ok = lambertWBranchSeed(z, work)
	} else {
		onCut = z.im.Sign() == 0 && real(c) < -1/math.E
		var seed complex128
		seed, ok = lambertWSeed(c, onCut)
		w = newBigC(work, seed)
		z = z.withPrec(work)
	}
	if !ok {
		return bigC{}, false
	}
	one := bigCInt(work, 1)
	for it := 0; it < 600; it++ {
		e, ok := bigCExp(w, work)
		if !ok {
			return bigC{}, false
		}
		f := w.mul(e).sub(z)
		step, ok := f.div(e.mul(w.add(one)))
		if !ok {
			return bigC{}, false
		}
		w = w.sub(step).withPrec(work)
		if step.isZero() || step.log2Abs() < w.log2Abs()-float64(prec)-8 {
			if onCut && w.im.Sign() <= 0 || z.im.Sign()*w.im.Sign() < 0 {
				return bigC{}, false
			}
			return w.withPrec(prec), true
		}
	}
	return bigC{}, false
}

// --- incomplete gamma --------------------------------------------------------------------------------

// bigGammaReal is Gamma(s) for a real s that is not 0, -1, -2, ..., to about prec bits.
//
// For s >= 1 it is the lower incomplete gamma function at a point M so large that the rest, Gamma(s, M) <
// M^(s-1) e^(-M), is below 2^-prec of it: gamma(s, M) = M^s e^(-M) sum_(k>=0) M^k/(s (s+1) ... (s+k)) (NIST
// Handbook 8.7.1 with 8.5.1), a series of positive terms. A smaller s is raised by Gamma(s+1) = s Gamma(s).
func bigGammaReal(s *big.Float, prec uint) (*big.Float, bool) {
	sf, _ := s.Float64()
	if math.IsInf(sf, 0) || math.Abs(sf) > 5000 || (s.IsInt() && s.Sign() <= 0) {
		return nil, false
	}
	work := prec + bigKernelGuard
	x := new(big.Float).SetPrec(work).Set(s)
	divisor := new(big.Float).SetPrec(work).SetInt64(1)
	one := new(big.Float).SetPrec(work).SetInt64(1)
	for x.Cmp(one) < 0 {
		divisor.Mul(divisor, x)
		x = new(big.Float).SetPrec(work).Add(x, one)
	}
	xf, _ := x.Float64()
	m := math.Ln2*float64(work) + 16
	for i := 0; i < 3; i++ {
		m = math.Ln2*float64(work) + 16 + (xf-1)*math.Log(m) + xf
	}
	M := new(big.Float).SetPrec(work).SetFloat64(math.Ceil(m))
	sum := new(big.Float).SetPrec(work)
	term := new(big.Float).SetPrec(work).Quo(one, x)
	sum.Add(sum, term)
	limit := int64(4*m) + 64
	for k := int64(1); ; k++ {
		if k > limit+bigKernelMaxTerms {
			return nil, false
		}
		den := new(big.Float).SetPrec(work).Add(x, new(big.Float).SetPrec(work).SetInt64(k))
		term.Mul(term, M)
		term.Quo(term, den)
		sum.Add(sum, term)
		if float64(k) > m && term.MantExp(nil) < sum.MantExp(nil)-int(work)-2 {
			break
		}
	}
	// M^x e^(-M) = exp(x ln M - M)
	lnM, ok := bigCLog(bigCReal(M), work)
	if !ok {
		return nil, false
	}
	arg := new(big.Float).SetPrec(work).Mul(x, lnM.re)
	arg.Sub(arg, M)
	scale, ok := bigCExp(bigCReal(arg), work)
	if !ok {
		return nil, false
	}
	out := new(big.Float).SetPrec(work).Mul(sum, scale.re)
	out.Quo(out, divisor)
	return new(big.Float).SetPrec(prec).Set(out), true
}

// bigGammaUpperAsymptotic is z^(s-1) e^(-z) sum_(k>=0) (s-1)(s-2)...(s-k)/z^k (NIST Handbook 8.11.2),
// truncated at its smallest term (or exact, when s is a positive integer and the sum ends).
func bigGammaUpperAsymptotic(s *big.Float, z bigC, prec uint) (bigC, bool) {
	work := prec + bigKernelGuard
	z = z.withPrec(work)
	sum, term := bigCInt(work, 1), bigCInt(work, 1)
	last := 0.0
	for k := int64(1); k < bigKernelMaxTerms; k++ {
		factor := new(big.Float).SetPrec(work).Sub(s, new(big.Float).SetPrec(work).SetInt64(k))
		next, ok := term.scaleReal(factor).div(z)
		if !ok {
			return bigC{}, false
		}
		if next.isZero() {
			break
		}
		size := next.log2Abs()
		if k > 1 && size >= last && float64(k) > bigCModulus(z)/2 {
			break
		}
		term, last = next, size
		sum = sum.add(term)
		if size < -float64(work) {
			break
		}
	}
	power, ok := bigCPow(z, new(big.Float).SetPrec(work).Sub(s, new(big.Float).SetInt64(1)), work)
	if !ok {
		return bigC{}, false
	}
	e, ok := bigCExp(z.neg(), work)
	if !ok {
		return bigC{}, false
	}
	return power.mul(e).mul(sum).withPrec(prec), true
}

// bigGammaUpper is the upper incomplete gamma function Gamma(s, z) of a real order s (NIST Handbook 8.2.2),
// with the principal z^s, so its cut is the negative real axis, closed on top.
//
//   - Right half plane beyond bigAsymptoticRadius: the expansion 8.11.2.
//   - s = 0, -1, -2, ...: Gamma(0, z) = E1(z), and Gamma(-n, z) = (-1)^n/n! (E1(z) - e^(-z) sum_(j<n)
//     (-1)^j j!/z^(j+1)) (8.4.15). The subtraction cancels n log2|z| bits for |z| > 1, which are carried; the
//     precision of Euler's constant (332 bits) bounds how many, so a large n at a large |z| is a decline.
//   - Otherwise, up to bigGammaSeriesRadius: Gamma(s) - z^s sum_(k>=0) (-z)^k/(k! (s+k)) (8.7.1), with the
//     bits of e^|z| and, in the right half plane, of e^(Re z) carried.
//   - Beyond that radius in the left half plane: the expansion again (see the file comment for its limit).
func bigGammaUpper(s *big.Float, z bigC, prec uint) (bigC, bool) {
	if z.isZero() {
		return bigC{}, false
	}
	mag := bigCModulus(z)
	sf, _ := s.Float64()
	if math.IsInf(mag, 0) || math.IsNaN(mag) || math.Abs(sf) > 5000 {
		return bigC{}, false
	}
	if mag >= bigAsymptoticRadius+math.Abs(sf) && z.re.Sign() >= 0 {
		return bigGammaUpperAsymptotic(s, z, prec)
	}
	if s.IsInt() && s.Sign() <= 0 {
		n := int64(-sf)
		lost := 0.0
		if mag > 1 {
			lost = float64(n) * math.Log2(mag)
		}
		if lost > 40 {
			return bigC{}, false
		}
		work := prec + bigKernelGuard + uint(lost)
		e1, ok := bigE1(z, work)
		if !ok {
			return bigC{}, false
		}
		if n == 0 {
			return e1.withPrec(prec), true
		}
		zw := z.withPrec(work)
		sum := bigCInt(work, 0)
		term, ok := bigCInt(work, 1).div(zw) // (-1)^j j!/z^(j+1)
		if !ok {
			return bigC{}, false
		}
		factorial := new(big.Float).SetPrec(work).SetInt64(1)
		for j := int64(0); j < n; j++ {
			sum = sum.add(term)
			if term, ok = term.scaleInt(-(j + 1)).div(zw); !ok {
				return bigC{}, false
			}
			factorial.Mul(factorial, new(big.Float).SetInt64(j+1))
		}
		e, ok := bigCExp(zw.neg(), work)
		if !ok {
			return bigC{}, false
		}
		out := e1.sub(e.mul(sum))
		if n%2 == 1 {
			out = out.neg()
		}
		return bigC{new(big.Float).SetPrec(prec).Quo(out.re, factorial), new(big.Float).SetPrec(prec).Quo(out.im, factorial)}, true
	}
	if mag > bigGammaSeriesRadius {
		return bigGammaUpperAsymptotic(s, z, prec)
	}
	re, _ := z.re.Float64()
	work := prec + bigKernelGuard + uint(bigKernelBitsPerUnit*(mag+math.Max(re, 0))) + uint(8*math.Log2(2+math.Abs(sf))) + 16
	zw := z.withPrec(work)
	sw := new(big.Float).SetPrec(work).Set(s)
	sum := bigCInt(work, 0)
	term := bigCInt(work, 1) // (-z)^k/k!
	mz := zw.neg()
	for k := int64(0); ; k++ {
		if k >= bigKernelMaxTerms {
			return bigC{}, false
		}
		den := new(big.Float).SetPrec(work).Add(sw, new(big.Float).SetInt64(k))
		if den.Sign() == 0 {
			return bigC{}, false
		}
		part := bigC{new(big.Float).Quo(term.re, den), new(big.Float).Quo(term.im, den)}
		sum = sum.add(part)
		if float64(k) > mag && part.log2Abs() < -float64(work)-2 {
			break
		}
		kf := new(big.Float).SetPrec(work).SetInt64(k + 1)
		term = term.mul(mz)
		term = bigC{term.re.Quo(term.re, kf), term.im.Quo(term.im, kf)}
		if term.isZero() {
			break
		}
	}
	gamma, ok := bigGammaReal(sw, work)
	if !ok {
		return bigC{}, false
	}
	power, ok := bigCPow(zw, sw, work)
	if !ok {
		return bigC{}, false
	}
	return bigCReal(gamma).sub(power.mul(sum)).withPrec(prec), true
}

// --- rounding ------------------------------------------------------------------------------------------

// bigRoundingValue is round (to the even neighbour at a half), trunc (towards 0) or frac (x - trunc(x)) of
// a real number, without rounding.
func bigRoundingValue(name string, z bigC) (bigC, bool) {
	if z.im.Sign() != 0 || z.re.IsInf() {
		return bigC{}, false
	}
	whole, _ := z.re.Int(nil) // truncation toward zero
	if name == "round" {
		q, _ := z.re.Rat(nil)
		whole = roundHalfEven(q)
	}
	value := new(big.Float).SetPrec(rsBigPrec).SetInt(whole)
	if name == "frac" {
		value.Sub(z.re, value)
	}
	return bigCReal(value), true
}

// bigMod is x - m*floor(x/m) for real x and m != 0, with the floor of the exact quotient.
func bigMod(x, m bigC) (bigC, bool) {
	if x.im.Sign() != 0 || m.im.Sign() != 0 || m.re.Sign() == 0 || x.re.IsInf() || m.re.IsInf() {
		return bigC{}, false
	}
	p, _ := x.re.Rat(nil)
	q, _ := m.re.Rat(nil)
	quotient := new(big.Rat).Quo(p, q)
	whole := new(big.Rat).SetInt(new(big.Int).Div(quotient.Num(), quotient.Denom()))
	return bigCReal(new(big.Float).SetPrec(rsBigPrec).SetRat(p.Sub(p, whole.Mul(whole, q)))), true
}

// --- the evaluator's entry -----------------------------------------------------------------------------

// evalValueKernel evaluates a call with a kernel of this file; handled=false when the call is not one of
// them. It is reached only under env.valueKernels and returns a value without a derivative, so it declines
// an argument that is not a constant of the environment.
func (env *rsBigEnv) evalValueKernel(n *ast.CallExpr) (out rsBigDual, handled, ok bool) {
	if n.Callee == nil {
		return rsBigDual{}, false, false
	}
	name := strings.ToLower(strings.TrimSpace(n.Callee.Name))
	in := func(v rsBigComplex) bigC { return bigC{v.re, v.im} }
	result := func(v bigC, ok bool) (rsBigDual, bool, bool) {
		if !ok {
			return rsBigDual{}, true, false
		}
		return rsBigDualConst(rsBigComplex{rsBFloat().Set(v.re), rsBFloat().Set(v.im)}), true, true
	}
	constant := func(e ast.Expr) (bigC, bool) {
		v, ok := env.eval(e)
		if !ok || !v.d.isZero() {
			return bigC{}, false
		}
		return in(v.v), true
	}
	switch len(n.Args) {
	case 1:
		switch name {
		case "ei", "si", "ci", "shi", "chi", "li", "erf", "erfc", "erfi", "fresnels", "fresnelc",
			"lambertw", "lambert_w", "productlog", "gamma", "atan", "arctan", "floor", "ceil", "ceiling",
			"round", "trunc", "frac",
			"acot", "arccot", "asec", "arcsec", "acsc", "arccsc":
		default:
			return rsBigDual{}, false, false
		}
		z, ok := constant(n.Args[0])
		if !ok {
			return rsBigDual{}, true, false
		}
		switch name {
		case "floor", "ceil", "ceiling":
			// The integrator prints pi*floor((c + d*x + pi)/(2*pi)) beside an arctan of a tangent half-angle, to
			// make the antiderivative continuous on the real axis. For a complex argument the floor (ceiling)
			// of the REAL part is taken: the term is then constant on each vertical strip between the jumps,
			// so the answer stays analytic there. A big.Float holds its integer part exactly.
			whole, acc := z.re.Int(nil) // truncation toward zero
			if name == "floor" && acc == big.Above {
				whole.Sub(whole, big.NewInt(1)) // a negative non-integer truncates upward
			}
			if name != "floor" && acc == big.Below {
				whole.Add(whole, big.NewInt(1))
			}
			return result(bigCReal(new(big.Float).SetPrec(rsBigPrec).SetInt(whole)), true)
		case "round", "trunc", "frac":
			return result(bigRoundingValue(name, z))
		case "gamma":
			// Gamma(z) at a real z. A complex z has no kernel here and is lifted.
			if z.im.Sign() != 0 {
				return rsBigDual{}, false, false
			}
			g, ok := bigGammaReal(z.re, rsBigPrec)
			if !ok {
				return rsBigDual{}, true, false
			}
			return result(bigCReal(g), true)
		case "atan", "arctan":
			return result(bigArctan(z, rsBigPrec))
		case "acot", "arccot", "asec", "arcsec", "acsc", "arccsc":
			// arccot z = arctan(1/z), arcsec z = arccos(1/z), arccsc z = arcsin(1/z) (NIST Handbook
			// 4.23.7-4.23.9), read through the reciprocal as cdEval reads them: where 1/z lies on the cut of
			// the base function, the value is the base function's counter-clockwise one.
			w, ok := bigCInt(rsBigPrec, 1).div(z)
			if !ok {
				return rsBigDual{}, true, false
			}
			base := map[string]string{"acot": "atan", "arccot": "atan", "asec": "acos", "arcsec": "acos", "acsc": "asin", "arccsc": "asin"}[name]
			if base == "atan" {
				return result(bigArctan(w, rsBigPrec))
			}
			v, _, ok := env.bigInverse(base, rsBigComplex{rsBFloat().Set(w.re), rsBFloat().Set(w.im)})
			if !ok {
				return rsBigDual{}, true, false
			}
			return rsBigDualConst(v), true, true
		case "ei", "si", "ci", "shi", "chi":
			return result(bigExpIntegral(name, z, rsBigPrec))
		case "li":
			// li(z) = Ei(Log z) (NIST Handbook 6.2.8); li(1) is the logarithmic singularity.
			l, ok := bigCLog(z, rsBigPrec+bigKernelGuard)
			if !ok || l.isZero() {
				return rsBigDual{}, true, false
			}
			return result(bigExpIntegral("ei", l, rsBigPrec))
		case "erf":
			if x, _ := z.re.Float64(); env.wideExp && z.im.Sign() == 0 && math.Abs(x) > bigErfOneRadius {
				return result(bigCInt(rsBigPrec, int64(z.re.Sign())), true)
			}
			return result(bigErf(z, rsBigPrec, false))
		case "erfc":
			return result(bigErf(z, rsBigPrec, true))
		case "erfi":
			v, ok := bigErf(z.mulI(), rsBigPrec, false)
			if !ok {
				return rsBigDual{}, true, false
			}
			return result(v.mulI().neg(), true)
		case "fresnels", "fresnelc":
			c, s, ok := bigFresnel(z, rsBigPrec)
			if name == "fresnels" {
				c = s
			}
			return result(c, ok)
		default:
			return result(bigLambertW(z, rsBigPrec))
		}
	case 2:
		if name == "mod" {
			x, okX := constant(n.Args[0])
			m, okM := constant(n.Args[1])
			if !okX || !okM {
				return rsBigDual{}, true, false
			}
			return result(bigMod(x, m))
		}
		if f := besselValueFunction(name); f != nil {
			nu, okNu := constant(n.Args[0])
			z, okZ := constant(n.Args[1])
			if !okNu || !okZ {
				return rsBigDual{}, true, false
			}
			v, reason := besselValue(name, f, nu, z)
			if reason != "" && env.liftErr == "" {
				env.liftErr = reason
			}
			return result(v, reason == "")
		}
		if name != "gammainc" && !isUpperGammaSpelling(n.Callee.Name) {
			return rsBigDual{}, false, false
		}
		s, ok := constant(n.Args[0])
		if !ok || s.im.Sign() != 0 {
			return rsBigDual{}, true, false
		}
		z, ok := constant(n.Args[1])
		if !ok {
			return rsBigDual{}, true, false
		}
		return result(bigGammaUpper(s.re, z, rsBigPrec))
	}
	return rsBigDual{}, false, false
}
