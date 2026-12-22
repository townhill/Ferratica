package polynomial

// 256-bit counterpart of inverse_function_cuts.go (Ferratica-1n986): the inverse trigonometric and
// hyperbolic functions of the extended evaluator (rsBigEnv) read an argument that lies EXACTLY on a cut
// by counter-clockwise continuity, by the table of inverse_function_cuts.go (Kahan, "Branch Cuts for
// Complex Elementary Functions", 1987; project decision 2026-11-07; NIST Handbook 4.23(ii), 4.37(ii) say
// only "two-valued on the cuts"):
//
//	asin, acos, atanh   [1, inf): BELOW      (-inf, -1]: ABOVE
//	acosh               (-inf, 1]: ABOVE
//	atan, asinh         [i, i*inf): the RIGHT    (-i*inf, -i]: the LEFT
//
// Before this the lifted atan, asin and acos took math/cmplx's value at the nearest complex128 (ABOVE on
// both real rays, LEFT on both imaginary rays), bigAtanh the ABOVE value of its quotient form on [1, inf),
// and bigAsinh the conjugate-symmetric RIGHT value on (-i*inf, -i], so the 256-bit recheck contradicted the
// float64 evaluators on a cut.
//
// ON A CUT the value is built from the exact logarithm kernel, so it is exact at the working precision (not
// lifted: it is not jittered and does not advance env.liftSeq):
//
//	asin z  = -i log(i z + sqrt(1 - z^2))             acos z = pi/2 - asin z
//	atanh z = (log(1 + z) - log(1 - z))/2             atan z = (log(1 + i z) - log(1 - i z))/(2 i)
//	asinh   = bigAsinh from above (the RIGHT value), and -asinh(-z) on (-i*inf, -i]
//
// with the principal logarithm and square root closed on the top of their cuts, the definitions Mathematica
// uses (asin and acos use the same logarithm form OFF the cuts as well, RUBI batch 24; atan stays lifted there); each of these takes the counter-clockwise value on the rays it is applied to (checked against the
// float64 helper cmplxInverseCCW in inverse_cut_highprec_1n986_test.go). Cut membership is read from the
// big.Float parts themselves (Sign, Cmp against 1), never through float64, and the sign of a zero part is
// never read: big.Float.Sign is 0 for +0 and -0 alike, rsBigSqrt and rsKAtan2 read a zero imaginary part as
// +0 (the closed-on-top sheet, Corless-Jeffrey 1996, p.28), and rsBigRoot seeds with c128, which forces +0.
// So a negated constant (-1 is (-1, -0) in float64) cannot flip a sqrt, log or power here.
//
// VALUE AND DERIVATIVE ARE ONE BRANCH. On a cut the derivative factor is computed from the returned exact
// value (1/cos v, -1/sin v, 1/cosh v, 1/sinh v), as in cmplxInverseFunction. Off the cuts the factor stays
// the exact algebraic one (1/sqrt(1-z^2) and so on) that does not depend on a lifted value: computing it as
// 1/cos of a LIFTED asin would cost the factor its 256-bit accuracy.

import (
	"math/big"
)

// rsBigInverseName is the canonical short name (asin, acos, atan, asinh, acosh, atanh) of an inverse
// function spelled either way.
func rsBigInverseName(name string) string {
	switch name {
	case "arcsin":
		return "asin"
	case "arccos":
		return "acos"
	case "arctan":
		return "atan"
	case "arcsinh":
		return "asinh"
	case "arccosh":
		return "acosh"
	case "arctanh":
		return "atanh"
	}
	return name
}

// rsBigAboveOne reports f > 1 and rsBigBelowMinusOne f < -1, read from the big.Float itself.
func rsBigAboveOne(f *big.Float) bool { return f.Cmp(rsBFloat().SetInt64(1)) > 0 }

func rsBigBelowMinusOne(f *big.Float) bool { return f.Cmp(rsBFloat().SetInt64(-1)) < 0 }

func rsBigHalf(a rsBigComplex) rsBigComplex {
	return rsBigScale(a, rsBFloat().SetFloat64(0.5))
}

// rsBigHalfPi is pi/2 at the working precision as a real rsBigComplex.
func rsBigHalfPi() rsBigComplex { return rsBigReal(rsRound(rsTransConsts().halfPi)) }

// bigAsinLog is asin z = -i log(i z + sqrt(1 - z^2)), the principal-branch definition that takes the
// counter-clockwise value on both real rays.
func (env *rsBigEnv) bigAsinLog(z rsBigComplex) (rsBigComplex, bool) {
	iz := rsBigComplex{rsBFloat().Neg(z.im), z.re}
	root := rsBigSqrt(rsBigSub(rsBigOne(), rsBigMul(z, z)))
	l, ok := env.bigLog(rsBigAdd(iz, root))
	if !ok {
		return rsBigComplex{}, false
	}
	return rsBigComplex{l.im, rsBFloat().Neg(l.re)}, true // -i * l
}

// bigAtanhLogs is atanh z = (log(1 + z) - log(1 - z))/2.
func (env *rsBigEnv) bigAtanhLogs(z rsBigComplex) (rsBigComplex, bool) {
	l1, ok1 := env.bigLog(rsBigAdd(rsBigOne(), z))
	l2, ok2 := env.bigLog(rsBigSub(rsBigOne(), z))
	if !ok1 || !ok2 {
		return rsBigComplex{}, false
	}
	return rsBigHalf(rsBigSub(l1, l2)), true
}

// bigAtanLogs is atan z = (log(1 + i z) - log(1 - i z))/(2 i).
func (env *rsBigEnv) bigAtanLogs(z rsBigComplex) (rsBigComplex, bool) {
	iz := rsBigComplex{rsBFloat().Neg(z.im), z.re}
	l1, ok1 := env.bigLog(rsBigAdd(rsBigOne(), iz))
	l2, ok2 := env.bigLog(rsBigSub(rsBigOne(), iz))
	if !ok1 || !ok2 {
		return rsBigComplex{}, false
	}
	d := rsBigSub(l1, l2)
	return rsBigHalf(rsBigComplex{d.im, rsBFloat().Neg(d.re)}), true // d * (-i/2)
}

// bigInverse returns the principal inverse function name (asin, acos, atan, asinh, acosh or atanh) at z and
// its derivative factor f'(z), reading z exactly on a cut by counter-clockwise continuity (see the top of
// this file). ok=false is a decline: a pole, a kernel out of range, or a branch point, except that an
// evaluator of values only (valueKernels) gets the value at an algebraic branch point.
func (env *rsBigEnv) bigInverse(name string, z rsBigComplex) (value, factor rsBigComplex, ok bool) {
	realRay := z.im.Sign() == 0 && (rsBigAboveOne(z.re) || rsBigBelowMinusOne(z.re))
	imagRay := z.re.Sign() == 0 && (rsBigAboveOne(z.im) || rsBigBelowMinusOne(z.im))
	onCut := false // the value is the exact counter-clockwise value, and the factor is taken from it
	switch name {
	case "asin", "acos":
		if realRay {
			s, okLog := env.bigAsinLog(z)
			if !okLog {
				return rsBigComplex{}, rsBigComplex{}, false
			}
			value, onCut, ok = s, true, true
			if name == "acos" {
				value = rsBigSub(rsBigHalfPi(), s)
			}
		} else {
			// Off the cuts the logarithm form is the principal value as well (NIST Handbook 4.23.19;
			// acos = pi/2 - asin, 4.23.16), so it is computed at the working precision instead of being
			// lifted from complex128: the lift's 1e-16 error, amplified by the cancellation of an answer
			// with large coefficients, kept the 256-bit recheck of a correct answer inconclusive (RUBI
			// batch 24, 5.1.2 row 68). On the upper half-plane i z + sqrt(1 - z^2) cancels (z = i y:
			// sqrt(1 + y^2) - y), so the odd symmetry asin z = -asin(-z), valid off the cuts, is used there.
			var s rsBigComplex
			if z.im.Sign() > 0 {
				var r rsBigComplex
				if r, ok = env.bigAsinLog(rsBigNeg(z)); ok {
					s = rsBigNeg(r)
				}
			} else {
				s, ok = env.bigAsinLog(z)
			}
			value = s
			if ok && name == "acos" {
				value = rsBigSub(rsBigHalfPi(), s)
			}
		}
	case "atan":
		if imagRay {
			value, ok = env.bigAtanLogs(z)
		} else {
			value, ok = env.lift(z, cmplxAtan)
		}
	case "atanh":
		if realRay {
			value, ok = env.bigAtanhLogs(z)
		} else {
			value, ok = env.bigAtanh(z)
		}
	case "asinh":
		switch {
		case imagRay && z.im.Sign() < 0:
			// (-i*inf, -i]: from the left, the negation of the right value of -z on [i, i*inf).
			var r rsBigComplex
			r, ok = env.bigAsinh(rsBigNeg(z))
			value, onCut = rsBigNeg(r), true
		case imagRay:
			value, ok = env.bigAsinh(z)
			onCut = true
		default:
			value, ok = env.bigAsinh(z)
		}
	case "acosh":
		value, ok = env.bigAcosh(z) // ABOVE on all of (-inf, 1], the convention of bigAcosh itself
		onCut = z.im.Sign() == 0 && z.re.Cmp(rsBFloat().SetInt64(1)) < 0
	default:
		return rsBigComplex{}, rsBigComplex{}, false
	}
	if !ok {
		return rsBigComplex{}, rsBigComplex{}, false
	}
	if onCut {
		if f, okF := rsBigFactorFromValue(name, z, value); okF {
			return value, f, true
		}
	}
	factor, ok = rsBigAlgebraicFactor(name, z)
	if !ok {
		if env.valueKernels {
			// An algebraic branch point, such as arcsin at 1: the function has a value there and only
			// its derivative does not exist. The evaluator of evalf binds every symbol as a constant,
			// so the factor multiplies zero. (At a logarithmic branch point, atanh at 1, the value
			// itself failed above.)
			return value, rsBigReal(rsBFloat()), true
		}
		return rsBigComplex{}, rsBigComplex{}, false
	}
	return value, factor, true
}

// rsBigFactorFromValue is f'(z) computed from the value v = f(z): 1/cos v for asin, -1/sin v for acos,
// 1/cosh v for asinh and 1/sinh v for acosh. atan and atanh have the rational factors 1/(1+z^2) and
// 1/(1-z^2), which do not depend on the side. ok=false when the trigonometric kernel is out of range or
// the denominator is zero: the caller then uses the algebraic factor, which on a cut is the same number.
func rsBigFactorFromValue(name string, z, v rsBigComplex) (rsBigComplex, bool) {
	switch name {
	case "asin":
		_, c, ok := rsBigExactSinCos(v)
		if !ok {
			return rsBigComplex{}, false
		}
		return rsBigDiv(rsBigOne(), c)
	case "acos":
		s, _, ok := rsBigExactSinCos(v)
		if !ok {
			return rsBigComplex{}, false
		}
		f, okDiv := rsBigDiv(rsBigOne(), s)
		return rsBigNeg(f), okDiv
	case "asinh":
		_, c, ok := rsBigExactSinhCosh(v)
		if !ok {
			return rsBigComplex{}, false
		}
		return rsBigDiv(rsBigOne(), c)
	case "acosh":
		s, _, ok := rsBigExactSinhCosh(v)
		if !ok {
			return rsBigComplex{}, false
		}
		return rsBigDiv(rsBigOne(), s)
	}
	return rsBigAlgebraicFactor(name, z)
}

// rsBigAlgebraicFactor is f'(z) as an exact algebraic function of z (principal square roots).
func rsBigAlgebraicFactor(name string, z rsBigComplex) (rsBigComplex, bool) {
	one := rsBigOne()
	zz := rsBigMul(z, z)
	switch name {
	case "asin":
		return rsBigDiv(one, rsBigSqrt(rsBigSub(one, zz)))
	case "acos":
		f, ok := rsBigDiv(one, rsBigSqrt(rsBigSub(one, zz)))
		if !ok { // the branch points: f has no components to negate
			return rsBigComplex{}, false
		}
		return rsBigNeg(f), true
	case "asinh":
		return rsBigDiv(one, rsBigSqrt(rsBigAdd(one, zz)))
	case "acosh":
		return rsBigDiv(one, rsBigMul(rsBigSqrt(rsBigSub(z, one)), rsBigSqrt(rsBigAdd(z, one))))
	case "atan":
		return rsBigDiv(one, rsBigAdd(one, zz))
	case "atanh":
		return rsBigDiv(one, rsBigSub(one, zz))
	}
	return rsBigComplex{}, false
}
