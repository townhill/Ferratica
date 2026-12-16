package polynomial

// On-cut values of the inverse trigonometric and hyperbolic functions in complex128
// (Ferratica-bmhw9).
//
// THE CONVENTION. NIST Handbook 4.23(ii) and 4.37(ii) call these functions "two-valued on the cuts" and
// give no on-cut value, so it is a project decision (2026-11-07): the value ON a cut is the limit from
// the side reached by circling the segment's finite branch point COUNTER-CLOCKWISE (Kahan, "Branch Cuts
// for Complex Elementary Functions", 1987; Mathematica's ArcSin[2] = pi/2 - 1.317i). sqrt and log,
// closed on the top of their cut (Corless-Jeffrey 1996, p.28), are the same rule, so nothing changes for
// them. With u = x + i*y:
//
//	function          cut                 value on the cut is the limit from
//	arcsin, arccos    [1, inf)            BELOW  (y -> 0-)
//	arcsin, arccos    (-inf, -1]          ABOVE  (y -> 0+)
//	arctanh           [1, inf)            BELOW
//	arctanh           (-inf, -1]          ABOVE
//	arccosh           (-inf, 1]           ABOVE
//	arctan, arcsinh   [i, i*inf)          the RIGHT (x -> 0+)
//	arctan, arcsinh   (-i*inf, -i]        the LEFT  (x -> 0-)
//
// The six functions with a FINITE cut segment are defined through the reciprocal, as Mathematica does:
// arcsec u = arccos(1/u), arccsc u = arcsin(1/u), arccot u = arctan(1/u), arcsech u = arccosh(1/u),
// arccsch u = arcsinh(1/u), arccoth u = arctanh(1/u) (NIST 4.23.7-4.23.9, 4.37.7-4.37.9). The reciprocal
// of an exact real (or exact imaginary) u is read as that exact number (cmplxReciprocalExact), and the
// base function's reading above is applied to it: arcsec(1/2) = arccos(2) = +1.317i.
//
// WHY IT NEEDS A HELPER. math/cmplx reads the sign of a zero part, and only partly. Measured at
// u = x +- 0i (or +-0 + iy) against u +- 1e-12 on every segment of the table:
//
//	Asin, Acos, Acosh (on (-inf,-1]) and Asinh honour the sign of the zero part;
//	Acosh on (-1, 1) returns the ABOVE value for +0 (the one wanted) but is not sign-consistent for -0;
//	Atanh returns the ABOVE value for BOTH signs of the zero imaginary part;
//	Atan returns the LEFT value for BOTH signs of the zero real part (reducePi lands on -pi/2).
//
// cmplxInverseCCW therefore gives the zero part the sign of the wanted side before calling math/cmplx
// where it is honoured (asin, acos, acosh, asinh), and builds the two functions that are not from their
// closed forms on the cut: atanh(x) = atanh(1/x) -+ i*pi/2 (x > 1, x < -1) and
// atan(iy) = +-pi/2 + i*atanh(1/y) (y > 1, y < -1). Everywhere off a cut it is math/cmplx unchanged, except
// that atan and atanh are finite where math/cmplx returns NaN for a finite argument, and take the principal
// sheet where math/cmplx's far field does not (cmplxAtan below).
//
// VALUE AND DERIVATIVE ARE THE SAME BRANCH. cmplxInverseFunction takes the derivative's sign from the
// returned value (cos v for arcsin, ...), so the pair is always one analytic branch even where the evaluator's
// own principal square root would have taken the other side. The derivative itself stays the algebraic
// 1/sqrt(1-u^2) and so on: computed as 1/cos v it would inherit the digits math/cmplx loses in v at large |u|.
// For the same reason the values on the cut segments where math/cmplx is inaccurate (asin and acos on
// (-inf, -1], acosh on (-inf, 1], asinh on (-i*inf, -i]) are evaluated through an exact symmetry or a real
// function on the accurate side.

import (
	"math"
	"math/cmplx"
)

// cmplxInverseCCW evaluates the principal asin, acos, atan, asinh, acosh or atanh at u, reading a u that
// lies exactly on a cut by counter-clockwise continuity (see the table above). name is one of those six.
// u is read after canonicalisation of its zero parts, so the sign of a zero in u never decides the side.
func cmplxInverseCCW(name string, u complex128) complex128 {
	re, im := real(u), imag(u)
	negativeZero := math.Copysign(0, -1)
	switch name {
	case "asin", "acos":
		if im == 0 && re > 1 {
			u = complex(re, negativeZero) // [1, inf): from below
		} else if im == 0 && re < -1 {
			// (-inf, -1]: from above. math/cmplx loses digits there (1e-11 relative at x = -1e3, 5e-7 at
			// -1e6, an infinite value at -1e8) but is accurate on [1, inf) from below, and the functions are
			// odd about 0 and 1/2 pi: asin(x + i0) = -asin(-x - i0) and acos(x + i0) = pi - acos(-x - i0). Both
			// were compared with the 256-bit values at |x| from 1e3 to 1e8.
			if name == "asin" {
				return -cmplx.Asin(complex(-re, negativeZero))
			}
			v := cmplx.Acos(complex(-re, negativeZero))
			return complex(math.Pi-real(v), -imag(v))
		}
		if name == "asin" {
			return cmplx.Asin(u)
		}
		return cmplx.Acos(u)
	case "acosh":
		if im == 0 && re < 1 {
			// (-inf, 1]: from above, in real functions: acosh(x + i0) = i acos(x) on (-1, 1) and
			// acosh(-x) + i pi on (-inf, -1] (math/cmplx loses the same digits here as for asin).
			if re > -1 {
				return complex(0, math.Acos(re))
			}
			return complex(math.Acosh(-re), math.Pi)
		}
		return cmplx.Acosh(u)
	case "asinh":
		if re == 0 && im > 1 {
			u = complex(0, im) // [i, i*inf): from the right
		} else if re == 0 && im < -1 {
			// (-i*inf, -i]: from the left, which math/cmplx evaluates inaccurately (1e-11 relative at |y| = 1e3,
			// infinite at 1e8) while the right side of [i, i*inf) is accurate: asinh is odd, so the left
			// value at z is minus the right value at -z.
			return -cmplx.Asinh(complex(0, -im))
		}
		return cmplx.Asinh(u)
	case "atanh":
		if im == 0 && math.Abs(re) > 1 {
			// [1, inf) from below, (-inf, -1] from above; math/cmplx does not read the sign here.
			return complex(math.Atanh(1/re), -math.Copysign(math.Pi/2, re))
		}
		return cmplxAtanh(u)
	case "atan":
		if re == 0 && math.Abs(im) > 1 {
			// [i, i*inf) from the right, (-i*inf, -i] from the left; math/cmplx returns the LEFT value on
			// both rays.
			return complex(math.Copysign(math.Pi/2, im), math.Atanh(1/im))
		}
		return cmplxAtan(u)
	}
	return cmplx.NaN()
}

// cmplxReciprocalExact is 1/u, except that an exact real u gives the exact real 1/u and an exact
// imaginary u the exact imaginary 1/u, each with a +0 zero part. A Go complex division returns -0 for a
// negative real u and +0 for a positive one, which would put the reciprocal on opposite sides of a cut
// for no reason but the sign of u.
func cmplxReciprocalExact(u complex128) complex128 {
	switch {
	case imag(u) == 0 && real(u) != 0:
		return complex(1/real(u), 0)
	case real(u) == 0 && imag(u) != 0:
		return complex(0, -1/imag(u))
	}
	return 1 / u
}

// cmplxInverseBase maps one of the twelve canonical names to the base function of cmplxInverseCCW and
// the argument it is applied to: itself and u for asin, acos, atan, asinh, acosh, atanh; arccos, arcsin,
// arctan, arccosh, arcsinh, arctanh and the exact reciprocal of u for asec, acsc, acot, asech, acsch, acoth.
func cmplxInverseBase(name string, u complex128) (string, complex128) {
	switch name {
	case "asec":
		return "acos", cmplxReciprocalExact(u)
	case "acsc":
		return "asin", cmplxReciprocalExact(u)
	case "acot":
		return "atan", cmplxReciprocalExact(u)
	case "asech":
		return "acosh", cmplxReciprocalExact(u)
	case "acsch":
		return "asinh", cmplxReciprocalExact(u)
	case "acoth":
		return "atanh", cmplxReciprocalExact(u)
	}
	return name, u
}

// cmplxInverseValue is f(u) for f one of the twelve canonical names (asin, acos, atan, asinh, acosh,
// atanh, asec, acsc, acot, asech, acsch, acoth), read on the counter-clockwise branch of cmplxInverseCCW.
func cmplxInverseValue(name string, u complex128) complex128 {
	base, arg := cmplxInverseBase(name, u)
	return cmplxInverseCCW(base, arg)
}

// cmplxSignedLike is s or -s, whichever points the way of implied: for s and implied equal up to a sign
// (cos(asin u) and sqrt(1-u^2), say) it picks the one that matches.
func cmplxSignedLike(s, implied complex128) complex128 {
	if cmplx.IsNaN(implied) || cmplx.IsInf(implied) {
		return s // a value out of math/cmplx's range implies nothing: keep the principal root
	}
	if real(s)*real(implied)+imag(s)*imag(implied) < 0 {
		return -s
	}
	return s
}

// cmplxInverseFunction returns f(u) and f'(u) for the twelve canonical names. The derivative is the ALGEBRAIC
// one, exactly as it was before the counter-clockwise convention (1/sqrt(1-u^2) for asin and so on, so it keeps
// its full accuracy at any |u|), with its SIGN taken from the value: the square root s is the principal one,
// and f' = 1/s' with s' = s or -s, whichever matches what the returned value v implies. Computing the
// derivative as 1/cos v and the like instead loses the digits math/cmplx loses in v (8.6e-9 relative at
// u = -1e4, infinite at -1e8). Value and derivative are one branch because
//
//	cos(asin u)^2 = 1-u^2     sin(acos u)^2 = 1-u^2     cosh(asinh u)^2 = 1+u^2     sinh(acosh u)^2 = (u-1)(u+1)
//
// fix the root up to exactly a sign, which the value decides:
//
//	asin' = 1/s, s ~ cos v      acos' = -1/s, s ~ sin v      asinh' = 1/s, s ~ cosh v      acosh' = 1/s, s ~ sinh v
//
// The functions with a finite cut are the base function at w = 1/u, with f'(u) = f_base'(w) * dw/du and
// dw/du = -1/u^2 (arcsec: -dw/s with s ~ sin v, arcsech: dw/s with s ~ sinh v, and so on). atan, atanh, acot and
// acoth have rational derivatives that do not depend on the side. The caller guards the branch points and
// poles (a zero denominator here is Inf or NaN).
func cmplxInverseFunction(name string, u complex128) (value, derivative complex128) {
	v := cmplxInverseValue(name, u)
	switch name {
	case "asin":
		return v, 1 / cmplxSignedLike(cmplx.Sqrt(1-u*u), cmplx.Cos(v))
	case "acos":
		return v, -1 / cmplxSignedLike(cmplx.Sqrt(1-u*u), cmplx.Sin(v))
	case "atan":
		return v, 1 / (1 + u*u)
	case "asinh":
		return v, 1 / cmplxSignedLike(cmplx.Sqrt(1+u*u), cmplx.Cosh(v))
	case "acosh":
		return v, 1 / cmplxSignedLike(cmplx.Sqrt(u-1)*cmplx.Sqrt(u+1), cmplx.Sinh(v))
	case "atanh", "acoth":
		return v, 1 / (1 - u*u)
	}
	// The finite-cut functions: f(u) = base(w), w = 1/u.
	w := cmplxReciprocalExact(u)
	dw := -1 / (u * u)
	switch name {
	case "acot":
		return v, dw / (1 + w*w)
	case "asec":
		return v, -dw / cmplxSignedLike(cmplx.Sqrt(1-w*w), cmplx.Sin(v))
	case "acsc":
		return v, dw / cmplxSignedLike(cmplx.Sqrt(1-w*w), cmplx.Cos(v))
	case "asech":
		return v, dw / cmplxSignedLike(cmplx.Sqrt(w-1)*cmplx.Sqrt(w+1), cmplx.Sinh(v))
	case "acsch":
		return v, dw / cmplxSignedLike(cmplx.Sqrt(1+w*w), cmplx.Cosh(v))
	}
	return cmplx.NaN(), cmplx.NaN()
}

// cmplxAtan is the principal arctangent: math/cmplx.Atan, except where math/cmplx returns NaN or the wrong
// sheet for a finite argument OFF the cuts (Ferratica-bmhw9 follow-up). cmplx.Atan (a port of Cephes
// catan) computes
//
//	a = 1 - x^2 - y^2      Re atan = reducePi(atan2(2x, a)/2)
//	b = x^2 + (y-1)^2      Im atan = log((x^2 + (y+1)^2)/b)/4
//
// and fails at four kinds of point where the function is analytic:
//
//   - a == 0, the whole unit circle |u| = 1: NaN. arctan is analytic there except at +-i, and atan2(2x, 0) is
//     +-pi/2, so Re atan = +-pi/4 exactly as the formula says. Which unit-circle points round to a == 0 is an
//     accident of rounding: 1/(-0.6 - 0.8i) = -0.5999999999999999 + 0.8i does, -0.6 + 0.8i does not.
//   - b == 0 with x != 0, x^2 underflowing next to the branch point i (u = 1e-200 + i): NaN. The value is
//     finite: Im atan ~ log(2/|x|)/2.
//   - x^2 or y^2 overflowing (|x| or |y| above 1.3e154, as in 1e308 + i): the quotient is Inf/Inf, NaN.
//   - |u| above about 1e16 with x > 0: atan2(2x, a)/2 rounds to the float pi/2, which reducePi takes to
//     -pi/2, so cmplx.Atan(1e20 + 1e20i) = -1.5707963267948968: finite, and wrong by pi. Well before that
//     the quotient form has lost the imaginary part to cancellation (cmplx.Atan(1e9 + i) has Im = 0 for 1e-18).
//
// The first two are repaired by evaluating the same two formulas directly where math/cmplx returned NaN, the
// moduli through math.Hypot so that x^2 cannot underflow. They follow from atan u = (log(1 + i u) -
// log(1 - i u))/(2i), the form the 256-bit evaluator uses (rootsum_highprec_inverse_cuts.go):
// (1 + i u) * conj(1 - i u) = a + 2ix, whose argument is the difference of the two arguments off the cuts,
// and |1 +- i u|^2 = x^2 + (1 -+ y)^2.
//
// The last two are the far field, |u| > cmplxAtanFarModulus = 1e8, where the expansion at infinity
//
//	atan u = +-pi/2 - 1/u + 1/(3 u^3) - ...      (the sign that of x),      -1/u = (-x + i y)/r^2
//
// is used instead of math/cmplx: the dropped 1/(3u^3) is below 1e-16 of 1/u there, in both parts, so it is
// correctly rounded where the quotient form is not. r^2 is never formed (x/r/r), and beyond 1e150 the parts
// are scaled by 2^-600 first so that r cannot overflow either. A real argument keeps math.Atan.
//
// So for |u| <= 1e8 every value math/cmplx computes is returned bit for bit. On a cut the caller
// (cmplxInverseCCW) has already taken the counter-clockwise value and does not reach here.
func cmplxAtan(u complex128) complex128 {
	const cmplxAtanFarModulus = 1e8
	re, im := real(u), imag(u)
	if im == 0 || math.IsNaN(re) || math.IsNaN(im) || math.IsInf(re, 0) || math.IsInf(im, 0) {
		return cmplx.Atan(u) // real (math.Atan), or not finite: math/cmplx's answer stands
	}
	if r := math.Hypot(re, im); r > cmplxAtanFarModulus {
		x, y, scale := re, im, 1.0
		if r > 1e150 {
			// A part that underflows here is below 1e-143, and its quotient by r^2 > 1e300 is 0 in any case.
			scale = 0x1p-600
			x, y = re*scale, im*scale
			r = math.Hypot(x, y)
		}
		return complex(math.Copysign(math.Pi/2, re)-x/r/r*scale, y/r/r*scale)
	}
	v := cmplx.Atan(u)
	if (!math.IsNaN(real(v)) && !math.IsNaN(imag(v))) || re == 0 {
		return v // re == 0 is the imaginary axis: the segment, or the branch points +-i themselves
	}
	return complex(
		0.5*math.Atan2(2*re, 1-re*re-im*im),
		0.5*(math.Log(math.Hypot(re, im+1))-math.Log(math.Hypot(re, im-1))),
	)
}

// cmplxAtanh is the principal arctanh as math/cmplx defines it, atanh u = -i atan(i u), over cmplxAtan: it
// is finite on the unit circle (away from +-1), where cmplx.Atanh inherits cmplx.Atan's NaN, and on the right
// sheet in the far field.
func cmplxAtanh(u complex128) complex128 {
	z := cmplxAtan(complex(-imag(u), real(u)))
	return complex(imag(z), -real(z))
}
