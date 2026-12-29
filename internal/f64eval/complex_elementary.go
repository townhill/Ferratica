package f64eval

import "math"

// The elementary functions of a complex argument, on the principal branches of evalf (internal/ball), which are
// those of the NIST Handbook (4.2, 4.23, 4.37) with these values on the cuts:
//
//	log, z^a, sqrt, acosh    on the negative axis (acosh: x < 1) the value from above
//	asin, acos, atanh        for x > 1 the value from below, for x < -1 that from above
//	atan, asinh              on i*y, y > 1, the value from the right, for y < -1 that from the left
//	acot, asec, acsc, acoth, asech, acsch are f(1/z), and so have those values at 1/z
//
// A kernel reads a part that is 0 as "on the axis" and gives a part that is 0 on an axis exactly.
//
// THE FORMULAS avoid a step that leaves the range of float64, and the cancellation next to a zero, a pole or a
// branch point: log next to |z| = 1 from |z|^2 - 1 in two float64 numbers; the inverse functions from W. Kahan,
// "Branch cuts for complex elementary functions" (1987), with log1p and asinh of real numbers; f(1/z) from z
// itself, since 1/z is rounded and 1 - 1/z then has no accuracy next to z = 1; and the tangents as one fraction
// whose denominator is a sum of squares.

// cutKind says where a function of one argument jumps.
type cutKind uint8

const (
	cutNone       cutKind = iota
	cutNegative           // the real axis below 0
	cutBelowOne           // the real axis below 1
	cutBeyondOne          // the real axis with |x| > 1
	cutWithinOne          // the real axis with |x| < 1
	cutOutsideOne         // the real axis below 0 and above 1
	cutBeyondI            // the imaginary axis with |y| > 1
	cutWithinI            // the imaginary axis with |y| < 1
	cutRealLine           // somewhere on the real axis, or a function of a real number
)

// open reports an argument z with the errors e, not both 0, that may be on the cut, or on the other side of it, or a
// branch point: there the function has no value, or an infinite derivative.
func (k cutKind) open(z, e complex128) bool {
	x, y, ex, ey := real(z), imag(z), real(e), imag(e)
	switch k {
	case cutNone:
		return false
	case cutBeyondI, cutWithinI:
		x, y, ex, ey = y, x, ey, ex
	}
	if math.Abs(y) > ey {
		return false
	}
	z, e = complex(x, y), complex(ex, ey)
	if k != cutRealLine && covers(z, e, 0) && k != cutBeyondOne && k != cutBeyondI ||
		k != cutRealLine && k != cutNegative && (covers(z, e, 1) || covers(z, e, -1)) {
		return true
	}
	if ey == 0 {
		return false
	}
	switch k {
	case cutNegative:
		return x-ex <= 0
	case cutBelowOne:
		return x-ex <= 1
	case cutBeyondOne, cutBeyondI:
		return math.Abs(x)+ex >= 1
	case cutWithinOne, cutWithinI:
		return math.Abs(x)-ex <= 1
	case cutOutsideOne:
		return x-ex <= 0 || x+ex >= 1
	}
	return true
}

// complexFunctions are the functions of one argument, by lower-case name: those of realFunctions, zeta(s), and
// the parts of a complex number.
var complexFunctions = map[string]complexUnary{
	"sqrt": {kernel: complexSqrt, cut: cutNegative},
	"cbrt": {kernel: complexCbrt, cut: cutNegative},
	"exp":  {kernel: complexExp},
	"log":  {kernel: complexLog, cut: cutNegative},
	"ln":   {kernel: complexLog, cut: cutNegative},
	"sin":  {kernel: complexSin}, "cos": {kernel: complexCos}, "tan": {kernel: complexTan, poles: true},
	"csc": {kernel: complexCsc, poles: true}, "sec": {kernel: complexSec, poles: true}, "cot": {kernel: complexCot, poles: true},
	"sinh": {kernel: complexSinh}, "cosh": {kernel: complexCosh}, "tanh": {kernel: complexTanh, poles: true},
	"csch": {kernel: complexCsch, poles: true}, "sech": {kernel: complexSech, poles: true}, "coth": {kernel: complexCoth, poles: true},
	"asin": {kernel: complexAsin, cut: cutBeyondOne}, "arcsin": {kernel: complexAsin, cut: cutBeyondOne},
	"acos": {kernel: complexAcos, cut: cutBeyondOne}, "arccos": {kernel: complexAcos, cut: cutBeyondOne},
	"atan": {kernel: complexAtan, cut: cutBeyondI}, "arctan": {kernel: complexAtan, cut: cutBeyondI},
	"acot": {kernel: complexAcot, cut: cutWithinI}, "arccot": {kernel: complexAcot, cut: cutWithinI},
	"asec": {kernel: complexAsec, cut: cutWithinOne}, "arcsec": {kernel: complexAsec, cut: cutWithinOne},
	"acsc": {kernel: complexAcsc, cut: cutWithinOne}, "arccsc": {kernel: complexAcsc, cut: cutWithinOne},
	"asinh": {kernel: complexAsinh, cut: cutBeyondI}, "arcsinh": {kernel: complexAsinh, cut: cutBeyondI},
	"acosh": {kernel: complexAcosh, cut: cutBelowOne}, "arccosh": {kernel: complexAcosh, cut: cutBelowOne},
	"atanh": {kernel: complexAtanh, cut: cutBeyondOne}, "arctanh": {kernel: complexAtanh, cut: cutBeyondOne},
	"acoth": {kernel: complexAcoth, cut: cutWithinOne}, "arccoth": {kernel: complexAcoth, cut: cutWithinOne},
	"asech": {kernel: complexAsech, cut: cutOutsideOne}, "arcsech": {kernel: complexAsech, cut: cutOutsideOne},
	"acsch": {kernel: complexAcsch, cut: cutWithinI}, "arccsch": {kernel: complexAcsch, cut: cutWithinI},

	"abs": {kernel: modulusKernel, parts: modulusError}, "modulus": {kernel: modulusKernel, parts: modulusError},

	"re": {kernel: realKernel, parts: realError}, "im": {kernel: imagKernel, parts: imagError},
	"conj": {kernel: conjKernel, parts: conjError}, "conjugate": {kernel: conjKernel, parts: conjError},
	"arg": {kernel: argKernel, parts: argError, cut: cutNegative},

	// The functions with a step: of a real number, but floor and ceil take the real part, as in evalf.
	"sign": {step: sign, cut: cutRealLine}, "sgn": {step: sign, cut: cutRealLine},
	"heaviside": {step: heaviside, cut: cutRealLine},
	"round":     {step: math.RoundToEven, cut: cutRealLine},
	"trunc":     {step: math.Trunc, cut: cutRealLine},
	"frac":      {step: realFrac, cut: cutRealLine},
	"floor":     {step: math.Floor, ofRealPart: true},
	"ceil":      {step: math.Ceil, ofRealPart: true}, "ceiling": {step: math.Ceil, ofRealPart: true},

	// The special functions (complex_special.go): without a kernel they are evaluated by evalf. Those without a cut are the
	// entire and the meromorphic ones.
	"erf": {kernel: complexErf, special: true}, "erfc": {kernel: complexErfc, special: true},
	"erfi": {kernel: complexErfi, special: true}, "fresnels": {}, "fresnelc": {}, "si": {}, "shi": {},
	"gamma":     {kernel: complexGamma, special: true, poles: true},
	"factorial": {kernel: complexFactorial, special: true, poles: true},
	"zeta":      {kernel: complexZeta, special: true, poles: true},
	"digamma":   {poles: true}, "psi": {poles: true},
	"ei": {cut: cutNegative}, "li": {cut: cutBelowOne}, "ci": {cut: cutNegative}, "chi": {cut: cutNegative},
	"loggamma": {kernel: complexLogGamma, special: true, cut: cutNegative},
	"lngamma":  {kernel: complexLogGamma, special: true, cut: cutNegative},
	"li2":      {cut: cutRealLine}, "li_2": {cut: cutRealLine}, "dilog": {cut: cutRealLine}, "dilogarithm": {cut: cutRealLine},
	"lambertw": {cut: cutNegative}, "lambert_w": {cut: cutNegative}, "productlog": {cut: cutNegative},
}

func modulusKernel(z complex128) complex128 { return number(complexAbs(z), 0) }

func modulusError(z, e complex128) complex128 {
	return complex(real(e)+imag(e)+4*unitRoundoff*complexAbs(z), 0)
}

func realKernel(z complex128) complex128 { return complex(real(z), 0) }
func imagKernel(z complex128) complex128 { return complex(imag(z), 0) }
func conjKernel(z complex128) complex128 { return plus(complex(real(z), -imag(z))) }

func realError(_, e complex128) complex128 { return complex(real(e), 0) }
func imagError(_, e complex128) complex128 { return complex(imag(e), 0) }
func conjError(_, e complex128) complex128 { return e }

// argKernel is the argument of z, which 0 does not have.
func argKernel(z complex128) complex128 {
	if z == 0 {
		return noValue
	}
	return complex(argument(z), 0)
}

func argError(z, e complex128) complex128 {
	return complex(size1(e)/complexAbs(z)+4*unitRoundoff*math.Abs(argument(z)), 0)
}

func complexAbs(z complex128) float64 {
	switch {
	case imag(z) == 0:
		return math.Abs(real(z))
	case real(z) == 0:
		return math.Abs(imag(z))
	}
	return math.Hypot(real(z), imag(z))
}

// argument is the argument in (-pi, pi], pi on the negative real axis.
func argument(z complex128) float64 {
	angle := math.Atan2(imag(z)+0, real(z)+0)
	if imag(z) < 0 && angle > 0 {
		return -angle // math.Atan2 has pi where y/x falls below float64
	}
	return angle
}

// logAbs is ln|z| for z != 0.
func logAbs(z complex128) float64 {
	a, b := math.Abs(real(z)), math.Abs(imag(z))
	if a < b {
		a, b = b, a
	}
	if b == 0 {
		return realLog(a)
	}
	if a > 0.5 && a < 1.5 {
		p, pe := twoProd(a, a)
		q, qe := twoProd(b, b)
		if p+q > 0.5 && p+q < 2 {
			s, e := twoSum(p-1, q) // p - 1 is exact, or p < 1/2 and nothing cancels
			return 0.5 * math.Log1p(s+(e+pe+qe))
		}
	}
	if a > 0x1p1000 || a < 0x1p-1000 {
		_, k := math.Frexp(a)
		return realLog(math.Hypot(math.Ldexp(a, -k), math.Ldexp(b, -k))) + float64(k)*math.Ln2
	}
	return math.Log(math.Hypot(a, b))
}

func complexLog(z complex128) complex128 {
	if z == 0 {
		return lostValue
	}
	return number(logAbs(z), argument(z))
}

func complexSqrt(z complex128) complex128 {
	x, y := real(z), imag(z)
	if y == 0 {
		if x < 0 {
			return complex(0, math.Sqrt(-x))
		}
		return complex(math.Sqrt(x)+0, 0)
	}
	scale := 1.0
	if m := math.Max(math.Abs(x), math.Abs(y)); m > 0x1p1000 {
		x, y, scale = x*0x1p-100, y*0x1p-100, 0x1p50
	} else if m < 0x1p-900 {
		x, y, scale = x*0x1p200, y*0x1p200, 0x1p-100
	}
	t := math.Sqrt(0.5 * (math.Abs(x) + math.Hypot(x, y)))
	u := 0.5 * y / t
	if x >= 0 {
		return complex(t*scale, u*scale+0)
	}
	return complex(math.Abs(u)*scale, math.Copysign(t, y)*scale)
}

func complexCbrt(z complex128) complex128 {
	if z == 0 {
		return 0
	}
	if size := complexAbs(z); !math.IsInf(size, 1) {
		return polar(math.Cbrt(size), argument(z)/3)
	}
	return 2 * polar(math.Cbrt(complexAbs(z/8)), argument(z)/3)
}

// expTimes is e^x*c for |c| <= 1.
func expTimes(x, c float64) float64 {
	if x > 700 || x < -700 {
		half := math.Exp(0.5 * x)
		return half * c * half
	}
	return math.Exp(x) * c
}

func complexExp(z complex128) complex128 {
	x, y := real(z), imag(z)
	if y == 0 {
		return number(realExp(x), 0)
	}
	return number(expTimes(x, Cos(y)), expTimes(x, Sin(y)))
}

// largeHyperbolic is the size from which cosh and |sinh| are e^|x|/2 to float64, e^(-2|x|) being below 2^-60.
const largeHyperbolic = 21

// coshSinhTimes is cosh(x)*c and sinh(x)*s for |c|, |s| <= 1.
func coshSinhTimes(x, c, s float64) (cosh, sinh float64) {
	if a := math.Abs(x); a > largeHyperbolic {
		return expTimes(a-1, 0.5*math.E*c), math.Copysign(1, x) * expTimes(a-1, 0.5*math.E*s)
	}
	return math.Cosh(x) * c, math.Sinh(x) * s
}

// sin(x+iy) = sin x cosh y + i cos x sinh y, cos(x+iy) = cos x cosh y - i sin x sinh y (NIST 4.21.37, 4.21.38),
// sinh z = -i sin(iz), cosh z = cos(iz).
func complexSin(z complex128) complex128 {
	re, im := coshSinhTimes(imag(z), Sin(real(z)), Cos(real(z)))
	return number(re, im)
}

func complexCos(z complex128) complex128 {
	re, im := coshSinhTimes(imag(z), Cos(real(z)), Sin(real(z)))
	return number(re, -im)
}

func complexSinh(z complex128) complex128 {
	im, re := coshSinhTimes(real(z), Sin(imag(z)), Cos(imag(z)))
	return number(re, im)
}

func complexCosh(z complex128) complex128 {
	re, im := coshSinhTimes(real(z), Cos(imag(z)), Sin(imag(z)))
	return number(re, im)
}

// timesI and overI are i*z and -i*z.
func timesI(z complex128) complex128 { return complex(-imag(z)+0, real(z)+0) }

func overI(z complex128) complex128 { return complex(imag(z)+0, -real(z)+0) }

// complexSech is 1/cosh z. For a large x that is 2e^(-|x|)/(cos y ± i sin y).
func complexSech(z complex128) complex128 {
	x, y := real(z), imag(z)
	if math.Abs(x) > largeHyperbolic {
		return number(2*expTimes(-math.Abs(x), Cos(y)), -math.Copysign(2, x)*expTimes(-math.Abs(x), Sin(y)))
	}
	return quotient(1, complexCosh(z))
}

// complexCsch is 1/sinh z. For a large x that is ±2e^(-|x|)/(cos y ± i sin y).
func complexCsch(z complex128) complex128 {
	x, y := real(z), imag(z)
	if z == 0 {
		return lostValue
	}
	if math.Abs(x) > largeHyperbolic {
		return number(math.Copysign(2, x)*expTimes(-math.Abs(x), Cos(y)), -2*expTimes(-math.Abs(x), Sin(y)))
	}
	return quotient(1, complexSinh(z))
}

func complexSec(z complex128) complex128 { return complexSech(timesI(z)) }

// csc z = 1/sin z = i/sinh(iz).
func complexCsc(z complex128) complex128 {
	if v := complexCsch(timesI(z)); isFinite(v) {
		return timesI(v)
	} else {
		return v
	}
}

// complexTanh is (sinh x cosh x + i sin y cos y)/(sinh^2 x + cos^2 y).
func complexTanh(z complex128) complex128 {
	x, y := real(z), imag(z)
	s, c := Sin(y), Cos(y)
	if math.Abs(x) > largeHyperbolic {
		return number(math.Copysign(1, x), 4*s*expTimes(-2*math.Abs(x), c))
	}
	sh := math.Sinh(x)
	n := sh*sh + c*c
	return number(sh*math.Cosh(x)/n, s*c/n)
}

// complexCoth is (sinh x cosh x - i sin y cos y)/(sinh^2 x + sin^2 y).
func complexCoth(z complex128) complex128 {
	if z == 0 {
		return lostValue
	}
	x, y := real(z), imag(z)
	s, c := Sin(y), Cos(y)
	if math.Abs(x) > largeHyperbolic {
		return number(math.Copysign(1, x), -4*s*expTimes(-2*math.Abs(x), c))
	}
	if math.Abs(x) < 0x1p-400 && math.Abs(s) < 0x1p-400 {
		return quotient(1, z)
	}
	sh := math.Sinh(x)
	n := sh*sh + s*s
	return number(sh*math.Cosh(x)/n, -s*c/n)
}

func complexTan(z complex128) complex128 { return overI(complexTanh(timesI(z))) }

// cot z = i*coth(iz).
func complexCot(z complex128) complex128 {
	if v := complexCoth(timesI(z)); isFinite(v) {
		return timesI(v)
	} else {
		return v
	}
}

// ---- inverse functions ----

// hugeArgument is where 1 - w^2 is -w^2 to float64, and far within the range of the formulas below.
const hugeArgument = 0x1p400

// asinFrom is asin(w) from w, or only its real part, and the principal roots of 1-w and 1+w:
// Re = atan(x/Re(r*s)), Im = asinh(Im(conj(r)*s)) (Kahan 1987).
func asinFrom(x float64, r, s complex128) complex128 {
	return number(math.Atan2(x, productDifference(real(r), real(s), imag(r), imag(s))),
		math.Asinh(productDifference(real(r), imag(s), imag(r), real(s))))
}

// acosFrom is acos(w): Re = 2 atan(Re r/Re s), Im = asinh(Im(conj(s)*r)).
func acosFrom(r, s complex128) complex128 {
	return number(2*math.Atan2(real(r), real(s)), math.Asinh(productDifference(real(s), imag(r), imag(s), real(r))))
}

// hugeAsin is asin(w) for an |w| above hugeArgument given by its logarithm and the direction x + iy.
func hugeAsin(x, y, logSize float64) complex128 {
	im := math.Ln2 + logSize
	if y < 0 || y == 0 && x > 0 {
		im = -im
	}
	return number(math.Atan2(x, math.Abs(y)), im)
}

func hugeAcos(x, y, logSize float64) complex128 {
	im := -(math.Ln2 + logSize)
	if y < 0 || y == 0 && x > 0 {
		im = -im
	}
	return number(math.Atan2(math.Abs(y), x), im)
}

func complexAsin(z complex128) complex128 {
	if size1(z) > hugeArgument || size1(z) == math.Inf(1) {
		return hugeAsin(real(z), imag(z), logAbs(z))
	}
	if size1(z) < 0x1p-30 {
		return z // asin z = z(1 + z^2/6 + ...)
	}
	return asinFrom(real(z), complexSqrt(plus(1-z)), complexSqrt(1+z))
}

func complexAcos(z complex128) complex128 {
	if size1(z) > hugeArgument {
		return hugeAcos(real(z), imag(z), logAbs(z))
	}
	return acosFrom(complexSqrt(plus(1-z)), complexSqrt(1+z))
}

// acosh z: Re = asinh(Re(conj(sqrt(z-1))*sqrt(z+1))), Im = 2 atan(Im sqrt(z-1)/Re sqrt(z+1)) (Kahan 1987).
func acoshFrom(r, s complex128) complex128 {
	return number(math.Asinh(productDifference(real(r), real(s), -imag(r), imag(s))), 2*math.Atan2(imag(r), real(s)))
}

func complexAcosh(z complex128) complex128 {
	if size1(z) > hugeArgument {
		return number(math.Ln2+logAbs(z), argument(z))
	}
	return acoshFrom(complexSqrt(z-1), complexSqrt(z+1))
}

func complexAsinh(z complex128) complex128 { return overI(complexAsin(timesI(z))) }

// nearReciprocal is the size of the arguments of f(1/z) for which 1 ± 1/z is formed from z.
const nearReciprocal = 0x1p100

// oneMinusPlusReciprocal is 1 - 1/z and 1 + 1/z: ((x∓1)x + y^2 ± iy)/|z|^2. An imaginary part that is too small
// for float64 keeps its sign, which is the side of the cut.
func oneMinusPlusReciprocal(z complex128) (minus, plusOne complex128) {
	x, y := real(z), imag(z)
	if s := size1(z); s > nearReciprocal || s < 1/nearReciprocal {
		w := quotient(1, z)
		if y != 0 && imag(w) == 0 {
			w = complex(real(w), -math.Copysign(math.SmallestNonzeroFloat64, y))
		}
		return plus(1 - w), plus(1 + w)
	}
	if y == 0 {
		return complex((x-1)/x+0, 0), complex((x+1)/x+0, 0)
	}
	n := x*x + y*y
	return complex(productDifference(x-1, x, -y, y)/n, y/n), complex(productDifference(x+1, x, -y, y)/n, -y/n)
}

// tinyReciprocal reports a z whose 1/z is beyond hugeArgument.
func tinyReciprocal(z complex128) bool { return size1(z) < 1/hugeArgument }

func complexAcsc(z complex128) complex128 {
	switch {
	case z == 0:
		return lostValue
	case tinyReciprocal(z):
		return hugeAsin(real(z), -imag(z), -logAbs(z))
	case size1(z) > 0x1p30:
		return quotient(1, z)
	}
	r, s := oneMinusPlusReciprocal(z)
	return asinFrom(real(quotient(1, z)), complexSqrt(r), complexSqrt(s))
}

func complexAsec(z complex128) complex128 {
	switch {
	case z == 0:
		return lostValue
	case tinyReciprocal(z):
		return hugeAcos(real(z), -imag(z), -logAbs(z))
	}
	r, s := oneMinusPlusReciprocal(z)
	return acosFrom(complexSqrt(r), complexSqrt(s))
}

func complexAsech(z complex128) complex128 {
	switch {
	case z == 0:
		return lostValue
	case tinyReciprocal(z):
		return number(math.Ln2-logAbs(z), argument(complex(real(z), -imag(z)+0)))
	}
	r, s := oneMinusPlusReciprocal(z)
	return acoshFrom(complexSqrt(plus(-r)), complexSqrt(s))
}

// acsch z = asinh(1/z) = -i asin(i/z) = -i acsc(-iz).
func complexAcsch(z complex128) complex128 {
	if v := complexAcsc(overI(z)); isFinite(v) {
		return overI(v)
	} else {
		return v
	}
}

// atanhReal is the real part of atanh z and of acoth z, (1/4) ln(1 + 4x/((1-x)^2 + y^2)) for x >= 0; it is odd.
func atanhReal(x, y float64) float64 {
	a, b := math.Abs(x), math.Abs(y)
	var re float64
	if a > 0x1p500 || b > 0x1p500 {
		h := math.Hypot(0.5*a, 0.5*b)
		re = 0.25 * (a / h / h)
	} else if d := (1-a)*(1-a) + b*b; d < 0x1p-900 {
		re = 0.5 * (math.Ln2 - realLog(math.Hypot(1-a, b)))
	} else {
		re = 0.25 * math.Log1p(4*a/d)
	}
	return math.Copysign(re, x)
}

func complexAtanh(z complex128) complex128 {
	x, y := real(z), imag(z)
	if y == 0 && math.Abs(x) == 1 {
		return lostValue
	}
	var im float64
	switch {
	case y == 0 && math.Abs(x) > 1:
		im = -math.Copysign(math.Pi/2, x)
	case size1(z) > 0x1p400:
		im = math.Copysign(math.Pi/2, y)
	default:
		im = 0.5 * math.Atan2(2*y, productDifference(1-x, 1+x, y, y))
	}
	return number(atanhReal(x, y), im)
}

func complexAcoth(z complex128) complex128 {
	x, y := real(z), imag(z)
	if z == 0 || y == 0 && math.Abs(x) == 1 {
		return lostValue
	}
	var im float64
	switch {
	case y == 0 && math.Abs(x) < 1:
		im = -math.Copysign(math.Pi/2, x)
	case size1(z) > 0x1p400:
		return quotient(1, z)
	default:
		im = 0.5 * math.Atan2(-2*y, productDifference(x-1, x+1, -y, y))
	}
	return number(atanhReal(x, y), im)
}

func complexAtan(z complex128) complex128 { return turnBack(complexAtanh(timesI(z))) }

// acot z = atan(1/z) = -i atanh(i/z) = -i acoth(-iz).
func complexAcot(z complex128) complex128 { return turnBack(complexAcoth(overI(z))) }

// turnBack is -i*v for a value, and v where there is none.
func turnBack(v complex128) complex128 {
	if isFinite(v) {
		return overI(v)
	}
	return v
}
