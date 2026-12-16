package polynomial

// Principal powers of an exactly real negative base with a half-integer exponent
// (Ferratica-bmhw9, review follow-up).
//
// WHY. cmplx.Pow(-4, 0.5) is (1.2e-16, 2), not (0, 2): it goes through polar form, and cos(pi/2) is 6e-17. So
// the constant (-4)^(1/2) carries a real part that sqrt(-4) = (0, 2) does not, and a function with a cut on the
// IMAGINARY axis (arctan and arcsinh beyond +-i) then reads one constant on different sheets by spelling:
// math/cmplx.Atan takes any positive real part, however small, for the LEFT sheet, where the counter-clockwise
// table (inverse_function_cuts.go) wants the RIGHT one on [i, i*inf). A correct answer written with x^(1/2) was
// refuted against its integrand written with sqrt(x) for that reason.
//
// WHAT. For an exactly real negative base b and a real exponent e with 2e an integer, b^e = |b|^e * exp(i*pi*e)
// on the principal branch (arg b = pi, closed on top, Corless-Jeffrey 1996 p.28), and exp(i*pi*e) = i^(2e) is
// exactly 1, i, -1 or -i. The result is then |b|^e times that exact phase, with an exactly zero part where the
// phase has one. Every other base or exponent is cmplx.Pow unchanged: a non-half-integer exponent of a
// negative real is off both axes, so no cut can read a rounding-level part there.

import (
	"math"
	"math/cmplx"
)

// cmplxPowExactPhase is b^e on the principal branch, with the exact phase described above when b is an exactly
// real negative number and e a real half-integer.
func cmplxPowExactPhase(b, e complex128) complex128 {
	if imag(b) == 0 && real(b) < 0 && imag(e) == 0 {
		twoE := 2 * real(e)
		if twoE == math.Trunc(twoE) && math.Abs(twoE) < 1<<30 {
			magnitude := math.Pow(-real(b), real(e))
			switch ((int64(twoE) % 4) + 4) % 4 {
			case 0:
				return complex(magnitude, 0)
			case 1:
				return complex(0, magnitude)
			case 2:
				return complex(-magnitude, 0)
			default:
				return complex(0, -magnitude)
			}
		}
	}
	return cmplx.Pow(b, e)
}
