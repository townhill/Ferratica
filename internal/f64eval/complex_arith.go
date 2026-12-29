package f64eval

import "math"

// The arithmetic of complex programs. Each operation gives the errors of its parts when they are tracked.

// productDifference is a*b - c*d, nearly correctly rounded, and exactly 0 where that is its value (Kahan's
// method with a fused multiply-add).
func productDifference(a, b, c, d float64) float64 {
	w := float64(c * d)
	e := math.FMA(-c, d, w)
	return math.FMA(a, b, -w) + e
}

// partError is the rounding error of the part v = a*b ± c*d of a product. Nothing is lost where each of
// the two products has a factor 0, or where v is one exact product.
func partError(v, a, b, c, d float64) float64 {
	first, second := a != 0 && b != 0, c != 0 && d != 0
	switch {
	case !first && !second:
		return 0
	case math.Abs(v) < 0x1p-960 && (math.Abs(a*b) < 0x1p-900 || math.Abs(c*d) < 0x1p-900):
		return math.Max(4*unitRoundoff*math.Abs(v), leastError)
	case !second && math.FMA(a, b, -float64(a*b)) == 0, !first && math.FMA(c, d, -float64(c*d)) == 0:
		return 0
	}
	return 4 * unitRoundoff * math.Abs(v)
}

// notFinite is the result of an operation on a and b, of which one is not finite, except where the size of an
// overflow is enough to know it.
func notFinite(a, b complex128) complex128 {
	for _, z := range []complex128{a, b} {
		if !isFinite(z) && !isLost(z) && z != overflow {
			return noValue
		}
	}
	return lostValue
}

func addComplex(a, b complexValue, track bool) complexValue {
	if !isFinite(a.v) || !isFinite(b.v) {
		// Only a term far below the rounding of the largest float64 leaves the sum too large: (z+z)-z is finite at 1e308.
		if a.v == overflow && isFinite(b.v) && size1(b.v) < 0x1p900 || b.v == overflow && isFinite(a.v) && size1(a.v) < 0x1p900 {
			return complexValue{v: overflow}
		}
		return complexValue{v: notFinite(a.v, b.v)}
	}
	re, lostRe := twoSum(real(a.v), real(b.v))
	im, lostIm := twoSum(imag(a.v), imag(b.v))
	out := complexValue{v: number(re, im)}
	if track {
		out.e = a.e + b.e
		if lostRe != 0 {
			out.e += complex(unitRoundoff*math.Abs(re), 0)
		}
		if lostIm != 0 {
			out.e += complex(0, unitRoundoff*math.Abs(im))
		}
	}
	return out
}

func mulComplex(a, b complexValue, track bool) complexValue {
	if !isFinite(a.v) || !isFinite(b.v) {
		if a.v == overflow && isFinite(b.v) && size1(b.v) >= 2 || b.v == overflow && isFinite(a.v) && size1(a.v) >= 2 {
			return complexValue{v: overflow}
		}
		return complexValue{v: notFinite(a.v, b.v)}
	}
	ar, ai, br, bi := real(a.v), imag(a.v), real(b.v), imag(b.v)
	out := complexValue{v: product(a.v, b.v)}
	if track && isFinite(out.v) {
		out.e = complex(partError(real(out.v), ar, br, ai, bi), partError(imag(out.v), ar, bi, ai, br))
		if a.e != 0 || b.e != 0 {
			out.e += spread(b.v, a.e) + spread(a.v, b.e) + spread(b.e, a.e)
		}
	}
	return out
}

// size1 is the sum of the magnitudes of the parts.
func size1(z complex128) float64 { return math.Abs(real(z)) + math.Abs(imag(z)) }

// product is a*b for finite a and b.
func product(a, b complex128) complex128 {
	re := productDifference(real(a), real(b), imag(a), imag(b))
	im := productDifference(real(a), imag(b), -imag(a), real(b))
	if finite(re) && finite(im) {
		return complex(re+0, im+0)
	}
	// One of the products may be out of range where the part is not.
	const down = 0x1p-515
	a, b = complex(real(a)*down, imag(a)*down), complex(real(b)*down, imag(b)*down)
	re = productDifference(real(a), real(b), imag(a), imag(b))
	im = productDifference(real(a), imag(b), -imag(a), real(b))
	return number(re/down/down, im/down/down)
}

func divComplex(a, b complexValue, track bool) complexValue {
	if !isFinite(a.v) || !isFinite(b.v) {
		if a.v == overflow && isFinite(b.v) && size1(b.v) <= 1 && b.v != 0 {
			return complexValue{v: overflow}
		}
		return complexValue{v: notFinite(a.v, b.v)}
	}
	if b.v == 0 || b.e != 0 && covers(b.v, b.e, 0) {
		return complexValue{v: lostValue}
	}
	out := complexValue{v: quotient(a.v, b.v)}
	if !track || !isFinite(out.v) {
		return out
	}
	ar, ai, br, bi := real(a.v), imag(a.v), real(b.v), imag(b.v)
	re, im := real(out.v), imag(out.v)
	inexact := func(part, a, b, c, d float64) float64 {
		if (a == 0 || b == 0) && (c == 0 || d == 0) {
			return 0
		}
		return 6*unitRoundoff*math.Abs(part) + leastError
	}
	eRe, eIm := inexact(re, ar, br, ai, bi), inexact(im, ai, br, ar, bi)
	if bi == 0 {
		if math.FMA(re, br, -ar) == 0 {
			eRe = 0
		}
		if math.FMA(im, br, -ai) == 0 {
			eIm = 0
		}
	} else if ai == 0 && br == 0 && math.FMA(im, bi, ar) == 0 {
		eIm = 0
	}
	out.e = complex(eRe, eIm)
	if a.e != 0 || b.e != 0 {
		size := size1(b.v)
		if size1(b.e) >= size/2 {
			out.e = overflow
			return out
		}
		// The change of a - q*b, over b.
		e := a.e + spread(out.v, b.e)
		out.e += 2 * spread(quotient(1, b.v), e)
	}
	return out
}

// covers reports that z, with the errors e, may be the number at.
func covers(z, e complex128, at float64) bool {
	return math.Abs(real(z)-at) <= real(e) && math.Abs(imag(z)) <= imag(e)
}

// quotient is a/b for finite a and b != 0.
func quotient(a, b complex128) complex128 {
	ar, ai, br, bi := real(a), imag(a), real(b), imag(b)
	if bi == 0 {
		return number(ar/br, ai/br)
	}
	top, bottom := math.Max(math.Abs(ar), math.Abs(ai)), math.Max(math.Abs(br), math.Abs(bi))
	if bottom > 0x1p-400 && bottom < 0x1p400 && (top > 0x1p-400 && top < 0x1p400) {
		n := productDifference(br, br, -bi, bi) // as the parts, so that z/z is 1
		return complex(productDifference(ar, br, -ai, bi)/n+0, productDifference(ai, br, ar, bi)/n+0)
	}
	if top == 0 {
		return 0
	}
	_, j := math.Frexp(top)
	_, k := math.Frexp(bottom)
	ar, ai, br, bi = math.Ldexp(ar, -j), math.Ldexp(ai, -j), math.Ldexp(br, -k), math.Ldexp(bi, -k)
	n := productDifference(br, br, -bi, bi) // as the parts, so that z/z is 1
	return number(math.Ldexp(productDifference(ar, br, -ai, bi)/n, j-k), math.Ldexp(productDifference(ai, br, ar, bi)/n, j-k))
}

// ---- powers ----

// maxExactPower is the largest exponent that is worked out by multiplications.
const maxExactPower = 1 << 20

// wholePower reads b as an integer, or as half of an odd one, as evalf does.
func wholePower(b complex128) (n int, half, ok bool) {
	x := real(b)
	if imag(b) != 0 || math.Abs(x) >= maxExactPower {
		return 0, false, false
	}
	if x == math.Trunc(x) {
		return int(x), false, true
	}
	if t := 2 * x; t == math.Trunc(t) && math.Abs(t) < 1<<12 {
		return int(t), true, true
	}
	return 0, false, false
}

// powerOpen reports a^b with an a whose side of the cut, the negative real axis, is not decided.
func (p *ComplexProgram) powerOpen(a, b complexValue) bool {
	if a.e == 0 || !isFinite(a.v) || !isFinite(b.v) {
		return false
	}
	if _, half, ok := wholePower(b.v); ok && !half {
		return false
	}
	return cutNegative.open(a.v, a.e)
}

// powComplex is the principal power exp(b*log(a)): 0^b is 0 where Re b > 0, and a^0 is 1.
func powComplex(a, b complexValue, track bool) complexValue {
	if !isFinite(a.v) || !isFinite(b.v) {
		if n, half, ok := wholePower(b.v); a.v == overflow && isFinite(b.v) && ok && !half && n > 0 {
			return complexValue{v: overflow}
		}
		return complexValue{v: notFinite(a.v, b.v)}
	}
	if a.v == 0 && b.v != 0 {
		switch {
		case a.e != 0 || real(b.v) <= real(b.e) && real(b.v) >= -real(b.e):
			return complexValue{v: lostValue}
		case real(b.v) > 0:
			return complexValue{}
		}
		return complexValue{v: noValue}
	}
	n, half, whole := wholePower(b.v)
	if n < 0 && a.e != 0 && covers(a.v, a.e, 0) {
		return complexValue{v: lostValue} // the base may be 0
	}
	var out complexValue
	switch {
	case whole && half:
		root := complexValue{v: complexSqrt(a.v)}
		if track {
			root.e = ownError(root.v, elementaryKernelError, exactAxis(a.v, a.e), false)
			if a.e != 0 {
				root.e += spread(quotient(0.5, root.v), a.e)
			}
		}
		out = integerPower(root, n, track)
	case whole:
		out = integerPower(a, n, track)
	default:
		out.v = generalPower(a.v, b.v)
		if track && isFinite(out.v) {
			l := complexLog(a.v)
			turn := size1(product(b.v, l))
			if !finite(turn) {
				turn = math.MaxFloat64
			}
			out.e = ownError(out.v, elementaryKernelError*(1+turn), imag(out.v) == 0 && imag(a.v) == 0 && real(a.v) > 0, false)
			if a.e != 0 {
				out.e += spread(product(out.v, quotient(b.v, a.v)), a.e)
			}
		}
	}
	if track && b.e != 0 && isFinite(out.v) {
		out.e += spread(product(out.v, complexLog(a.v)), b.e)
	}
	return out
}

// integerPower is a^n, by repeated squaring, so that a part that is exactly 0 stays so.
func integerPower(a complexValue, n int, track bool) complexValue {
	if n == 0 {
		return complexValue{v: 1}
	}
	m := n
	if m < 0 {
		m = -m
	}
	var out complexValue
	x, y := real(a.v), imag(a.v)
	if a.e == 0 && (x == 0 || y == 0) && m > 2 {
		// On an axis: one power of a real number, turned by a multiple of a right angle.
		size := math.Pow(x+y, float64(m)) // one of them is 0
		if math.Abs(size) < 0x1p-1000 || !finite(size) {
			size = realPow(x+y, float64(n))
			if !finite(size) {
				return complexValue{v: overflow}
			}
			m, n = n, 1 // the sign of the turn is that of the exponent
		}
		turn := 0
		if y != 0 {
			turn = m & 3
		}
		switch turn {
		case 0:
			out.v = complex(size, 0)
		case 1:
			out.v = complex(0, size)
		case 2:
			out.v = complex(-size, 0)
		case 3:
			out.v = complex(0, -size)
		}
		if track {
			out.e = complex(4*unitRoundoff*math.Abs(real(out.v)), 4*unitRoundoff*math.Abs(imag(out.v)))
			if size == 0 {
				out.e = complex(leastError, leastError)
			}
		}
	} else {
		first := true
		for square := a; ; square = mulComplex(square, square, track) {
			if m&1 == 1 {
				if first {
					out, first = square, false
				} else {
					out = mulComplex(out, square, track)
				}
			}
			if m >>= 1; m == 0 {
				break
			}
		}
	}
	if n > 0 {
		return out
	}
	if !isFinite(out.v) || size1(out.v) < 0x1p-1000 {
		// a^|n| is out of range where a^n need not be.
		return integerPower(divComplex(complexValue{v: 1}, a, track), -n, track)
	}
	return divComplex(complexValue{v: 1}, out, track)
}

// generalPower is e^(b*log a) for a != 0, with |a|^(Re b) as one power of a real number.
func generalPower(a, b complex128) complex128 {
	x, y := real(b), imag(b)
	if imag(a) == 0 && real(a) > 0 && y == 0 {
		return number(realPow(real(a), x), 0)
	}
	size, angle := complexAbs(a), argument(a)
	if math.IsInf(size, 1) || size < 0x1p-1000 {
		l := product(b, complexLog(a))
		if !isFinite(l) {
			return lostValue
		}
		return complexExp(l)
	}
	if y == 0 {
		return polar(realPow(size, x), x*angle)
	}
	turn := productDifference(y, logAbs(a), -x, angle)
	grown, shrunk := realPow(size, x), -y*angle
	if m := grown * math.Exp(shrunk); grown > 0x1p-1000 && finite(grown) && math.Abs(shrunk) < 700 && m > 0x1p-1000 && finite(m) {
		return polar(m, turn)
	}
	return complexExp(complex(x*logAbs(a)+shrunk, turn))
}

// polar is size*e^(i*angle).
func polar(size, angle float64) complex128 {
	if !finite(angle) {
		return lostValue
	}
	if math.IsInf(size, 1) {
		return overflow
	}
	return number(size*Cos(angle), size*Sin(angle))
}
