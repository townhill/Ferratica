package ball

import (
	"math"
	"math/big"
)

// Complex is a complex number, a ball for each part.
type Complex struct{ Re, Im Real }

// FromInt is the integer n exactly.
func FromInt(n int64) Complex { return Complex{Int(n), Int(0)} }

// FromReal is the real number a.
func FromReal(a Real) Complex { return Complex{a, Int(0)} }

// I is the imaginary unit.
func I() Complex { return Complex{Int(0), Int(1)} }

// IsZero reports the number 0, known exactly.
func (a Complex) IsZero() bool { return a.Re.IsZero() && a.Im.IsZero() }

// HasZero reports that 0 lies in the ball.
func (a Complex) HasZero() bool { return a.Re.HasZero() && a.Im.HasZero() }

// IsReal reports an imaginary part that is exactly 0.
func (a Complex) IsReal() bool { return a.Im.IsZero() }

// Exact reports a number known exactly.
func (a Complex) Exact() bool { return a.Re.Exact() && a.Im.Exact() }

func (a Complex) upper() Mag {
	x, y := a.Re.upper(), a.Im.upper()
	switch {
	case y.f == 0:
		return x
	case x.f == 0:
		return y
	}
	return x.mul(x).add(y.mul(y)).sqrt()
}

func (a Complex) lower() Mag {
	x, y := a.Re.lower(), a.Im.lower()
	switch {
	case y.f == 0:
		return x
	case x.f == 0:
		return y
	}
	m := x.mul(x).add(y.mul(y)).sqrt()
	return mag(m.f*(1-0x1p-46), m.e)
}

func (a Complex) approx() complex128 { return complex(a.Re.approx(), a.Im.approx()) }

// log2 is about log2|a|, for choosing sizes only.
func (a Complex) log2() float64 { return a.upper().log2() }

func (a Complex) widen(r Mag) Complex {
	if r.f == 0 {
		return a
	}
	return Complex{a.Re.widen(r), a.Im.widen(r)}
}

// widenLike widens by r, but keeps the imaginary part of a number that is known to be real.
func (a Complex) widenLike(r Mag, real bool) Complex {
	if real {
		return Complex{a.Re.widen(r), Int(0)}
	}
	return a.widen(r)
}

func (c Ctx) roundC(a Complex) Complex { return Complex{c.round(a.Re), c.round(a.Im)} }

// Neg is -a.
func (a Complex) Neg() Complex { return Complex{a.Re.neg(), a.Im.neg()} }

func (a Complex) conj() Complex { return Complex{a.Re, a.Im.neg()} }

func (a Complex) mulI() Complex { return Complex{a.Im.neg(), a.Re} }

func (a Complex) mulNegI() Complex { return Complex{a.Im, a.Re.neg()} }

func shiftC(a Complex, k int) Complex { return Complex{shift(a.Re, k), shift(a.Im, k)} }

// Add is a + b.
func (c Ctx) Add(a, b Complex) Complex { return Complex{c.add(a.Re, b.Re), c.add(a.Im, b.Im)} }

// Sub is a - b.
func (c Ctx) Sub(a, b Complex) Complex { return Complex{c.sub(a.Re, b.Re), c.sub(a.Im, b.Im)} }

// Mul is a*b.
func (c Ctx) Mul(a, b Complex) Complex {
	if a.IsReal() {
		return Complex{c.mul(a.Re, b.Re), c.mul(a.Re, b.Im)}
	}
	if b.IsReal() {
		return Complex{c.mul(a.Re, b.Re), c.mul(a.Im, b.Re)}
	}
	return Complex{c.sub(c.mul(a.Re, b.Re), c.mul(a.Im, b.Im)), c.add(c.mul(a.Re, b.Im), c.mul(a.Im, b.Re))}
}

func (c Ctx) scale(a Complex, r Real) Complex { return Complex{c.mul(a.Re, r), c.mul(a.Im, r)} }

func (c Ctx) scaleInt(a Complex, n int64) Complex { return c.scale(a, Int(n)) }

func (c Ctx) addInt(a Complex, n int64) Complex { return Complex{c.add(a.Re, Int(n)), a.Im} }

func (c Ctx) divReal(a Complex, r Real) Complex { return Complex{c.div(a.Re, r), c.div(a.Im, r)} }

// Div is a/b.
func (c Ctx) Div(a, b Complex) Complex {
	switch {
	case b.IsReal():
		return c.divReal(a, b.Re)
	case b.Re.IsZero():
		return c.divReal(a.mulNegI(), b.Im)
	case b.HasZero():
		stop(Precision, "a divisor cannot be told from 0")
	}
	w := Ctx{c.Prec + 8, c.work}
	return c.roundC(w.divReal(w.Mul(a, b.conj()), w.hypot2(b.Re, b.Im)))
}

func (c Ctx) invC(a Complex) Complex { return c.Div(FromInt(1), a) }

// Abs is |a|.
func (c Ctx) Abs(a Complex) Real {
	switch {
	case a.IsReal():
		return absBall(a.Re)
	case a.Re.IsZero():
		return absBall(a.Im)
	}
	return c.sqrt(absBall(c.hypot2(a.Re, a.Im)))
}

// absBall is |a|, also for a ball that holds 0.
func absBall(a Real) Real {
	if a.Exact() || a.lower().f != 0 {
		return a.abs()
	}
	return Real{new(big.Float), a.upper()}
}

// arg is the argument in (-pi, pi]. On the negative real axis it is pi.
func (c Ctx) arg(a Complex) Real {
	x, y := a.Re, a.Im
	if y.IsZero() {
		sign, known := x.sign()
		switch {
		case known && sign > 0:
			return Int(0)
		case known && sign < 0:
			return c.pi()
		case known:
			stop(Undefined, "the argument of 0")
		}
		stop(Precision, "the sign of a real number is not decided")
	}
	if x.IsZero() || x.upper().cmp(y.lower()) < 0 {
		sign, known := y.sign()
		if !known {
			stop(Precision, "the argument of a number that cannot be told from 0")
		}
		half := shift(c.pi(), -1)
		if sign < 0 {
			half = half.neg()
		}
		if x.IsZero() {
			return half
		}
		return c.sub(half, c.atan(c.div(x, y)))
	}
	sign, known := x.sign()
	if !known {
		stop(Precision, "the argument of a number that cannot be told from 0")
	}
	t := c.atan(c.div(y, x))
	if sign > 0 {
		return t
	}
	above, known := y.sign()
	if !known {
		stop(Precision, "the side of a branch cut is not decided")
	}
	if above > 0 {
		return c.add(t, c.pi())
	}
	return c.sub(t, c.pi())
}

// Exp is e^a.
func (c Ctx) Exp(a Complex) Complex {
	m := c.exp(a.Re)
	if a.IsReal() {
		return FromReal(m)
	}
	s, co := c.sinCos(a.Im)
	return Complex{c.mul(m, co), c.mul(m, s)}
}

// Log is the principal logarithm, with the imaginary part pi on the negative real axis.
func (c Ctx) Log(a Complex) Complex {
	if a.IsZero() {
		stop(Undefined, "the logarithm of 0")
	}
	if a.HasZero() {
		stop(Precision, "the argument of a logarithm cannot be told from 0")
	}
	if a.IsReal() || a.Re.IsZero() {
		return Complex{c.log(c.Abs(a)), c.arg(a)}
	}
	w := Ctx{c.Prec + 8, c.work}
	return Complex{shift(c.log(w.hypot2(a.Re, a.Im)), -1), c.arg(a)}
}

// Sqrt is the principal square root, i*sqrt|a| on the negative real axis.
func (c Ctx) Sqrt(a Complex) Complex {
	if a.IsZero() {
		return a
	}
	if a.IsReal() {
		sign, known := a.Re.sign()
		if !known {
			return c.sqrtNearZero(a)
		}
		if sign > 0 {
			return FromReal(c.sqrt(a.Re))
		}
		return Complex{Int(0), c.sqrt(a.Re.neg())}
	}
	if a.HasZero() {
		return c.sqrtNearZero(a)
	}
	w := Ctx{c.Prec + 8, c.work}
	size := w.Abs(a)
	above, known := a.Im.sign()
	if a.Re.mid.Sign() >= 0 {
		t := w.sqrt(shift(w.add(size, a.Re), -1))
		return Complex{c.round(t), c.div(a.Im, shift(t, 1))}
	}
	if !known {
		stop(Precision, "the side of a branch cut is not decided")
	}
	t := w.sqrt(shift(w.sub(size, a.Re), -1))
	if above < 0 {
		t = t.neg()
	}
	return Complex{c.div(a.Im, shift(t, 1)), c.round(t)}
}

// sqrtNearZero holds every square root of the numbers in a ball around 0.
func (c Ctx) sqrtNearZero(a Complex) Complex {
	r := a.upper().sqrt()
	return Complex{Real{new(big.Float), r}, Real{new(big.Float), r}}
}

// PowInt is a^n for an integer n.
func (c Ctx) PowInt(a Complex, n int64) Complex {
	if n < 0 {
		if a.IsZero() {
			stop(Undefined, "division by 0")
		}
		w := Ctx{c.Prec + 16, c.work}
		return c.invC(w.PowInt(a, -n))
	}
	if a.IsReal() {
		return FromReal(c.powInt(a.Re, uint64(n)))
	}
	w := Ctx{c.Prec + uint(2*math.Log2(float64(n)+1)) + 4, c.work}
	out := FromInt(1)
	for m := n; m > 0; m >>= 1 {
		if m&1 == 1 {
			out = w.Mul(out, a)
		}
		if m > 1 {
			a = w.Mul(a, a)
		}
		w.tick(8)
	}
	return c.roundC(out)
}

// Pow is the principal power e^(b*Log a). 0^b is 0 where Re b > 0, and 0^0 is 1.
func (c Ctx) Pow(a, b Complex) Complex {
	if b.IsReal() {
		if n, ok := b.Re.smallInt(); ok && (n > -1<<20 && n < 1<<20) {
			return c.PowInt(a, int64(n))
		}
		if n, ok := shift(b.Re, 1).smallInt(); ok && n > -1<<12 && n < 1<<12 {
			return c.PowInt(c.Sqrt(a), int64(n))
		}
	}
	if a.IsZero() {
		sign, known := b.Re.sign()
		if known && sign > 0 {
			return FromInt(0)
		}
		if !known {
			stop(Precision, "the sign of an exponent of 0 is not decided")
		}
		stop(Undefined, "division by 0")
	}
	w := c.more(math.Max(0, b.log2()) + 16)
	return c.roundC(w.Exp(w.Mul(b, w.Log(a))))
}

// sinCosC is the sine and cosine: sin(x+iy) = sin x cosh y + i cos x sinh y, cos(x+iy) = cos x cosh y -
// i sin x sinh y (NIST 4.21.37, 4.21.38).
func (c Ctx) sinCosC(a Complex) (sin, cos Complex) {
	s, co := c.sinCos(a.Re)
	if a.IsReal() {
		return FromReal(s), FromReal(co)
	}
	sh, ch := c.sinhCosh(a.Im)
	return Complex{c.mul(s, ch), c.mul(co, sh)}, Complex{c.mul(co, ch), c.mul(s, sh).neg()}
}

// Sin is the sine.
func (c Ctx) Sin(a Complex) Complex { s, _ := c.sinCosC(a); return s }

// Cos is the cosine.
func (c Ctx) Cos(a Complex) Complex { _, co := c.sinCosC(a); return co }

// Sinh is the hyperbolic sine, -i*sin(i*a).
func (c Ctx) Sinh(a Complex) Complex { return c.Sin(a.mulI()).mulNegI() }

// Cosh is the hyperbolic cosine, cos(i*a).
func (c Ctx) Cosh(a Complex) Complex { return c.Cos(a.mulI()) }

// Tan is the tangent. Far from the real axis it is formed from e^(2i*a), which keeps the numbers small.
func (c Ctx) Tan(a Complex) Complex {
	if math.Abs(a.Im.approx()) < 1e4 {
		s, co := c.sinCosC(a)
		return c.Div(s, co)
	}
	if a.Im.mid.Sign() < 0 {
		return c.Tan(a.Neg()).Neg()
	}
	q := c.Exp(shiftC(a.mulI(), 1)) // tan a = -i(q-1)/(q+1), |q| < 1
	return c.Div(c.addInt(q, -1), c.addInt(q, 1)).mulNegI()
}

// Tanh is the hyperbolic tangent, -i*tan(i*a).
func (c Ctx) Tanh(a Complex) Complex { return c.Tan(a.mulI()).mulNegI() }

// Asin is the principal arcsine, -i*Log(i*a + sqrt(1-a^2)) (NIST 4.23.19). For a real a > 1 the imaginary part
// is negative and for a < -1 it is positive: the values continuous from below and from above. The function is
// odd, and the sign for which the two terms do not cancel is taken.
func (c Ctx) Asin(a Complex) Complex {
	if a.IsZero() {
		return a
	}
	w := Ctx{c.Prec + 16, c.work}
	if a.IsReal() {
		square := w.sub(Int(1), w.mul(a.Re, a.Re))
		sign, known := square.sign()
		if known && sign > 0 {
			return FromReal(c.atan(w.div(a.Re, w.sqrt(square))))
		}
		half := shift(w.pi(), -1)
		if a.Re.mid.Sign() < 0 {
			half = half.neg()
		}
		if known && sign == 0 {
			return FromReal(c.round(half))
		}
		if known {
			im := w.log(w.add(a.Re.abs(), w.sqrt(square.neg())))
			if a.Re.mid.Sign() > 0 {
				im = im.neg()
			}
			return Complex{c.round(half), c.round(im)}
		}
		stop(Precision, "an argument cannot be told from the branch point 1")
	}
	if a.Im.mid.Sign() > 0 {
		return c.Asin(a.Neg()).Neg()
	}
	// 1-a^2 crosses the cut of the root only where a is real, beyond 1.
	root := w.Sqrt(w.Mul(w.Sub(FromInt(1), a), w.addInt(a, 1)))
	if a.Re.IsZero() { // a = i*y, y < 0: the arcsine is imaginary
		return Complex{Int(0), c.log(w.add(a.Im.abs(), root.Re)).neg()}
	}
	return c.roundC(w.Log(w.Add(a.mulI(), root)).mulNegI())
}

// Acos is the principal arccosine, pi/2 - Asin(a) (NIST 4.23.16).
func (c Ctx) Acos(a Complex) Complex {
	if a.IsReal() {
		if d := c.sub(a.Re, Int(1)); d.IsZero() {
			return FromInt(0)
		}
	}
	s := c.Asin(a)
	if a.IsReal() && a.Re.approx() > 1 {
		return Complex{Int(0), s.Im.neg()}
	}
	return Complex{c.sub(shift(c.pi(), -1), s.Re), s.Im.neg()}
}

// Atan is the principal arctangent, (i/2)*(Log(1-i*a) - Log(1+i*a)) (NIST 4.23.26). On its cuts it is
// continuous from the right at i*y, y > 1, and from the left at y < -1.
func (c Ctx) Atan(a Complex) Complex {
	if a.IsReal() {
		return FromReal(c.atan(a.Re))
	}
	w := Ctx{c.Prec + 16, c.work}
	ia := a.mulI()
	down, up := w.Sub(FromInt(1), ia), w.addInt(ia, 1)
	if down.IsZero() || up.IsZero() {
		stop(Undefined, "the arctangent at i or -i")
	}
	if down.HasZero() || up.HasZero() {
		stop(Precision, "an argument cannot be told from the branch point i")
	}
	d := shiftC(w.Sub(w.Log(down), w.Log(up)), -1)
	return c.roundC(d.mulI())
}

// Asinh is Log(a + sqrt(a^2+1)) = -i*Asin(i*a).
func (c Ctx) Asinh(a Complex) Complex { return c.Asin(a.mulI()).mulNegI() }

// Atanh is -i*Atan(i*a) = (Log(1+a) - Log(1-a))/2. For a real a > 1 the imaginary part is -pi/2, and for
// a < -1 it is pi/2.
func (c Ctx) Atanh(a Complex) Complex { return c.Atan(a.mulI()).mulNegI() }

// Acosh is Log(a + sqrt(a-1)*sqrt(a+1)) (NIST 4.37.21), i*Acos(a) on [-1, 1].
func (c Ctx) Acosh(a Complex) Complex {
	w := Ctx{c.Prec + 16, c.work}
	if a.IsReal() {
		d := w.sub(Int(1), w.mul(a.Re, a.Re))
		if sign, known := d.sign(); known && sign >= 0 {
			return c.Acos(a).mulI()
		}
		if sign, known := a.Re.sign(); known && sign > 0 {
			return FromReal(c.round(w.log(w.add(a.Re, w.sqrt(d.neg())))))
		}
	}
	return c.roundC(w.Log(w.Add(a, w.Mul(w.Sqrt(w.addInt(a, -1)), w.Sqrt(w.addInt(a, 1))))))
}
