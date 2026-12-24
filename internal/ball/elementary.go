package ball

import (
	"math"
	"math/big"
)

const (
	// maxExponentBits bounds the binary exponent of a result. A big.Float holds exponents below 2^31.
	maxExponentBits = 2_000_000_000
	// maxReductionBits bounds the bits of pi that a trigonometric argument may need.
	maxReductionBits = 1 << 21
)

// exp is e^a. With m = n*log 2 + t the series of e^(t/2^k) is summed and squared k times.
// |e^(m+h) - e^m| <= e^m*(e^r - 1) for |h| <= r.
func (c Ctx) exp(a Real) Real {
	if a.IsZero() {
		return Int(1)
	}
	if a.rad.isInf() || a.rad.cmp(pow2(9)) > 0 {
		stop(Precision, "the argument of exp is not known well enough")
	}
	if a.mid.Sign() != 0 && a.mid.MantExp(nil) > 40 || math.Abs(a.approx()) > maxExponentBits*math.Ln2 {
		stop(Limit, "a number in it is too large or too small to write down")
	}
	k := int(math.Sqrt(float64(c.Prec))/1.5) + 1
	w := Ctx{c.Prec + uint(2*k) + 48, c.work}
	n := math.Round(a.approx() / math.Ln2)
	t := Real{mid: a.mid}
	if n != 0 {
		t = w.sub(t, w.mulInt(w.log2(), int64(n)))
	}
	t = shift(w.round(t), -k)
	size := t.upper()
	sum, term := Int(1), Int(1)
	bound := Mag{0.5, 1}
	for j := int64(1); ; j++ {
		term = w.divInt(w.mul(term, t), j)
		bound = bound.mul(size).div(Mag{0.5, 1}.mul(magLowerInt(j)))
		sum = w.add(sum, term)
		if bound.log2() < -float64(w.Prec) || term.IsZero() {
			break // the terms after this one sum to less than it, as |t| <= 1/4
		}
	}
	w.tick(k * 3)
	sum = sum.widen(bound)
	for range k {
		sum = w.mul(sum, sum)
	}
	out := c.round(shift(sum, int(n)))
	if a.rad.f != 0 {
		r := a.rad.float()
		grow := magFloat(math.Exp(r)*(1+1e-12) - 1)
		if r < 0.5 {
			grow = a.rad.mul(magFloat(math.Exp(r)))
		}
		out = out.widen(out.upper().mul(grow))
	}
	return out
}

func magLowerInt(j int64) Mag { return mag(float64(j)*downward, 0) }

// log is the logarithm of a positive number. y is an approximation, d = m*e^(-y) - 1, and
// log m = y + log(1+d) with |log(1+d) - (d - d^2/2)| <= |d|^3 for |d| <= 1/2.
func (c Ctx) log(a Real) Real {
	low := a.lower()
	if low.f == 0 || a.mid.Sign() < 0 {
		if a.IsZero() {
			stop(Undefined, "the logarithm of 0")
		}
		stop(Precision, "the argument of a logarithm cannot be told from 0")
	}
	m := new(big.Float)
	e := a.mid.MantExp(m)
	if f, _ := m.Float64(); f < math.Sqrt2/2 {
		m.SetMantExp(m, 1)
		e--
	}
	w := Ctx{c.Prec + 32, c.work}
	out := w.logNear1(m)
	if e != 0 {
		out = w.add(out, w.mulInt(w.log2(), int64(e)))
	}
	out = c.round(out)
	if a.rad.f != 0 {
		out = out.widen(a.rad.div(low))
	}
	return out
}

// logNear1 is the logarithm of a number in [0.7, 1.5).
func (c Ctx) logNear1(m *big.Float) Real {
	if m.Cmp(big.NewFloat(1)) == 0 {
		return Int(0)
	}
	y := Ctx{Prec: c.Prec}.logApprox(m, c.Prec/3+12)
	d := c.sub(c.mul(Real{mid: m}, c.exp(Real{mid: y}.neg())), Int(1))
	size := d.upper()
	out := c.add(Real{mid: y}, c.sub(d, shift(c.mul(d, d), -1)))
	return out.widen(size.mul(size).mul(size))
}

// logApprox is an approximation of log m, without a bound.
func (c Ctx) logApprox(m *big.Float, prec uint) *big.Float {
	if prec <= 48 {
		f, _ := m.Float64()
		return big.NewFloat(math.Log(f))
	}
	w := Ctx{Prec: prec + 16}
	y := w.logApprox(m, prec/3+4)
	d := w.sub(w.mul(Real{mid: m}, w.exp(Real{mid: y}.neg())), Int(1))
	return w.add(Real{mid: y}, w.sub(d, shift(w.mul(d, d), -1))).mid
}

// sinCos is the sine and the cosine. The argument is reduced by multiples of pi/2 with as many further bits of
// pi as it has before the point. Both functions have slope at most 1.
func (c Ctx) sinCos(a Real) (sin, cos Real) {
	if a.IsZero() {
		return Int(0), Int(1)
	}
	if a.rad.isInf() || a.rad.cmp(pow2(1)) > 0 {
		return Real{new(big.Float), pow2(0)}, Real{new(big.Float), pow2(0)}
	}
	quadrant := 0
	t := Real{mid: a.mid}
	e := a.mid.MantExp(nil)
	if a.mid.Sign() == 0 {
		e = -int(c.Prec)
	}
	if e > maxReductionBits {
		stop(Limit, "the argument of a trigonometric function is too large")
	}
	if e >= 0 {
		w := Ctx{c.Prec + uint(e) + 32, c.work}
		w.tick(4)
		halfPi := shift(w.pi(), -1)
		q := w.float().Quo(a.mid, halfPi.mid)
		n := nearestInt(q)
		t = w.sub(t, w.mul(BigInt(n), halfPi))
		quadrant = int(new(big.Int).And(n, big.NewInt(3)).Int64())
	}
	s, co := c.sinCosSmall(t)
	switch quadrant {
	case 1:
		s, co = co, s.neg()
	case 2:
		s, co = s.neg(), co.neg()
	case 3:
		s, co = co.neg(), s
	}
	if a.rad.f != 0 {
		s, co = s.widen(a.rad), co.widen(a.rad)
	}
	return s, co
}

// nearestInt is the integer nearest to x.
func nearestInt(x *big.Float) *big.Int {
	half := big.NewFloat(0.5)
	if x.Sign() < 0 {
		half.Neg(half)
	}
	n, _ := new(big.Float).SetPrec(x.Prec()+2).Add(x, half).Int(nil)
	return n
}

// sinCosSmall sums both series at t/2^k, |t| < 1, and doubles the angle k times.
func (c Ctx) sinCosSmall(t Real) (sin, cos Real) {
	if t.IsZero() {
		return Int(0), Int(1)
	}
	k := int(math.Sqrt(float64(c.Prec))/1.5) + 1
	w := Ctx{c.Prec + uint(2*k) + 32, c.work}
	w.tick(k * 6)
	x := shift(w.round(t), -k)
	x2 := w.mul(x, x).neg()
	size := x2.upper()
	s, co := x, Int(1)
	ts, tc := x, Int(1)
	bound := Mag{0.5, 1}
	for j := int64(1); ; j++ {
		tc = w.divInt(w.mul(tc, x2), (2*j-1)*(2*j))
		ts = w.divInt(w.mul(ts, x2), (2*j)*(2*j+1))
		co, s = w.add(co, tc), w.add(s, ts)
		bound = bound.mul(size).div(magLowerInt((2*j - 1) * (2 * j)))
		if bound.log2() < -float64(w.Prec) || tc.IsZero() {
			break // alternating, falling terms: the rest is below the last one
		}
	}
	co, s = co.widen(bound), s.widen(bound.mul(x.upper()))
	for range k {
		s, co = shift(w.mul(s, co), 1), w.sub(Int(1), shift(w.mul(s, s), 1))
	}
	return c.round(s), c.round(co)
}

// atan is the arctangent. With y an approximation and T = tan y, atan m = y + atan(d), d = (m-T)/(1+m*T), and
// |atan d - (d - d^3/3)| <= |d|^5/5. Its slope is at most 1.
func (c Ctx) atan(a Real) Real {
	if a.IsZero() {
		return a
	}
	if a.rad.isInf() {
		return Real{new(big.Float), pow2(1)}
	}
	if a.mid.Sign() == 0 {
		return a
	}
	w := Ctx{c.Prec + 24, c.work}
	var out Real
	if a.mid.MantExp(nil) > 1 {
		half := shift(w.pi(), -1)
		if a.mid.Sign() < 0 {
			half = half.neg()
		}
		inverse := w.inv(Real{mid: a.mid})
		out = w.sub(half, w.atanPoint(inverse.mid).widen(inverse.rad))
	} else {
		out = w.atanPoint(a.mid)
	}
	return c.round(out).widen(a.rad)
}

func (c Ctx) atanPoint(m *big.Float) Real {
	if m.Sign() == 0 {
		return Int(0)
	}
	y := Ctx{Prec: c.Prec}.atanApprox(m, c.Prec/5+12)
	s, co := c.sinCos(Real{mid: y})
	x := Real{mid: m}
	d := c.div(c.sub(c.mul(x, co), s), c.add(co, c.mul(x, s)))
	size := d.upper()
	d2 := c.mul(d, d)
	out := c.add(Real{mid: y}, c.mul(d, c.sub(Int(1), c.divInt(d2, 3))))
	return out.widen(size.mul(size).mul(size).mul(size).mul(size))
}

func (c Ctx) atanApprox(m *big.Float, prec uint) *big.Float {
	if m.MantExp(nil) < -int(prec) {
		return m
	}
	if prec <= 48 {
		f, _ := m.Float64()
		return big.NewFloat(math.Atan(f))
	}
	w := Ctx{Prec: prec + 16}
	y := w.atanApprox(m, prec/3+4)
	s, co := w.sinCos(Real{mid: y})
	x := Real{mid: m}
	d := w.div(w.sub(w.mul(x, co), s), w.add(co, w.mul(x, s)))
	return w.add(Real{mid: y}, d).mid
}

// sinhCosh is the hyperbolic sine and cosine.
func (c Ctx) sinhCosh(a Real) (sinh, cosh Real) {
	if a.IsZero() {
		return Int(0), Int(1)
	}
	w := c
	if e := a.mid.MantExp(nil); a.mid.Sign() != 0 && e < 0 {
		w = c.more(float64(min(-e, int(c.Prec)+64)) * 2)
	}
	e := w.exp(a)
	f := w.inv(e)
	return c.round(shift(w.sub(e, f), -1)), c.round(shift(w.add(e, f), -1))
}
