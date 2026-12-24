package ball

import (
	"math"
	"math/big"
)

// The gamma function and its logarithmic derivatives, from Stirling's series after a shift to the right.
//
// With a = z+N, x = Re a > 0 and M terms, the Euler-Maclaurin formula (NIST 2.10.1 applied to log(a+t), which
// gives 5.11.1) is
//
//	log Gamma(a) = (a-1/2)*log a - a + log(2 pi)/2 + sum_{k=1..M} B_2k/(2k*(2k-1)*a^(2k-1)) + R,
//	R = -int_0^inf B_2M(t-floor t)/(2M*(a+t)^(2M)) dt.
//
// The periodic Bernoulli function is at most |B_2M| in size (NIST 24.9.1) and |a+t| >= x+t, so
// |R| <= |B_2M|/(2M*(2M-1)*x^(2M-1)). The derivative is treated alike, |R'| <= |B_2M|/(2M*x^(2M)).

// shiftCount is how many steps to the right bring the real part to where the series reaches the precision: its
// smallest term is about e^(-2 pi x).
func (c Ctx) shiftCount(x float64) int {
	n := math.Ceil(float64(c.Prec)/5 + 4 - x)
	if n <= 0 {
		return 0
	}
	if n > 1<<24 {
		stop(Limit, "the argument is too far to the left")
	}
	return int(n)
}

// stirling is log Gamma(a) for Re a > 0 large.
func (c Ctx) stirling(a Complex) Complex {
	w := Ctx{c.Prec + uint(max(0, a.log2())) + 16, c.work}
	l := w.Log(a)
	out := w.Sub(w.Mul(Complex{w.sub(a.Re, Float(0.5)), a.Im}, l), a)
	out.Re = w.add(out.Re, shift(w.log(shift(w.pi(), 1)), -1))
	sum := w.asymptotic(a, w.invC(a), 1, func(k int) int64 { return int64(2*k) * int64(2*k-1) })
	return c.roundC(w.Add(out, sum))
}

// asymptotic is sum_k B_2k/(d(k)*a^(2k+e-2)) for e = 1 or 2. The remainder is bounded by the last term with x = Re a
// for |a|.
func (c Ctx) asymptotic(a, inverse Complex, e int, d func(k int) int64) Complex {
	row := c.newBernoulliRow()
	x := a.Re.lower()
	if x.f == 0 || a.Re.mid.Sign() < 0 {
		stop(Precision, "the argument is not known well enough")
	}
	real1 := Mag{0.5, 1}.div(x)
	step := c.Mul(inverse, inverse)
	first, grow := inverse, real1
	if e == 2 {
		first, grow = step, real1.mul(real1)
	}
	growStep := real1.mul(real1)
	sum, power := FromInt(0), first
	factorial := Int(1)
	last := infinite
	for k := 1; ; k++ {
		factorial = c.mulInt(factorial, int64(2*k)*int64(2*k-1))
		b := c.mul(row.next(), factorial)
		if k%2 == 0 {
			b = b.neg()
		}
		b = c.divInt(b, d(k))
		bound := b.upper().mul(grow)
		if bound.cmp(last) >= 0 {
			return sum.widenLike(last, a.IsReal()) // the terms grow from here on
		}
		sum = c.Add(sum, c.scale(power, b))
		last = bound
		if bound.log2() < -float64(c.Prec) {
			return sum.widenLike(bound, a.IsReal())
		}
		power = c.Mul(power, step)
		grow = grow.mul(growStep)
	}
}

// rising is z*(z+1)*...*(z+n-1).
func (c Ctx) rising(z Complex, n int) Complex {
	w := Ctx{c.Prec + 24, c.work}
	out := FromInt(1)
	for k := range n {
		w.tick(4)
		out = w.Mul(out, w.addInt(z, int64(k)))
	}
	return out
}

// Gamma is the gamma function. Left of the line Re z = 1/2 it uses Gamma(z)*Gamma(1-z) = pi/sin(pi z) (NIST 5.5.3).
func (c Ctx) Gamma(z Complex) Complex {
	c.checkPole(z, "the gamma function")
	if z.IsReal() {
		if n, ok := z.Re.smallInt(); ok && float64(n) < 64+2*float64(c.Prec) {
			c.tick(n / 4)
			return FromReal(c.round(BigInt(new(big.Int).MulRange(1, int64(n-1)))))
		}
	}
	w := Ctx{c.Prec + 32, c.work}
	if z.Re.approx() < 0.5 {
		return c.roundC(w.Div(FromReal(w.pi()), w.Mul(w.sinPi(z), w.Gamma(w.Sub(FromInt(1), z)))))
	}
	n := w.shiftCount(z.Re.approx())
	a := w.addInt(z, int64(n))
	v := w.more(math.Max(0, 2*a.log2()))
	return c.roundC(w.Div(w.Exp(v.stirling(a)), w.rising(z, n)))
}

// RGamma is 1/Gamma(z), 0 at the poles.
func (c Ctx) RGamma(z Complex) Complex {
	if isPole(z) {
		return FromInt(0)
	}
	w := Ctx{c.Prec + 32, c.work}
	if z.Re.approx() < 0.5 {
		return c.roundC(w.Div(w.Mul(w.sinPi(z), w.Gamma(w.Sub(FromInt(1), z))), FromReal(w.pi())))
	}
	return c.invC(w.Gamma(z))
}

// isPole reports 0, -1, -2, ... exactly.
func isPole(z Complex) bool {
	if !z.IsReal() {
		return false
	}
	n, ok := z.Re.isInt()
	return ok && n.Sign() <= 0
}

func (c Ctx) checkPole(z Complex, what string) {
	if isPole(z) {
		stop(Undefined, what+" at a pole")
	}
	if z.Im.HasZero() && z.Re.approx() < 0.5 && !z.Re.Exact() {
		near := Real{mid: new(big.Float).SetInt(nearestInt(z.Re.mid))}
		if (Ctx{Prec: z.Re.mid.Prec() + 64}).sub(z.Re, near).HasZero() {
			stop(Precision, "an argument cannot be told from a pole of "+what)
		}
	}
}

// sinPi is sin(pi z), with the integer nearest to Re z taken off exactly.
func (c Ctx) sinPi(z Complex) Complex { s, _ := c.sinCosPi(z); return s }

func (c Ctx) sinCosPi(z Complex) (sin, cos Complex) {
	n := nearestInt(z.Re.mid)
	w := Ctx{c.Prec + 16, c.work}
	exact := Ctx{Prec: max(c.Prec, z.Re.mid.Prec()) + 64}
	t := Complex{exact.sub(z.Re, BigInt(n)), z.Im}
	sin, cos = w.sinCosC(w.scale(t, w.pi()))
	if z.IsReal() && t.Re.Exact() {
		if half := shift(t.Re.abs(), 1); half.Exact() && half.mid.Cmp(big.NewFloat(1)) == 0 {
			sin, cos = FromInt(int64(t.Re.mid.Sign())), FromInt(0)
		}
	}
	if n.Bit(0) == 1 {
		sin, cos = sin.Neg(), cos.Neg()
	}
	return sin, cos
}

// LogGamma is the logarithm of the gamma function that is analytic off the negative real axis and real for
// z > 0; on the negative axis it is the limit from above. It is log Gamma(z+N) - sum Log(z+k). The sum is the
// principal logarithm of the product, moved by the multiple of 2 pi i that the sum of the arguments shows.
//
// Far to the left it is log pi - log Gamma(1-z) - L(z), where for Im z > 0
// L(z) = -i pi z + i pi/2 - log 2 + Log(1 - e^(2 pi i z)) is the logarithm of sin(pi z) that is real at z = 1/2:
// both sides are analytic there, and |e^(2 pi i z)| < 1.
func (c Ctx) LogGamma(z Complex) Complex {
	c.checkPole(z, "log Gamma")
	w := Ctx{c.Prec + 32, c.work}
	if x := z.Re.approx(); x < -float64(c.Prec)-16 {
		above, known := z.Im.sign()
		if !known {
			stop(Precision, "the side of a branch cut is not decided")
		}
		if above < 0 {
			return c.LogGamma(z.conj()).conj()
		}
		w = w.more(2 * math.Log2(-x))
		// e^(2 pi i z) from the fractional part of Re z
		n := nearestInt(z.Re.mid)
		t := Complex{Ctx{Prec: w.Prec + z.Re.mid.Prec()}.sub(z.Re, BigInt(n)), z.Im}
		q := w.Exp(w.scale(shiftC(t, 1), w.pi()).mulI())
		l := w.Log(w.Sub(FromInt(1), q))
		l = w.Sub(l, w.scale(z, w.pi()).mulI())
		l = w.Add(l, Complex{w.log2().neg(), shift(w.pi(), -1)})
		out := w.Sub(FromReal(w.log(w.pi())), w.LogGamma(w.Sub(FromInt(1), z)))
		return c.roundC(w.Sub(out, l))
	}
	n := w.shiftCount(z.Re.approx())
	out := w.stirling(w.addInt(z, int64(n)))
	if n == 0 {
		return c.roundC(out)
	}
	product := w.Log(w.rising(z, n))
	if z.IsReal() && z.Re.mid.Sign() > 0 {
		return c.roundC(w.Sub(out, product))
	}
	low := Ctx{64, c.work}
	turns := Int(0)
	for k := range n {
		turns = low.add(turns, low.arg(low.addInt(z, int64(k))))
	}
	turns = low.div(low.sub(turns, product.Im), shift(low.pi(), 1))
	whole := nearestInt(turns.mid)
	if low.sub(turns, BigInt(whole)).upper().cmp(pow2(-2)) > 0 {
		stop(Precision, "the branch of log Gamma is not decided")
	}
	product.Im = w.add(product.Im, w.mul(BigInt(whole), shift(w.pi(), 1)))
	return c.roundC(w.Sub(out, product))
}

// Digamma is psi(z) = Gamma'(z)/Gamma(z), with psi(1-z) - psi(z) = pi*cot(pi z) (NIST 5.5.4) on the left.
func (c Ctx) Digamma(z Complex) Complex {
	c.checkPole(z, "digamma")
	w := Ctx{c.Prec + 32, c.work}
	if z.Re.approx() < -8 {
		s, co := w.sinCosPi(z)
		return c.roundC(w.Sub(w.Digamma(w.Sub(FromInt(1), z)), w.scale(w.Div(co, s), w.pi())))
	}
	n := w.shiftCount(z.Re.approx())
	a := w.addInt(z, int64(n))
	inv := w.invC(a)
	out := w.Sub(w.Log(a), shiftC(inv, -1))
	out = w.Sub(out, w.asymptotic(a, inv, 2, func(k int) int64 { return int64(2 * k) }))
	for k := range n {
		w.tick(8)
		out = w.Sub(out, w.invC(w.addInt(z, int64(k))))
	}
	return c.roundC(out)
}
