package ball

import (
	"math"
	"math/big"
)

// HurwitzZeta is zeta(s, a) = sum_{k>=0} (a+k)^(-s), continued in s, with principal powers of a+k also where
// Re a <= 0. By Euler-Maclaurin summation (NIST 2.10.1, 25.11.5), with b = a+N, x = Re b > 0,
//
//	zeta(s, a) = sum_{k<N} (a+k)^(-s) + b^(1-s)/(s-1) + b^(-s)/2
//	             + sum_{j=1..M} B_2j/(2j)!*(s)_(2j-1)*b^(-s-2j+1) + R,
//	R = -int_0^inf B_2M(t-floor t)/(2M)!*(s)_(2M)*(b+t)^(-s-2M) dt.
//
// |(b+t)^(-s-2M)| <= (x+t)^(-sigma-2M)*e^(|tau|*pi/2) for s = sigma+i*tau, so where sigma+2M > 1
// |R| <= |B_2M|/(2M)!*|(s)_(2M)|*e^(|tau|*pi/2)*x^(1-sigma-2M)/(sigma+2M-1).
func (c Ctx) HurwitzZeta(s, a Complex) Complex {
	v, _ := c.hurwitz(s, a, false)
	return v
}

// hurwitz is zeta(s, a), and with slope its derivative in s. The formula is differentiated term by term. R is
// entire in s where the bound holds, so by Cauchy's estimate on the circle of radius 1 its derivative is at most
// the bound of R there: that with sigma-1, |tau|+1 and |s|+1.
func (c Ctx) hurwitz(s, a Complex, slope bool) (value, derivative Complex) {
	w := c.more(32 + 2*math.Max(0, s.log2()))
	pole := w.addInt(s, -1)
	if pole.IsZero() {
		stop(Undefined, "the zeta function at its pole 1")
	}
	real := s.IsReal() && a.IsReal() && a.Re.mid.Sign() > 0
	n := w.shiftCount(a.Re.approx() - math.Abs(s.Re.approx())/6 - math.Abs(s.Im.approx())/6)
	sum, dsum := FromInt(0), FromInt(0)
	order, wholeOrder := 0, false
	if s.IsReal() {
		order, wholeOrder = s.Re.smallInt()
	}
	real = real || wholeOrder && !slope && a.IsReal() // the powers are real where b < 0, too
	// term is b^(-s) and Log b.
	term := func(b Complex) (p, l Complex) {
		if b.IsZero() {
			if sign, known := s.Re.sign(); known && sign < 0 {
				return b, b // b^(-s)*Log b is 0 there too
			}
			stop(Undefined, "the zeta function at a pole")
		}
		if b.HasZero() {
			stop(Precision, "an argument cannot be told from a pole of the zeta function")
		}
		if slope || !wholeOrder {
			l = w.Log(b)
		}
		if wholeOrder {
			w.tick(2 * bitsOf(order))
			return w.PowInt(b, int64(-order)), l
		}
		w.tick(int(math.Sqrt(float64(w.Prec))) * 4)
		return w.Exp(w.Mul(s, l).Neg()), l
	}
	for k := range n {
		p, l := term(w.addInt(a, int64(k)))
		sum = w.Add(sum, p)
		if slope {
			dsum = w.Sub(dsum, w.Mul(l, p))
		}
	}
	b := w.addInt(a, int64(n))
	p, l := term(b)
	tail, dtail := w.zetaRest(s, b, p, l, slope, real)
	return c.roundC(w.Add(sum, tail)), c.roundC(w.Add(dsum, dtail))
}

// zetaRest is zeta(s, b) by the formula with N = 0, and with slope its derivative in s, for p = b^(-s) and l = Log b.
func (c Ctx) zetaRest(s, b, p, l Complex, slope, real bool) (sum, dsum Complex) {
	inv := c.invC(c.addInt(s, -1))
	lead := c.Mul(c.Mul(p, b), inv)
	sum, dsum = c.Add(lead, shiftC(p, -1)), FromInt(0)
	if slope {
		dsum = c.Add(c.Mul(lead, c.Add(l, inv)), shiftC(c.Mul(l, p), -1)).Neg()
	}
	ib := c.invC(b)
	ib2 := c.Mul(ib, ib)
	x := b.Re.lower()
	if x.f == 0 || b.Re.mid.Sign() < 0 {
		stop(Precision, "the argument of the zeta function is not known well enough")
	}
	sigma, tau, size := s.Re.approx(), math.Abs(s.Im.approx())+1e-9, s.upper().float()
	sigma -= s.Re.rad.float() + 1e-9*(1+math.Abs(sigma))
	tau += s.Im.rad.float()
	if slope {
		sigma, tau, size = sigma-1, tau+1, size+1
	}
	logX := x.log2() * math.Ln2
	logX -= 1e-9 * (1 + math.Abs(logX))
	risingBound := Mag{0.5, 1} // of (s)_(2M)
	power := c.Mul(p, ib)      // b^(-s-2j+1)
	rise, drise := s, FromInt(1)
	row := c.newBernoulliRow()
	target := math.Min(sum.log2(), 0) - float64(c.Prec)
	last := infinite
	for j := 1; ; j++ {
		c.tick(16)
		coef := row.next()
		risingBound = risingBound.mul(magFloat(size + float64(2*j-2))).mul(magFloat(size + float64(2*j-1)))
		bound := infinite
		if e := sigma + float64(2*j) - 1; e > 0.5 {
			// x^(-e): e*logX is off by less than e*|logX|*2^-50, which magExp allows for
			bound = coef.upper().mul(risingBound).mul(magExp(tau*1.5707963268 - e*logX)).mul(magFloat(1 / e))
			if bound.cmp(last) >= 0 {
				break // the terms grow from here on
			}
		}
		t := c.scale(power, coef)
		if j%2 == 0 {
			t = t.Neg()
		}
		sum = c.Add(sum, c.Mul(t, rise))
		if slope {
			dsum = c.Add(dsum, c.Mul(t, c.Sub(drise, c.Mul(l, rise))))
		}
		last = bound
		if rise.IsZero() && !slope {
			last = Mag{} // (s)_(2M) is 0: the sum ends
			break
		}
		if bound.log2() < target {
			break
		}
		for i := int64(2*j - 1); i <= int64(2*j); i++ {
			f := c.addInt(s, i)
			if slope {
				drise = c.Add(c.Mul(drise, f), rise)
			}
			rise = c.Mul(rise, f)
		}
		power = c.Mul(power, ib2)
	}
	return sum.widenLike(last, real), dsum.widenLike(last, real)
}

// zetaLadder gives zeta(s), zeta(s+1), zeta(s+2), ... for Re s > 1, keeping the powers j^(-s).
type zetaLadder struct {
	c      Ctx
	s      Complex
	powers []Complex // (j+2)^(-s)
	last   Complex   // N^(-s), N = len(powers)+2
}

func (c Ctx) newZetaLadder(s Complex) *zetaLadder {
	l := &zetaLadder{c: c, s: s}
	n := c.shiftCount(1 - s.upper().float()/6)
	at := func(j int64) Complex {
		c.tick(int(math.Sqrt(float64(c.Prec))) * 4)
		return c.Exp(c.scale(s, c.log(Int(j))).Neg())
	}
	for j := 2; j < n; j++ {
		l.powers = append(l.powers, at(int64(j)))
	}
	l.last = at(int64(len(l.powers) + 2))
	return l
}

func (l *zetaLadder) next() Complex {
	c, sigma := l.c, l.s.Re.approx()-1e-6
	n := int64(len(l.powers) + 2)
	sum := FromInt(1)
	short := false
	c.tick(2 * len(l.powers))
	for i, p := range l.powers {
		j := float64(i + 2)
		if !short && (sigma-1)*math.Log2(j) > float64(c.Prec)+2 {
			// sum_{i >= j} i^(-sigma) <= 2*j^(1-sigma)
			sum = sum.widenLike(magExp(-(sigma-1)*math.Log(j)).mul(pow2(1)), l.s.IsReal())
			short = true
			l.powers = l.powers[:i] // no later value needs the rest
			break
		}
		sum = c.Add(sum, p)
		l.powers[i] = c.divReal(p, Int(int64(i+2)))
	}
	if !short {
		rest, _ := c.zetaRest(l.s, FromInt(n), l.last, Complex{}, false, l.s.IsReal())
		sum = c.Add(sum, rest)
		l.last = c.divReal(l.last, Int(n))
	}
	l.s = c.addInt(l.s, 1)
	return sum
}

func bitsOf(n int) int { return big.NewInt(int64(n)).BitLen() }

// Zeta is the Riemann zeta function. At 0, -1, -2, ... it is -B_(n+1)/(n+1) (NIST 25.6.3), and left of 0
// zeta(s) = 2*(2 pi)^(s-1)*sin(pi s/2)*Gamma(1-s)*zeta(1-s) (NIST 25.4.1).
func (c Ctx) Zeta(s Complex) Complex {
	if q, ok := ZetaRat(s); ok {
		return FromReal(c.Rat(q))
	}
	if s.IsReal() {
		if n, ok := s.Re.smallInt(); ok && n > 1 && float64(n)*math.Log2(float64(c.Prec)) > float64(c.Prec) {
			return FromReal(c.zetaSum(n))
		}
	}
	if s.Re.approx() < 0 {
		w := c.more(32 + math.Max(0, s.log2()))
		t := w.Sub(FromInt(1), s)
		v := w.Mul(w.Gamma(t), w.Zeta(t))
		v = w.Mul(v, w.sinPi(shiftC(s, -1)))
		v = w.Mul(v, w.Exp(w.scale(t.Neg(), w.log(shift(w.pi(), 1)))))
		return c.roundC(shiftC(v, 1))
	}
	return c.HurwitzZeta(s, FromInt(1))
}

// ZetaRat is zeta(s) where s is 0 or a negative integer: a rational number.
func ZetaRat(s Complex) (*big.Rat, bool) {
	if !s.IsReal() {
		return nil, false
	}
	n, ok := s.Re.smallInt()
	if !ok || n > 0 || n < -3000 {
		return nil, false
	}
	switch {
	case n == 0:
		return big.NewRat(-1, 2), true
	case n%2 == 0:
		return new(big.Rat), true
	}
	return new(big.Rat).Mul(bernoulliRat((1-n)/2), big.NewRat(-1, int64(1-n))), true
}

// Polygamma is the n-th derivative of digamma, (-1)^(n+1)*n!*zeta(n+1, z) for n >= 1 (NIST 25.11.12).
//
// For n = -m < 0 it is the m-fold integral of digamma from 0: log Gamma(z) for m = 1, and for m >= 2
// int_0^z (z-t)^(m-2)/(m-2)!*log Gamma(t) dt. With zeta' the derivative in the first argument and H the harmonic
// numbers, h_m(z) = (zeta'(1-m, z) - H_(m-1)*B_m(z)/m)/(m-1)! has the derivative h_(m-1), from
// d/dz zeta(s,z) = -s*zeta(s+1,z) (25.11.17) and zeta(-n,z) = -B_(n+1)(z)/(n+1) (25.11.14), and
// h_1 = log Gamma - log(2 pi)/2 (25.11.18). So the integral is h_m(z) + sum_{j=1..m} c_j*z^(m-j)/(m-j)! with
// c_1 = log(2 pi)/2 and c_j = -h_j(0) = -h_j(1).
func (c Ctx) Polygamma(n int, z Complex) Complex {
	switch {
	case n == 0:
		return c.Digamma(z)
	case n == -1:
		return c.LogGamma(z)
	case n > 0:
		c.checkPole(z, "polygamma")
		w := c.more(16)
		v := w.scale(w.HurwitzZeta(FromInt(int64(n+1)), z), w.round(BigInt(new(big.Int).MulRange(1, int64(n)))))
		if n%2 == 0 {
			v = v.Neg()
		}
		return c.roundC(v)
	case n < -200:
		stop(Limit, "the order of polygamma is too low")
	}
	if z.IsZero() {
		return FromInt(0)
	}
	m := -n
	w := c.more(64 + float64(4*m))
	out := w.loggammaIntegral(m, z)
	power := FromInt(1) // z^(m-j)/(m-j)!
	for j := m; j >= 1; j-- {
		var constant Complex
		if j == 1 {
			constant = FromReal(shift(w.log(shift(w.pi(), 1)), -1))
		} else {
			constant = w.loggammaIntegral(j, FromInt(1)).Neg()
		}
		out = w.Add(out, w.Mul(constant, power))
		power = w.Div(w.Mul(power, z), FromInt(int64(m-j+1)))
	}
	return c.roundC(out)
}

// loggammaIntegral is h_m(z) of Polygamma, m >= 2.
func (c Ctx) loggammaIntegral(m int, z Complex) Complex {
	_, d := c.hurwitz(FromInt(int64(1-m)), z, true)
	harmonic := new(big.Rat)
	for k := 1; k < m; k++ {
		harmonic.Add(harmonic, big.NewRat(1, int64(k)))
	}
	harmonic.Mul(harmonic, big.NewRat(1, int64(m)))
	d = c.Sub(d, c.scale(c.bernoulliPoly(m, z), c.Rat(harmonic)))
	return c.divReal(d, BigInt(new(big.Int).MulRange(1, int64(m-1))))
}

// bernoulliPoly is B_n(z) = sum_k C(n,k)*B_k*z^(n-k) (NIST 24.2.5).
func (c Ctx) bernoulliPoly(n int, z Complex) Complex {
	out := FromInt(0)
	for k := 0; k <= n; k++ {
		b := new(big.Rat)
		switch {
		case k == 1:
			b.SetFrac64(-1, 2)
		case k%2 == 0:
			b.Set(bernoulliRat(k / 2))
		}
		b.Mul(b, new(big.Rat).SetInt(new(big.Int).Binomial(int64(n), int64(k))))
		out = c.Add(c.Mul(out, z), FromReal(c.Rat(b)))
	}
	return out
}
