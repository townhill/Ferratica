package ball

import (
	"math"
	"math/big"
)

// Polylog is the polylogarithm Li_s(z) = sum_{k>=1} z^k/k^s, continued to the plane cut along [1, inf) (NIST 25.12.10).
// On the cut it is the limit from below.
//
//   - s = 0, -1, -2, ...: a rational function of z.
//   - |z| <= 3/4: the series. For Re s < 0 its terms may first grow; the ratio |z|*(1+1/k)^|sigma| bounds the tail.
//   - near the unit circle: the expansion in mu = Log z, 25.12.12, and its limit for s = 2, 3, ...
//   - further out: 25.12.13, which ties Li_s(z) to Li_s(1/z) by a Hurwitz zeta function.
func (c Ctx) Polylog(s, z Complex) Complex {
	v := c.polylog(s, z)
	if s.IsReal() && z.IsReal() && z.Re.approx() < 1 {
		v.Im = Int(0) // real left of the cut
	}
	return v
}

func (c Ctx) polylog(s, z Complex) Complex {
	if z.IsZero() {
		return z
	}
	w := c.more(24 + math.Max(0, s.log2()))
	order, whole := 0, false
	if s.IsReal() {
		order, whole = s.Re.smallInt()
	}
	below := w.Sub(FromInt(1), z)
	if below.IsZero() {
		sign, known := w.sub(s.Re, Int(1)).sign()
		if known && sign > 0 {
			return c.Zeta(s)
		}
		if !known {
			stop(Precision, "the order of a polylogarithm cannot be told from 1")
		}
		stop(Undefined, "the polylogarithm at its singularity 1")
	}
	if whole && order == 1 {
		return c.Log(below).Neg() // 25.12.2 is the case s = 2; -Log(1-z) for s = 1
	}
	if whole && order <= 0 && order > -2000 {
		return c.roundC(w.polylogRational(-order, below))
	}
	size := z.upper().float()
	if size <= 0.75 {
		return c.roundC(w.polylogSeries(s, z))
	}
	mu := w.Log(z)
	if mu.upper().float() < 4.2 {
		if whole {
			return c.roundC(w.polylogNearOneInt(order, mu))
		}
		return c.roundC(w.polylogNearOne(s, mu))
	}
	return c.roundC(w.polylogInversion(s, z, mu, order, whole))
}

// polylogRational is Li_(-n)(z) = sum_{k=0..n} (-1)^(n+k)*k!*S(n+1, k+1)*(1-z)^(-k-1), S the Stirling numbers of the second
// kind: z*d/dz applied n times to z/(1-z) = 1/(1-z) - 1.
func (c Ctx) polylogRational(n int, below Complex) Complex {
	inv := c.invC(below)
	if n == 0 {
		return c.addInt(inv, -1)
	}
	row := []*big.Int{big.NewInt(1)} // S(m, 1..m)
	for m := 2; m <= n+1; m++ {
		next := make([]*big.Int, m)
		for k := 1; k <= m; k++ {
			v := new(big.Int)
			if k <= m-1 {
				v.Mul(row[k-1], big.NewInt(int64(k)))
			}
			if k >= 2 {
				v.Add(v, row[k-2])
			}
			next[k-1] = v
		}
		row = next
	}
	sum, power, factorial := FromInt(0), inv, big.NewInt(1)
	for k := 0; k <= n; k++ {
		if k > 0 {
			factorial.Mul(factorial, big.NewInt(int64(k)))
			power = c.Mul(power, inv)
		}
		v := new(big.Int).Mul(row[k], factorial)
		if (n+k)%2 == 1 {
			v.Neg(v)
		}
		sum = c.Add(sum, c.scale(power, c.round(BigInt(v))))
	}
	return sum
}

func (c Ctx) polylogSeries(s, z Complex) Complex {
	size := z.upper().float()
	sigma := s.Re.approx() - s.Re.rad.float() - 1e-9
	order, whole := 0, false
	if s.IsReal() {
		order, whole = s.Re.smallInt()
	}
	whole = whole && order > 0
	real := s.IsReal() && z.IsReal()
	sum, power := z, z
	// |z|^k is bounded apart from the ball of the power, whose radius may grow by |Re z|+|Im z| > 1 a step.
	bound := z.upper()
	for k := int64(2); ; k++ {
		power = c.Mul(power, z)
		bound = bound.mul(z.upper())
		var term Complex
		if whole {
			c.tick(8 + bitsOf(order))
			term = c.divReal(power, c.powInt(Int(k), uint64(order)))
		} else {
			c.tick(4 * int(math.Sqrt(float64(c.Prec))))
			term = c.Mul(power, c.Exp(c.scale(s, c.log(Int(k))).Neg()))
		}
		sum = c.Add(sum, term)
		rho := size * (1 + 1e-9)
		if sigma < 0 {
			rho *= math.Pow(1+1/float64(k), -sigma)
		}
		if now := bound.mul(magFloat(math.Pow(float64(k), -sigma) * (1 + 1e-9))); rho < 1-1e-6 && now.log2() < z.log2()-float64(c.Prec) {
			return sum.widenLike(now.mul(magFloat(rho/(1-rho))), real)
		}
	}
}

// zetaTail bounds the terms zeta(s-k)*mu^k/k! from k = n on, where t = k-Re s >= 1: by 25.4.1
// |zeta(s-k)| <= 2*(2 pi)^(sigma-k-1)*e^(pi*|tau|/2)*Gamma(1-sigma+k)*zeta(1-sigma+k), so the ratio of these bounds is
// |mu|/(2 pi)*(k+1-sigma)/(k+1), at most |mu|/(2 pi)*(1+|sigma|/(k+1)).
func zetaTail(term Mag, mu, sigma float64, n int) (Mag, bool) {
	rho := mu / (2 * math.Pi) * (1 + math.Abs(sigma)/float64(n+1)) * (1 + 1e-9)
	if rho >= 1-1e-6 {
		return Mag{}, false
	}
	return term.mul(magFloat(1 / (1 - rho))), true
}

// polylogNearOneInt is, for n = 2, 3, ..., mu^(n-1)/(n-1)!*(H_(n-1) - Log(-mu)) + sum_{k != n-1} zeta(n-k)*mu^k/k!, the limit
// of 25.12.12. On the cut mu > 0 and Log(-mu) = log mu + pi*i, the limit from below.
func (c Ctx) polylogNearOneInt(n int, mu Complex) Complex {
	size := mu.upper().float()
	sum, power := FromInt(0), FromInt(1) // mu^k/k!
	harmonic := new(big.Rat)
	var row *bernoulliRow
	for k := 0; ; k++ {
		c.tick(8)
		if k > 0 {
			power = c.divReal(c.Mul(power, mu), Int(int64(k)))
		}
		switch {
		case k < n-1:
			sum = c.Add(sum, c.Mul(power, c.Zeta(FromInt(int64(n-k)))))
			harmonic.Add(harmonic, big.NewRat(1, int64(k+1)))
			continue
		case k == n-1:
			if mu.HasZero() {
				stop(Precision, "an argument cannot be told from 1")
			}
			sum = c.Add(sum, c.Mul(power, c.Sub(FromReal(c.Rat(harmonic)), c.Log(mu.Neg()))))
			continue
		case k == n:
			sum = c.Sub(sum, shiftC(power, -1))
			row = c.newBernoulliRow()
			continue
		case (k-n)%2 == 0:
			continue // zeta(-2j) = 0
		}
		// k = n-1+2j: zeta(1-2j) = -B_2j/(2j)
		j := (k - n + 1) / 2
		b := row.next()
		if j%2 == 0 {
			b = b.neg()
		}
		// b = B_2j/(2j)!; times (2j-1)!
		b = c.mul(b, c.factorial(2*j-1))
		term := c.scale(power, b.neg())
		sum = c.Add(sum, term)
		if term.log2() < sum.log2()-float64(c.Prec) || k > 64*int(c.Prec) {
			if tail, ok := zetaTail(term.upper(), size, float64(n), k); ok {
				return sum.widenLike(tail, mu.IsReal() && mu.Re.mid.Sign() < 0)
			}
		}
	}
}

// factorial is n!.
func (c Ctx) factorial(n int) Real {
	return c.Gamma(FromInt(int64(n + 1))).Re
}

// polylogNearOne is Gamma(1-s)*(-mu)^(s-1) + sum_{k>=0} zeta(s-k)*mu^k/k! (NIST 25.12.12). On the cut the principal power of
// -mu has the argument pi, the limit from below. Left of 0 the zeta values come from 25.4.1.
func (c Ctx) polylogNearOne(s, mu Complex) Complex {
	size := mu.upper().float()
	sigma := s.Re.approx()
	if mu.HasZero() {
		stop(Precision, "an argument cannot be told from 1")
	}
	head := c.Mul(c.Gamma(c.Sub(FromInt(1), s)), c.Pow(mu.Neg(), c.addInt(s, -1)))
	sum, power := head, FromInt(1)
	twoPi := shift(c.pi(), 1)
	var reflected Complex // 2*(2 pi)^(s-k-1)*Gamma(1-s+k)
	started := false
	var ladder *zetaLadder
	var sines [4]Complex // sin(pi (s-k)/2) for k mod 4
	for k := 0; ; k++ {
		c.tick(16)
		if k > 0 {
			power = c.divReal(c.Mul(power, mu), Int(int64(k)))
		}
		at := c.addInt(s, int64(-k))
		mirror := c.Sub(FromInt(1), at)
		var z Complex
		if at.Re.approx() > -4 {
			z = c.Zeta(at)
		} else {
			if !started {
				reflected = shiftC(c.Mul(c.Gamma(mirror), c.Exp(c.scale(mirror, c.log(twoPi)).Neg())), 1)
				started, ladder = true, c.newZetaLadder(mirror)
				for i := range sines {
					sines[(k+i)%4] = c.sinPi(shiftC(c.addInt(at, int64(-i)), -1))
				}
			}
			z = c.Mul(c.Mul(reflected, sines[k%4]), ladder.next())
			reflected = c.divReal(c.Mul(reflected, mirror), twoPi)
		}
		term := c.Mul(z, power)
		sum = c.Add(sum, term)
		if !started {
			continue
		}
		// the bound of the terms, without the sine
		bound := shiftC(reflected, 0).upper().mul(power.upper()).mul(magExp(1.5707963268*(math.Abs(s.Im.approx())+1e-6) + 0.1)).mul(magFloat(size + 1))
		if bound.log2() < sum.log2()-float64(c.Prec) || k > 64*int(c.Prec) {
			if tail, ok := zetaTail(bound, size, sigma, k); ok {
				return sum.widenLike(tail, s.IsReal() && mu.IsReal() && mu.Re.mid.Sign() < 0)
			}
		}
	}
}

// polylogInversion is Li_s(z) for |z| > 1 from Li_s(1/z). For s = 2, 3, ... it is
// (-1)^(s-1)*Li_s(1/z) - (2 pi i)^s/s!*B_s(1/2 + Log(-z)/(2 pi i)), 25.12.13 with 25.11.14 and 24.4.3. For other orders
// 25.12.13 is solved for the function outside the unit circle: with a = Log(1/z)/(2 pi i), 0 <= Re a < 1, Im a > 0,
//
//	Li_s(z) = e^(-pi i s)*((2 pi)^s*e^(pi i s/2)/Gamma(s)*zeta(1-s, a) - Li_s(1/z)).
//
// On the cut a = i*log z/(2 pi) is the value for z - i0, where a has the real part 0+: the limit from below.
func (c Ctx) polylogInversion(s, z, mu Complex, order int, whole bool) Complex {
	inner := c.polylogSeries(s, c.invC(z))
	twoPi := shift(c.pi(), 1)
	if whole {
		t := c.Div(c.Log(z.Neg()), Complex{Int(0), twoPi})
		poly := c.bernoulliPoly(order, Complex{c.add(t.Re, Float(0.5)), t.Im})
		poly = c.scale(poly, c.div(c.powInt(twoPi, uint64(order)), c.factorial(order)))
		for range order % 4 {
			poly = poly.mulI()
		}
		if order%2 == 0 {
			inner = inner.Neg()
		}
		return c.Sub(inner, poly)
	}
	a := c.divReal(mu.mulI(), twoPi) // Log(1/z)/(2 pi i) = i*Log(z)/(2 pi)
	if sign, known := a.Re.sign(); known && sign < 0 {
		a = c.addInt(a, 1)
	} else if !known {
		stop(Precision, "the side of a branch cut is not decided")
	}
	is := c.scale(s, c.pi()).mulI()
	v := c.Mul(c.Exp(c.Add(c.scale(s, c.log(twoPi)), shiftC(is, -1))), c.HurwitzZeta(c.Sub(FromInt(1), s), a))
	v = c.Mul(v, c.RGamma(s))
	return c.Mul(c.Exp(is.Neg()), c.Sub(v, inner))
}
