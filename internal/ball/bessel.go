package ball

import "math"

// The Bessel functions J, Y, I and K, principal branches with the cut along the negative real axis, where they are
// continuous from above (arg z = pi).
//
// Small and moderate |z|: the power series (NIST 10.2.2, 10.25.2) and, for the second kind, 10.2.3 and 10.27.4, or
// 10.8.1 and 10.31.1 at a whole order. Large |z|: K by its asymptotic expansion with Olver's error bound (10.40.10 -
// 10.40.12), and the others from K at i*z and -i*z.

// besselLarge reports a |z| for which the asymptotic expansion of K reaches the precision: its least term is about
// e^(-2|z|).
func (c Ctx) besselLarge(nu, z Complex) bool {
	r, n := z.lower().float(), nu.upper().float()
	return 2*r*bitsPerE > float64(c.Prec)*1.1+40 && r > n*n/4
}

func (c Ctx) checkBesselArgument(z Complex) {
	if z.HasZero() && !z.IsZero() {
		stop(Precision, "an argument cannot be told from 0")
	}
}

// besselKLarge is sqrt(pi/(2z))*e^(-z)*(sum_{k<l} a_k(nu)/z^k + R_l) for |ph z| <= pi, with
// |R_l| <= 2*|a_l|*V(l)*exp(|nu^2-1/4|*V(1)), V(l) = |z|^(-l) for |ph z| <= pi/2 and chi(l)*|z|^(-l) beyond, and
// chi(l) = sqrt(pi)*Gamma(l/2+1)/Gamma(l/2+1/2) <= sqrt(pi*(l/2+1)).
func (c Ctx) besselKLarge(nu, z Complex) Complex {
	w := c.more(24 + 2*math.Max(0, nu.log2()))
	r := z.lower()
	left := z.Re.lower().f == 0 || z.Re.mid.Sign() < 0
	left = left && !z.Re.IsZero()
	chi := func(l int) Mag {
		if !left {
			return Mag{0.5, 1}
		}
		return magFloat(math.Sqrt(math.Pi * (float64(l)/2 + 1)))
	}
	four := shiftC(w.Mul(nu, nu), 2) // 4*nu^2
	delta := shiftC(w.addInt(four, -1), -2).upper()
	factor := magExp(delta.mul(chi(1)).div(r).float()).mul(pow2(1))
	inv := w.invC(z)
	sum, term := FromInt(1), FromInt(1)
	last := infinite
	real := nu.IsReal() && z.IsReal() && !left // for z < 0 the rest is complex
	for k := int64(1); ; k++ {
		w.tick(12)
		// a_k = a_(k-1)*(4*nu^2-(2k-1)^2)/(8k) (10.17.1)
		term = w.divReal(w.Mul(w.Mul(term, w.addInt(four, -(2*k-1)*(2*k-1))), inv), Int(8*k))
		if term.IsZero() {
			break // nu is half an odd integer: the expansion ends
		}
		bound := term.upper().mul(chi(int(k))).mul(factor)
		if bound.cmp(last) >= 0 {
			sum = sum.widenLike(last, real)
			break
		}
		if bound.log2() < -float64(w.Prec) {
			sum = sum.widenLike(bound, real)
			break
		}
		last = bound
		sum = w.Add(sum, term)
	}
	root := w.Div(w.Sqrt(FromReal(shift(w.pi(), -1))), w.Sqrt(z))
	return c.roundC(w.Mul(w.Mul(root, w.Exp(z.Neg())), sum))
}

// hankelLarge is H1 and H2 for Re z >= 0: H1 = 2/(pi i)*e^(-nu*pi*i/2)*K(-i z) and
// H2 = -2/(pi i)*e^(nu*pi*i/2)*K(i z) (NIST 10.27.8).
func (c Ctx) hankelLarge(nu, z Complex) (h1, h2 Complex) {
	w := c.more(16 + math.Max(0, nu.log2()))
	turn := w.scale(shiftC(nu, -1), w.pi()).mulI() // nu*pi*i/2
	scale := w.inv(shift(w.pi(), -1))
	h1 = w.scale(w.Mul(w.Exp(turn.Neg()), w.besselKLarge(nu, z.mulNegI())), scale).mulNegI()
	h2 = w.scale(w.Mul(w.Exp(turn), w.besselKLarge(nu, z.mulI())), scale).mulI()
	return h1, h2
}

// besselSeries is (z/2)^nu/Gamma(nu+1)*0F1(; nu+1; sign*z^2/4): J for sign = -1 and I for sign = 1.
func (c Ctx) besselSeries(nu, z Complex, sign int) Complex {
	size := entire(z)
	flip := false
	if nu.IsReal() {
		if n, ok := nu.Re.smallInt(); ok && n < 0 {
			nu = nu.Neg() // J_(-n) = (-1)^n*J_n, I_(-n) = I_n (10.4.1, 10.27.1)
			flip = sign < 0 && n%2 != 0
		}
	}
	w := c.more(bitsPerE*size + 24 + math.Max(0, nu.log2()))
	if z.IsZero() {
		if nu.IsZero() {
			return FromInt(1)
		}
		s, known := nu.Re.sign()
		if known && s > 0 {
			return FromInt(0)
		}
		if !known {
			stop(Precision, "the sign of an order is not decided")
		}
		stop(Undefined, "a Bessel function at its singularity 0")
	}
	halfZ := shiftC(z, -1)
	x := w.Mul(halfZ, halfZ)
	if sign < 0 {
		x = x.Neg()
	}
	order := w.addInt(nu, 1)
	v := w.Mul(w.Mul(w.Pow(halfZ, nu), w.RGamma(order)), w.hyp(nil, []Complex{order}, x))
	if flip {
		v = v.Neg()
	}
	return c.roundC(v)
}

// BesselJ is the Bessel function of the first kind.
func (c Ctx) BesselJ(nu, z Complex) Complex {
	c.checkBesselArgument(z)
	if !c.besselLarge(nu, z) {
		return c.besselSeries(nu, z, -1)
	}
	if z.Re.approx() < 0 {
		// J_nu(z) = e^(+-nu*pi*i)*J_nu(-z) (10.11.1), + for z above the cut
		w := c.more(16 + math.Max(0, nu.log2()))
		return c.roundC(w.Mul(w.halfTurn(nu, z), w.BesselJ(nu, z.Neg())))
	}
	h1, h2 := c.hankelLarge(nu, z)
	return realWhere(shiftC(c.Add(h1, h2), -1), nu, z)
}

// halfTurn is e^(nu*pi*i) for z above the cut or on it, and e^(-nu*pi*i) below, for a z on the left; +-1 for a whole nu.
func (c Ctx) halfTurn(nu, z Complex) Complex {
	if nu.IsReal() {
		if n, ok := nu.Re.smallInt(); ok {
			return FromInt(int64(1 - 2*(n&1)))
		}
	}
	sin, cos := c.sinCosPi(nu)
	if !turnsUp(z) {
		sin = sin.Neg()
	}
	return c.Add(cos, sin.mulI())
}

// turnsUp reports a z on the left that is above the cut, or on it.
func turnsUp(z Complex) bool {
	if z.IsReal() {
		return true
	}
	s, known := z.Im.sign()
	if !known {
		stop(Precision, "the side of a branch cut is not decided")
	}
	return s > 0
}

// realWhere drops the imaginary part of a value that is real: at a real order and z > 0.
func realWhere(v, nu, z Complex) Complex {
	if nu.IsReal() && z.IsReal() && z.Re.mid.Sign() > 0 {
		v.Im = Int(0)
	}
	return v
}

// BesselY is the Bessel function of the second kind.
func (c Ctx) BesselY(nu, z Complex) Complex {
	c.checkBesselArgument(z)
	if z.IsZero() {
		stop(Undefined, "a Bessel function at its singularity 0")
	}
	if c.besselLarge(nu, z) {
		if z.Re.approx() < 0 {
			// Y_nu(-u) = e^(-+nu*pi*i)*Y_nu(u) +- 2i*cos(nu*pi)*J_nu(u) (10.11.2)
			w := c.more(16 + math.Max(0, nu.log2()))
			u := z.Neg()
			_, cos := w.sinCosPi(nu)
			second := shiftC(w.Mul(cos, w.BesselJ(nu, u)), 1).mulI()
			if !turnsUp(z) {
				second = second.Neg()
			}
			return c.roundC(w.Add(w.Mul(w.invC(w.halfTurn(nu, z)), w.BesselY(nu, u)), second))
		}
		h1, h2 := c.hankelLarge(nu, z)
		return realWhere(shiftC(c.Sub(h1, h2), -1).mulNegI(), nu, z)
	}
	w := c.more(24 + math.Max(0, nu.log2()))
	if nu.IsReal() {
		if n, ok := nu.Re.smallInt(); ok {
			v := w.besselSecondInt(max(n, -n), z, false)
			if n < 0 && n%2 != 0 {
				v = v.Neg() // 10.4.1
			}
			return c.roundC(v)
		}
	}
	sin, cos := w.sinCosPi(nu)
	return c.roundC(w.Div(w.Sub(w.Mul(w.besselSeries(nu, z, -1), cos), w.besselSeries(nu.Neg(), z, -1)), sin))
}

// BesselI is the modified Bessel function of the first kind.
func (c Ctx) BesselI(nu, z Complex) Complex {
	c.checkBesselArgument(z)
	if !c.besselLarge(nu, z) {
		return c.besselSeries(nu, z, 1)
	}
	// I_nu(z) = e^(-+nu*pi*i/2)*J_nu(+-i*z) (10.27.6), with the sign that puts +-i*z on the right
	w := c.more(16 + math.Max(0, nu.log2()))
	turn := w.scale(shiftC(nu, -1), w.pi()).mulI()
	var v Complex
	if z.Im.mid.Sign() > 0 || z.IsReal() && z.Re.mid.Sign() < 0 {
		v = w.Mul(w.Exp(turn), w.besselJRight(nu, z.mulNegI()))
	} else {
		v = w.Mul(w.Exp(turn.Neg()), w.besselJRight(nu, z.mulI()))
	}
	return c.roundC(realWhere(v, nu, z))
}

// besselJRight is BesselJ by the large-argument route for a z with Re z >= 0, or whose real part cannot be told from 0.
func (c Ctx) besselJRight(nu, z Complex) Complex {
	h1, h2 := c.hankelLarge(nu, z)
	return shiftC(c.Add(h1, h2), -1)
}

// BesselK is the modified Bessel function of the second kind.
func (c Ctx) BesselK(nu, z Complex) Complex {
	c.checkBesselArgument(z)
	if z.IsZero() {
		stop(Undefined, "a Bessel function at its singularity 0")
	}
	if c.besselLarge(nu, z) {
		return c.besselKLarge(nu, z)
	}
	w := c.more(24 + math.Max(0, nu.log2()) + bitsPerE*(entire(z)+math.Max(0, z.Re.approx())))
	if nu.IsReal() {
		if n, ok := nu.Re.smallInt(); ok {
			return c.roundC(w.besselSecondInt(max(n, -n), z, true)) // K_(-n) = K_n (10.27.3)
		}
	}
	v := w.Div(w.Sub(w.besselSeries(nu.Neg(), z, 1), w.besselSeries(nu, z, 1)), w.sinPi(nu))
	return c.roundC(w.scale(v, shift(w.pi(), -1)))
}

// besselSecondInt is Y_n(z) (NIST 10.8.1), or with modified K_n(z) (10.31.1), for n >= 0. With q = -z^2/4 (z^2/4),
//
//	pi*Y_n = -(z/2)^(-n)*A(-q) + 2*Log(z/2)*J_n - (z/2)^n*B(q),
//	2*K_n  =  (z/2)^(-n)*A(-q) + (-1)^(n+1)*2*Log(z/2)*I_n + (-1)^n*(z/2)^n*B(q),
//
// A(t) = sum_{k<n} (n-k-1)!/k!*t^k and B(t) = sum_{k>=0} (psi(k+1)+psi(n+k+1))*t^k/(k!*(n+k)!).
func (c Ctx) besselSecondInt(n int, z Complex, modified bool) Complex {
	if float64(n) > 16*float64(c.Prec) {
		stop(Limit, "the order is too large")
	}
	size := entire(z)
	w := c.more(bitsPerE*size + 24)
	halfZ := shiftC(z, -1)
	square := w.Mul(halfZ, halfZ)
	q := square
	if !modified {
		q = square.Neg()
	}
	a := FromInt(0)
	if n > 0 {
		term := FromReal(w.factorial(n - 1))
		t := q.Neg()
		for k := 0; k < n; k++ {
			w.tick(12)
			a = w.Add(a, term)
			if k < n-1 {
				term = w.divReal(w.Mul(term, t), Int(int64(k+1)*int64(n-k-1)))
			}
		}
		a = w.Mul(a, w.PowInt(halfZ, int64(-n)))
	}
	// B, and sum = 0F1/n! for J_n or I_n
	psi := shift(w.EulerGamma().neg(), 1)
	for k := 1; k <= n; k++ {
		psi = w.add(psi, w.inv(Int(int64(k))))
	}
	term := w.divReal(FromInt(1), w.factorial(n))
	b, first := FromInt(0), FromInt(0)
	x := q.upper().float()
	for k := int64(0); ; k++ {
		w.tick(16)
		first = w.Add(first, term)
		b = w.Add(b, w.scale(term, psi))
		psi = w.add(psi, w.add(w.inv(Int(k+1)), w.inv(Int(int64(n)+k+1))))
		term = w.divReal(w.Mul(term, q), w.mul(Int(k+1), Int(int64(n)+k+1)))
		// |psi| grows by less than 2/(k+1) a step, so the terms of both sums fall by the factor rho from here on
		rho := x / (float64(k+2) * float64(int64(n)+k+2)) * 1.5
		if rho < 0.5 && k > 2 {
			t := term.upper().mul(psi.upper().add(pow2(0))).mul(pow2(1))
			if t.log2() < math.Min(first.log2(), b.log2())-float64(w.Prec) || term.IsZero() {
				real := z.IsReal()
				first, b = first.widenLike(t, real), b.widenLike(t, real)
				break
			}
		}
	}
	power := w.PowInt(halfZ, int64(n))
	logTerm := shiftC(w.Mul(w.Log(halfZ), w.Mul(power, first)), 1)
	b = w.Mul(b, power)
	if modified {
		v := w.Sub(b, logTerm)
		if n%2 == 1 {
			v = v.Neg()
		}
		return c.roundC(shiftC(w.Add(v, a), -1))
	}
	return c.roundC(w.divReal(w.Sub(w.Sub(logTerm, a), b), w.pi()))
}
