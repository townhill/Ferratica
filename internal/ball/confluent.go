package ball

import "math"

// Tricomi's confluent hypergeometric function and the parabolic cylinder functions (NIST Handbook, chapters 13 and 12).

// HypergeometricU is U(a, b, z), the solution of Kummer's equation that behaves like z^(-a) at infinity, on the principal
// branch (cut along (-inf, 0]).
//
// For a = 0, -1, ... and for a-b+1 = 0, -1, ... it is a polynomial, times z^(1-b) in the second case (13.2.7, 13.2.40).
// Otherwise it is 13.2.42 for b not an integer, and the limit 13.2.9 of that for b = 1, 2, ...; 13.2.40 takes the other
// integers there.
func (c Ctx) HypergeometricU(a, b, z Complex) Complex {
	if z.IsZero() {
		stop(Undefined, "HypergeometricU at 0")
	}
	size := entire(z)
	parameters := math.Max(0, a.log2()) + math.Max(0, b.log2())
	w := c.more(4*parameters + 2*bitsPerE*size + 32)
	real := bothReal(a, b, z)
	one := FromInt(1)
	other := w.addInt(w.Sub(a, b), 1)
	switch {
	case isPole(a):
		return c.roundC(w.tricomiPolynomial(a, b, z))
	case isPole(other):
		return c.roundC(w.Mul(w.Pow(z, w.Sub(one, b)), w.tricomiPolynomial(other, w.Sub(FromInt(2), b), z)))
	}
	whole, isInt := b.Re.isInt()
	if !isInt || !b.IsReal() {
		first := w.Mul(w.Mul(w.Gamma(w.Sub(one, b)), w.RGamma(other)), w.hyp([]Complex{a}, []Complex{b}, z))
		upper := w.Sub(FromInt(2), b)
		second := w.Mul(w.Mul(w.Gamma(w.addInt(b, -1)), w.RGamma(a)), w.hyp([]Complex{other}, []Complex{upper}, z))
		return c.roundC(w.Add(first, w.Mul(w.Pow(z, w.Sub(one, b)), second)))
	}
	if !whole.IsInt64() || whole.Int64() > 10000 || whole.Int64() < -10000 {
		stop(Limit, "the second parameter is too large")
	}
	n := whole.Int64() - 1
	var v Complex
	if n >= 0 {
		v = w.tricomiInteger(a, n, z)
	} else {
		v = w.Mul(w.PowInt(z, -n), w.tricomiInteger(other, -n, z))
	}
	if real && z.Re.approx() > 0 {
		v = realIf(v, true)
	}
	return c.roundC(v)
}

// tricomiPolynomial is U(-m, b, z) = (-1)^m*sum_s binomial(m, s)*(b+s)_(m-s)*(-z)^s (13.2.7).
func (c Ctx) tricomiPolynomial(a, b, z Complex) Complex {
	degree, ok := a.Neg().Re.isInt()
	if !ok || !degree.IsInt64() || degree.Int64() > 10000 {
		stop(Limit, "the degree is too large")
	}
	m := degree.Int64()
	// From the highest power down: the coefficient of (-z)^s is that of (-z)^(s+1) times (s+1)*(b+s)/(m-s).
	sum, term := FromInt(1), FromInt(1)
	minus := z.Neg()
	coefficients := []Complex{term}
	for s := m - 1; s >= 0; s-- {
		c.tick(8)
		term = c.divReal(c.Mul(c.scaleInt(term, s+1), c.addInt(b, s)), Int(m-s))
		coefficients = append(coefficients, term)
	}
	for i := 1; i < len(coefficients); i++ {
		sum = c.Add(c.Mul(sum, minus), coefficients[i])
	}
	if m%2 == 1 {
		sum = sum.Neg()
	}
	return sum
}

// tricomiInteger is U(a, n+1, z) for n = 0, 1, 2, ... (13.2.9):
//
//	(-1)^(n+1)/(n!*Gamma(a-n)) * sum_k (a)_k/((n+1)_k*k!)*z^k*(log z + psi(a+k) - psi(1+k) - psi(n+k+1))
//	  + 1/Gamma(a) * sum_{k=1..n} (k-1)!*(1-a+k)_(n-k)/(n-k)! * z^(-k).
func (c Ctx) tricomiInteger(a Complex, n int64, z Complex) Complex {
	bracket := c.Add(c.Log(z), c.Digamma(a))
	bracket = c.Add(bracket, FromReal(shift(c.EulerGamma(), 1)))
	for k := int64(1); k <= n; k++ {
		c.tick(2)
		bracket = c.Sub(bracket, FromReal(c.inv(Int(k))))
	}
	sum, term := FromInt(0), FromInt(1)
	largest := pow2(0)
	x, far := z.upper().float()*upward, a.upper().float()*upward
	for k := int64(0); ; k++ {
		c.tick(20)
		part := c.Mul(term, bracket)
		sum = c.Add(sum, part)
		largest = magMax(largest, part.upper())
		factor := c.addInt(a, k)
		term = c.divReal(c.Mul(c.Mul(term, factor), z), c.mul(Int(k+1), Int(n+k+1)))
		bracket = c.Add(bracket, c.Div(FromInt(1), factor))
		bracket = c.Sub(bracket, FromReal(c.add(c.inv(Int(k+1)), c.inv(Int(n+k+1)))))
		// From j = k+1 >= |a|+1 on, the terms fall by rho <= x*(j+|a|)/((j+1)*(j+n+1)) and the bracket grows by at most 3 a step.
		j := float64(k + 1)
		if j < far+1 {
			continue
		}
		rho := x * (j + far) / ((j + 1) * (j + float64(n) + 1)) * (1 + 1e-9)
		if rho >= 0.5 {
			continue
		}
		// sum_{i>=0} rho^i*(B+3i) <= 2B + 12*rho
		tail := term.upper().mul(bracket.upper().mul(pow2(1)).add(magFloat(6)))
		if tail.log2() < largest.log2()-float64(c.Prec) {
			sum = sum.widenLike(tail, bothReal(sum))
			break
		}
	}
	v := c.divReal(c.Mul(sum, c.RGamma(c.addInt(a, -n))), c.factorial(int(n)))
	if n%2 == 0 {
		v = v.Neg()
	}
	if n == 0 {
		return v
	}
	// The finite sum, from k = n down: the coefficient for k-1 is that for k times (k-a)/((k-1)*(n-k+1)).
	inverse := c.Div(FromInt(1), z)
	coefficient := FromReal(c.factorial(int(n - 1)))
	finite := FromInt(0)
	for k := n; k >= 1; k-- {
		c.tick(12)
		finite = c.Mul(c.Add(finite, FromInt(0)), inverse)
		finite = c.Add(finite, coefficient)
		if k > 1 {
			coefficient = c.divReal(c.Mul(coefficient, c.Sub(FromInt(k), a)), c.mul(Int(k-1), Int(n-k+1)))
		}
	}
	return c.Add(v, c.Mul(c.Mul(finite, inverse), c.RGamma(a)))
}

// parabolic are the even and the odd solution u1, u2 of w” = (z^2/4 + a)*w (12.4.1, 12.7.12, 12.7.13).
func (c Ctx) parabolic(a, z Complex) (even, odd Complex) {
	square := c.Mul(z, z)
	x := shiftC(square, -1)
	e := c.Exp(shiftC(square, -2).Neg())
	first := c.Add(shiftC(a, -1), FromReal(Float(0.25)))
	even = c.Mul(e, c.hyp([]Complex{first}, []Complex{half()}, x))
	odd = c.Mul(c.Mul(z, e), c.hyp([]Complex{c.Add(first, half())}, []Complex{FromReal(Float(1.5))}, x))
	return even, odd
}

// parabolicCtx has the bits for the cancellation between the two solutions, which grow like e^(|z|^2/4).
func (c Ctx) parabolicCtx(a, z Complex) Ctx {
	size := entire(z)
	entire(FromReal(Float(size * size)))
	return c.more(4*math.Max(0, a.log2()) + 2*bitsPerE*size*size + 32)
}

// ParabolicU is U(a, z) with the values 12.2.6 and 12.2.7 at 0. It is entire in z and in a.
func (c Ctx) ParabolicU(a, z Complex) Complex {
	w := c.parabolicCtx(a, z)
	even, odd := w.parabolic(a, z)
	h, quarter := shiftC(a, -1), FromReal(Float(0.25))
	root := FromReal(w.sqrt(w.pi()))
	power := w.Pow(FromInt(2), w.Add(h, quarter)) // 2^(a/2+1/4)
	at0 := w.Mul(w.Div(root, power), w.RGamma(w.Add(h, FromReal(Float(0.75)))))
	slope := w.Mul(w.Div(shiftC(root, 0), w.Div(power, w.Sqrt(FromInt(2)))), w.RGamma(w.Add(h, quarter)))
	return c.roundC(realIf(w.Sub(w.Mul(at0, even), w.Mul(slope, odd)), bothReal(a, z)))
}

// ParabolicV is V(a, z) with the values 12.2.8 and 12.2.9 at 0. It is entire in z and in a.
func (c Ctx) ParabolicV(a, z Complex) Complex {
	w := c.parabolicCtx(a, z)
	even, odd := w.parabolic(a, z)
	h, quarter, three := shiftC(a, -1), FromReal(Float(0.25)), FromReal(Float(0.75))
	pi := FromReal(w.pi())
	power := w.Pow(FromInt(2), w.Add(h, quarter))
	g := w.RGamma(w.Sub(three, h))
	at0 := w.Mul(w.Mul(w.Mul(pi, power), w.Mul(g, g)), w.RGamma(w.Add(quarter, h)))
	g = w.RGamma(w.Sub(quarter, h))
	slope := w.Mul(w.Mul(w.Mul(pi, w.Mul(power, w.Sqrt(FromInt(2)))), w.Mul(g, g)), w.RGamma(w.Add(three, h)))
	return c.roundC(realIf(w.Add(w.Mul(at0, even), w.Mul(slope, odd)), bothReal(a, z)))
}

// ParabolicD is D_nu(z) = U(-nu-1/2, z) (12.2.5).
func (c Ctx) ParabolicD(nu, z Complex) Complex {
	w := c.more(math.Max(0, nu.log2()) + 8)
	return c.ParabolicU(w.Sub(nu.Neg(), half()), z)
}
