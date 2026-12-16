package polynomial

// Denominators of degree above 2 in E that are products of powers of quadratics and of the known quadratics
// E^2 + 1 (cosh of the base, E = exp(theta)) and E^2 - 1 (sinh): the cube of c*d + e*sinh(theta) of
// (a+b*asinh(c*x))^2/(d+e*x)^3, or cosh(theta)*(c*f + g*sinh(theta)) of (a+b*asinh(c*x))/((f+g*x)*sqrt(...))
// (RUBI 7.1, batch 25; b25i). splitFactors reads only a degree <= 2, a square of a quadratic and a
// biquadratic; here the polynomial is divided exactly by E^2 +- 1 as often as they divide, and the rest is
// decomposed squarefree (Yun's algorithm over the field K2, p = prod a_i^i with the a_i squarefree and
// coprime), each a_i again handed to splitFactors. Every step is exact arithmetic in K2; a polynomial that
// does not decompose into pieces splitFactors can read still declines (epFail).

// epPolyDivMod is p = q*d + r, d nonzero.
func (c *epCtx) epPolyDivMod(p, d epPoly) (q, r epPoly) {
	p, d = epTrim(append(epPoly(nil), p...)), epTrim(d)
	if len(p) < len(d) {
		return nil, p
	}
	q = make(epPoly, len(p)-len(d)+1)
	lead := c.epInv(d[len(d)-1])
	for len(p) >= len(d) && len(p) > 0 {
		shift := len(p) - len(d)
		f := c.epMul(p[len(p)-1], lead)
		q[shift] = f
		for i := range d {
			p[shift+i] = epSub(p[shift+i], c.epMul(f, d[i]))
		}
		p = epTrim(p[:len(p)-1])
	}
	return epTrim(q), p
}

// epPolyDeriv is d/dE.
func (c *epCtx) epPolyDeriv(p epPoly) epPoly {
	if len(p) <= 1 {
		return nil
	}
	out := make(epPoly, len(p)-1)
	for i := 1; i < len(p); i++ {
		out[i-1] = c.epMul(epIntK(int64(i)), p[i])
	}
	return epTrim(out)
}

// epPolyGCD is the monic gcd.
func (c *epCtx) epPolyGCD(a, b epPoly) epPoly {
	a, b = epTrim(append(epPoly(nil), a...)), epTrim(append(epPoly(nil), b...))
	for len(b) > 0 {
		_, r := c.epPolyDivMod(a, b)
		a, b = b, r
	}
	if len(a) == 0 {
		return epPoly{epIntK(1)}
	}
	return c.epPScale(a, c.epInv(a[len(a)-1]))
}

// splitComposite reads p (degree >= 3) as a product of the known quadratics and squarefree pieces.
func (c *epCtx) splitComposite(p epPoly) (factors []epFactor, ok bool) {
	p = epTrim(p)
	known := []epPoly{{epIntK(1), epIntK(0), epIntK(1)}, {epIntK(-1), epIntK(0), epIntK(1)}}
	rest := p
	for _, q := range known {
		mult := 0
		for len(rest) > 2 {
			quot, rem := c.epPolyDivMod(rest, q)
			if len(rem) != 0 {
				break
			}
			rest = quot
			mult++
		}
		if mult > 0 {
			_, part := c.splitFactors(q)
			for _, f := range part {
				factors = append(factors, epFactor{f.root, f.exp * mult})
			}
		}
	}
	if len(rest) <= 3 {
		_, part := c.splitFactors(rest)
		return append(factors, part...), true
	}
	// Yun's algorithm on rest.
	g := c.epPolyGCD(rest, c.epPolyDeriv(rest))
	if len(g) <= 1 {
		return nil, false // squarefree of degree above 2 and not otherwise readable
	}
	cur, _ := c.epPolyDivMod(rest, g)
	dp, _ := c.epPolyDivMod(c.epPolyDeriv(rest), g)
	dcur := epPAdd(dp, epPNeg(c.epPolyDeriv(cur)))
	for i := 1; len(cur) > 1; i++ {
		a := c.epPolyGCD(cur, dcur)
		if len(a) > 1 {
			if len(a) > 5 {
				return nil, false
			}
			_, part := c.splitFactors(a)
			for _, f := range part {
				factors = append(factors, epFactor{f.root, f.exp * i})
			}
		}
		next, _ := c.epPolyDivMod(cur, a)
		da, _ := c.epPolyDivMod(dcur, a)
		cur, dcur = next, epPAdd(da, epPNeg(c.epPolyDeriv(next)))
	}
	return factors, true
}
