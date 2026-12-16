package polynomial

// Rational functions of E over K2 (exp_polylog_field.go) in factored-denominator form, polynomials in the
// variable T over them (V), and partial fractions. The denominator is always a product of powers of
// distinct linear factors (E - rho): the root 0 stands for powers of E. Nothing is cancelled between
// numerator and denominator on the way (the form is not canonical), the partial fraction step reads the true
// pole orders off Taylor series, so an over-stated order only produces zero coefficients.

type epFactor struct {
	root epK
	exp  int
}

type epRat struct {
	num epPoly
	den []epFactor
}

func (c *epCtx) eratConst(k epK) epRat {
	if epIsZero(k) {
		return epRat{}
	}
	return epRat{num: epPoly{k}}
}

// eratE is E^m, m of either sign.
func (c *epCtx) eratE(m int) epRat {
	if m >= 0 {
		return epRat{num: epPShiftE(epPoly{epIntK(1)}, m)}
	}
	return epRat{num: epPoly{epIntK(1)}, den: []epFactor{{epZeroK(), -m}}}
}

func (c *epCtx) findRoot(den []epFactor, r epK) int {
	for i, f := range den {
		if epEqual(f.root, r) {
			return i
		}
	}
	return -1
}

func (c *epCtx) denPoly(den []epFactor) epPoly {
	out := epPoly{epIntK(1)}
	for _, f := range den {
		out = c.epPMul(out, c.epPPow(epLinear(f.root), f.exp))
	}
	return out
}

func (c *epCtx) eratMul(x, y epRat) epRat {
	if len(x.num) == 0 || len(y.num) == 0 {
		return epRat{}
	}
	den := append([]epFactor(nil), x.den...)
	for _, f := range y.den {
		if i := c.findRoot(den, f.root); i >= 0 {
			den[i].exp += f.exp
		} else {
			den = append(den, f)
		}
	}
	return epRat{num: c.epPMul(x.num, y.num), den: den}
}

func (c *epCtx) eratScale(x epRat, k epK) epRat {
	if len(x.num) == 0 || epIsZero(k) {
		return epRat{}
	}
	return epRat{num: c.epPScale(x.num, k), den: x.den}
}

func (c *epCtx) eratNeg(x epRat) epRat { return epRat{num: epPNeg(x.num), den: x.den} }

func (c *epCtx) eratAdd(x, y epRat) epRat {
	if len(x.num) == 0 {
		return y
	}
	if len(y.num) == 0 {
		return x
	}
	den := append([]epFactor(nil), x.den...)
	for _, f := range y.den {
		if i := c.findRoot(den, f.root); i >= 0 {
			if f.exp > den[i].exp {
				den[i].exp = f.exp
			}
		} else {
			den = append(den, f)
		}
	}
	lift := func(r epRat) epPoly {
		p := r.num
		for _, f := range den {
			have := 0
			if i := c.findRoot(r.den, f.root); i >= 0 {
				have = r.den[i].exp
			}
			if f.exp > have {
				p = c.epPMul(p, c.epPPow(epLinear(f.root), f.exp-have))
			}
		}
		return p
	}
	n := epPAdd(lift(x), lift(y))
	if len(n) == 0 {
		return epRat{}
	}
	return epRat{num: n, den: den}
}

// roots of a polynomial of degree <= 2, or of the square of a quadratic, as linear factors; the returned constant is the leading coefficient.
func (c *epCtx) splitFactors(p epPoly) (lc epK, factors []epFactor) {
	p = epTrim(p)
	if len(p) == 0 {
		epFail("zero polynomial has no factorization")
	}
	zeros := 0
	for epIsZero(p[0]) {
		p = p[1:]
		zeros++
	}
	if zeros > 0 {
		factors = append(factors, epFactor{epZeroK(), zeros})
	}
	switch len(p) {
	case 1:
		return p[0], factors
	case 2:
		return p[1], append(factors, epFactor{c.epDiv(epNeg(p[0]), p[1]), 1})
	case 3:
		a2, a1, a0 := p[2], p[1], p[0]
		d := epSub(c.epMul(a1, a1), c.epMul(epIntK(4), c.epMul(a2, a0)))
		sd := c.epSqrt(d)
		twoA := c.epMul(epIntK(2), a2)
		r1 := c.epDiv(epSub(epNeg(a1), sd), twoA)
		if epIsZero(d) {
			return a2, append(factors, epFactor{r1, 2})
		}
		r2 := c.epDiv(epAdd(epNeg(a1), sd), twoA)
		return a2, append(factors, epFactor{r1, 1}, epFactor{r2, 1})
	}
	if len(p) == 5 {
		// The square of a quadratic, p = a4*(E^2 + b*E + c)^2 = a4*(E^4 + 2b*E^3 + (b^2+2c)*E^2 + 2bc*E + c^2)
		// (cosh(u)^2, (a+b*sin(u))^2 arriving expanded): b and c from the top coefficients, the two lowest
		// checked exactly; the roots of the quadratic are then double roots of p.
		a4 := p[4]
		b := c.epDiv(p[3], c.epMul(epIntK(2), a4))
		cc := c.epDiv(epSub(c.epDiv(p[2], a4), c.epMul(b, b)), epIntK(2))
		if epEqual(p[1], c.epMul(a4, c.epMul(epIntK(2), c.epMul(b, cc)))) && epEqual(p[0], c.epMul(a4, c.epMul(cc, cc))) {
			_, quad := c.splitFactors(epPoly{cc, b, epIntK(1)})
			for i := range quad {
				quad[i].exp *= 2
			}
			return a4, append(factors, quad...)
		}
		// A biquadratic a4*(E^4 + P*E^2 + Q) = a4*(E^2 - s*E + q)*(E^2 + s*E + q) with q^2 = Q and s^2 = 2q - P,
		// an identity once q and s exist in the field: c^2*R^2 - cosh(t)^2 from acosh(c*x)/((R-x)*(R+x))
		// (integrate_inverse_trig_substitution.go) is -(E^2 - 2cR*E + 1)*(E^2 + 2cR*E + 1)/(4E^2), two quadratics
		// with one discriminant (RUBI 7.2, batch 25). epSqrt declines when a root is not available.
		if epIsZero(p[3]) && epIsZero(p[1]) {
			bigP, bigQ := c.epDiv(p[2], a4), c.epDiv(p[0], a4)
			q := c.epSqrt(bigQ)
			sv := c.epSqrt(epSub(c.epMul(epIntK(2), q), bigP))
			_, f1 := c.splitFactors(epPoly{q, epNeg(sv), epIntK(1)})
			_, f2 := c.splitFactors(epPoly{q, sv, epIntK(1)})
			return a4, append(append(factors, f1...), f2...)
		}
	}
	if len(p) >= 4 {
		if factors, ok := c.splitComposite(p); ok {
			return p[len(p)-1], factors
		}
	}
	epFail("denominator of degree above 2 in E")
	return epK{}, nil
}

func (c *epCtx) eratInv(x epRat) epRat {
	if len(x.num) == 0 {
		epFail("inverse of zero")
	}
	lc, factors := c.splitFactors(x.num)
	num := c.epPScale(c.denPoly(x.den), c.epInv(lc))
	return epRat{num: num, den: factors}
}

// eratDE is d/dE.
func (c *epCtx) eratDE(x epRat) epRat {
	if len(x.num) == 0 {
		return epRat{}
	}
	dn := make(epPoly, 0, len(x.num))
	for i := 1; i < len(x.num); i++ {
		dn = append(dn, c.epMul(epIntK(int64(i)), x.num[i]))
	}
	dn = epTrim(dn)
	all := epPoly{epIntK(1)}
	for _, f := range x.den {
		all = c.epPMul(all, epLinear(f.root))
	}
	num := c.epPMul(dn, all)
	for j, f := range x.den {
		others := epPoly{epIntK(1)}
		for k, g := range x.den {
			if k != j {
				others = c.epPMul(others, epLinear(g.root))
			}
		}
		num = epPAdd(num, epPNeg(c.epPScale(c.epPMul(x.num, others), epIntK(int64(f.exp)))))
	}
	den := make([]epFactor, len(x.den))
	for i, f := range x.den {
		den[i] = epFactor{f.root, f.exp + 1}
	}
	if len(num) == 0 {
		return epRat{}
	}
	return epRat{num: num, den: den}
}

// ---- partial fractions -------------------------------------------------------------------

type epPole struct {
	root  epK
	parts map[int]epK // j -> coefficient of (E - root)^-j
}

type epPartial struct {
	laurent map[int]epK // k -> coefficient of E^k (k of either sign)
	poles   []epPole    // roots other than 0
}

func (c *epCtx) partialFractions(x epRat) epPartial {
	out := epPartial{laurent: map[int]epK{}}
	if len(x.num) == 0 {
		return out
	}
	dn := c.denPoly(x.den)
	q, r := c.epPDivMod(x.num, dn)
	for k, v := range q {
		if !epIsZero(v) {
			out.laurent[k] = v
		}
	}
	for idx, f := range x.den {
		others := epPoly{epIntK(1)}
		for k, g := range x.den {
			if k != idx {
				others = c.epPMul(others, c.epPPow(epLinear(g.root), g.exp))
			}
		}
		rs := c.epPTaylor(r, f.root)
		gs := c.epPTaylor(others, f.root)
		g0inv := c.epInv(gs[0])
		h := make([]epK, f.exp)
		for n := 0; n < f.exp; n++ {
			acc := epZeroK()
			if n < len(rs) {
				acc = rs[n]
			}
			for k := 1; k <= n && k < len(gs); k++ {
				acc = epSub(acc, c.epMul(gs[k], h[n-k]))
			}
			h[n] = c.epMul(acc, g0inv)
		}
		if epIsZero(f.root) {
			for j := 1; j <= f.exp; j++ {
				if !epIsZero(h[f.exp-j]) {
					out.laurent[-j] = h[f.exp-j]
				}
			}
			continue
		}
		pole := epPole{root: f.root, parts: map[int]epK{}}
		for j := 1; j <= f.exp; j++ {
			if !epIsZero(h[f.exp-j]) {
				pole.parts[j] = h[f.exp-j]
			}
		}
		if len(pole.parts) > 0 {
			out.poles = append(out.poles, pole)
		}
	}
	return out
}

// ---- polynomials in T over the rational functions -------------------------------------------

type epV map[int]epRat

func (c *epCtx) vConst(k epK) epV {
	if epIsZero(k) {
		return epV{}
	}
	return epV{0: c.eratConst(k)}
}

func (c *epCtx) vAdd(x, y epV) epV {
	out := epV{}
	for d, r := range x {
		out[d] = r
	}
	for d, r := range y {
		if cur, ok := out[d]; ok {
			out[d] = c.eratAdd(cur, r)
		} else {
			out[d] = r
		}
	}
	for d, r := range out {
		if len(r.num) == 0 {
			delete(out, d)
		}
	}
	return out
}

func (c *epCtx) vNeg(x epV) epV {
	out := epV{}
	for d, r := range x {
		out[d] = c.eratNeg(r)
	}
	return out
}

func (c *epCtx) vMul(x, y epV) epV {
	out := epV{}
	for d1, r1 := range x {
		for d2, r2 := range y {
			p := c.eratMul(r1, r2)
			if cur, ok := out[d1+d2]; ok {
				out[d1+d2] = c.eratAdd(cur, p)
			} else {
				out[d1+d2] = p
			}
		}
	}
	for d, r := range out {
		if len(r.num) == 0 {
			delete(out, d)
		}
	}
	return out
}

func (c *epCtx) vInv(x epV) epV {
	if len(x) != 1 {
		epFail("inverse of a polynomial in T")
	}
	r, ok := x[0]
	if !ok {
		epFail("inverse of a polynomial in T")
	}
	return epV{0: c.eratInv(r)}
}

func (c *epCtx) vPow(x epV, n int) epV {
	if n < 0 {
		return c.vPow(c.vInv(x), -n)
	}
	out := c.vConst(epIntK(1))
	for i := 0; i < n; i++ {
		out = c.vMul(out, x)
	}
	return out
}
