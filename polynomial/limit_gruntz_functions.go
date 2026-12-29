package polynomial

import (
	"math/big"
	"strings"
)

// The functions of limit_gruntz.go other than exp, log and powers.
//
// The expansion needs functions that are regular at the limit of their argument, where it takes Taylor's
// series. resolve rewrites the others once, before the algorithm starts (Gruntz, section 5.2, pp. 79-81):
// the sign of an absolute value is found, and a function with an essential singularity at infinity is
// written with exponentials, logarithms and a tail,
//
//	F(z) ~ sum of a_j*z^(-rho_j), z -> +oo,  0 <= rho_0 < rho_1 < ...,
//
// which has constants for a_j and rho_j. The derivatives of a tail have the expansions that are found
// term by term: every tail here is holomorphic with the same expansion in a sector around the positive
// axis (NIST Handbook 2.1(ii)).

const (
	// gruntzTailName is the k-th derivative of a tail: its arguments are the family, k, the parameter and z.
	gruntzTailName = "\x01tail"
	// gruntzLambertName is the function r(a, b) with r = -b - a*log(1 + r) and r(0, 0) = 0. For large u,
	// LambertW(u) = L*(1 + r(1/L, log(L)/L)) with L = log(u), because W + log(W) = L (NIST Handbook 4.13.1).
	gruntzLambertName = "\x01lambert"
)

func init() {
	dfRealEverywhere[gruntzTailName] = true
	dfRealEverywhere[gruntzLambertName] = true
}

type gruntzTail int64

const (
	tailLogGamma gruntzTail = iota // log(Gamma(z)) - (z - 1/2)*log(z) + z - log(2*pi)/2, 5.11.1
	tailErfc                       // exp(z^2)*erfc(z), 7.12.1
	tailErfi                       // exp(-z^2)*erfi(z)
	tailEi                         // exp(-z)*Ei(z), 6.12.2
	tailE1                         // exp(z)*E1(z), 6.12.1
	tailGammaInc                   // exp(z)*z^(1-a)*GammaInc(a, z), 8.11.2
	tailZeta                       // zeta(log(z)), 25.2.1
	tailAiryAi                     // 2*sqrt(pi)*u^(1/4)*exp(z)*Ai(u), z = 2/3*u^(3/2), 9.7.5
	tailAiryBi                     // sqrt(pi)*u^(1/4)*exp(-z)*Bi(u), 9.7.7
	tailBesselI                    // sqrt(2*pi*z)*exp(-z)*I_a(z), 10.40.1
	tailBesselK                    // sqrt(2*z/pi)*exp(z)*K_a(z), 10.40.2
)

// term is a_j and rho_j. The numbers are those of the NIST Handbook; the thesis has the same in
// (5.17)-(5.22). The tail of erfi is that of Dawson's integral.
func (kind gruntzTail) term(v *dfEnv, a *dfForm, j int64) (c, rho *dfForm) {
	factorial := func(n int64) *big.Rat { return new(big.Rat).SetInt(new(big.Int).MulRange(1, n)) }
	bernoulli := func(n int64) *big.Rat {
		b, err := BernoulliNumber(int(n))
		if err != nil {
			v.fail("a Bernoulli number is missing")
		}
		return new(big.Rat).Set(b)
	}
	alternating := func(q *big.Rat) *dfForm {
		if j%2 == 1 {
			q.Neg(q)
		}
		return dfRatForm(q)
	}
	switch kind {
	case tailLogGamma: // B_2k/(2k*(2k-1)*z^(2k-1)), k = j + 1
		q := bernoulli(2*j + 2)
		return dfRatForm(q.Quo(q, big.NewRat((2*j+2)*(2*j+1), 1))), dfIntForm(2*j + 1)
	case tailErfc, tailErfi: // (2j)!/(j!*4^j*sqrt(pi)*z^(2j+1))
		q := new(big.Rat).Quo(factorial(2*j), factorial(j))
		q.Quo(q, new(big.Rat).SetInt(new(big.Int).Lsh(big.NewInt(1), uint(2*j))))
		c = dfRatForm(q)
		if kind == tailErfc {
			c = alternating(q)
		}
		return v.mul2(c, v.pow(dfPiForm, big.NewRat(-1, 2))), dfIntForm(2*j + 1)
	case tailEi:
		return dfRatForm(factorial(j)), dfIntForm(j + 1)
	case tailE1:
		return alternating(factorial(j)), dfIntForm(j + 1)
	case tailGammaInc: // (a - 1)*(a - 2)*...*(a - j)
		c = dfOneForm
		for i := int64(1); i <= j; i++ {
			c = v.mul2(c, v.sub(a, dfIntForm(i)))
		}
		return c, dfIntForm(j)
	case tailZeta: // (j + 1)^(-log(z)) = z^(-log(j + 1))
		return dfOneForm, v.logRat(big.NewRat(j+1, 1))
	case tailAiryAi, tailAiryBi: // (2j+1)*(2j+3)*...*(6j-1)/(216^j*j!), 9.7.2
		q := new(big.Rat).Inv(factorial(j))
		for i := 2*j + 1; i <= 6*j-1; i += 2 {
			q.Mul(q, big.NewRat(i, 1))
		}
		q.Quo(q, new(big.Rat).SetInt(new(big.Int).Exp(big.NewInt(216), big.NewInt(j), nil)))
		if kind == tailAiryAi {
			return alternating(q), dfIntForm(j)
		}
		return dfRatForm(q), dfIntForm(j)
	case tailBesselI, tailBesselK: // (4a^2 - 1)*(4a^2 - 9)*...*(4a^2 - (2j-1)^2)/(j!*8^j), 10.17.1
		c = dfOneForm
		square := v.scale(v.mul2(a, a), big.NewRat(4, 1))
		for i := int64(1); i <= j; i++ {
			c = v.scale(v.mul2(c, v.sub(square, dfIntForm((2*i-1)*(2*i-1)))), big.NewRat(1, 8*i))
		}
		if kind == tailBesselI && j%2 == 1 {
			c = v.neg(c)
		}
		return c, dfIntForm(j)
	}
	v.fail("a function has no expansion at infinity")
	return nil, nil
}

func (g *gruntz) tail(kind gruntzTail, a, z *dfForm) *dfForm { return g.v.gruntzTail(kind, 0, a, z) }

// gruntzTail is the k-th derivative of a tail at z.
func (v *dfEnv) gruntzTail(kind gruntzTail, k int64, a, z *dfForm) *dfForm {
	return v.call(gruntzTailName, []*dfForm{dfIntForm(int64(kind)), dfIntForm(k), a, z})
}

// digamma is the n-th derivative of Digamma at z -> +oo, from that of log(Gamma(z)): Digamma(z) =
// log(z) - 1/(2z) + the derivative of the tail.
func (g *gruntz) digamma(n int64, z *dfForm) *dfForm {
	v := g.v
	sign := big.NewRat(1-2*(n%2), 1) // of the n-th derivative of 1/z, which is n!/z^(n+1)
	factorial := new(big.Rat).SetInt(new(big.Int).MulRange(1, n))
	first := v.log(z)
	if n > 0 {
		c := new(big.Rat).SetInt(new(big.Int).MulRange(1, n-1))
		first = v.scale(v.powInt(z, -n), c.Neg(c.Mul(c, sign)))
	}
	return v.add(first, v.scale(v.powInt(z, -n-1), new(big.Rat).Mul(big.NewRat(-1, 2), factorial.Mul(factorial, sign))),
		v.gruntzTail(tailLogGamma, n+1, dfZeroForm, z))
}

// lowerTail writes the k-th derivative of a tail, k > 0, with those of a lower order, by the differential
// equation of the tail, or gives nil when there is none: that is how a sum of tails is seen to be 0.
func (g *gruntz) lowerTail(at *dfAtom) *dfForm {
	v := g.v
	family, _ := at.args[0].rat()
	index, _ := at.args[1].rat()
	kind, k, a, z := gruntzTail(family.Num().Int64()), index.Num().Int64(), at.args[2], dfSymbolForm(dfLocalName)
	f := func(k int64) *dfForm { return v.gruntzTail(kind, k, a, z) }
	var first, second *dfForm // the first or the second derivative
	switch kind {
	case tailErfc, tailErfi: // F' = 2z*F - 2/sqrt(pi), and with the other signs
		c := big.NewRat(2, 1)
		if kind == tailErfi {
			c = big.NewRat(-2, 1)
		}
		first = v.scale(v.sub(v.mul2(z, f(0)), v.pow(dfPiForm, big.NewRat(-1, 2))), c)
	case tailEi:
		first = v.sub(v.inv(z), f(0))
	case tailE1:
		first = v.sub(f(0), v.inv(z))
	case tailGammaInc: // F' = (1 + (1 - a)/z)*F - 1
		first = v.sub(v.mul2(v.add(dfOneForm, v.div(v.sub(dfOneForm, a), z)), f(0)), dfOneForm)
	case tailBesselI, tailBesselK: // F'' = (a^2 - 1/4)/z^2*F -+ 2F'
		c := big.NewRat(-2, 1)
		if kind == tailBesselK {
			c = big.NewRat(2, 1)
		}
		second = v.add(v.mul(v.sub(v.mul2(a, a), dfRatForm(big.NewRat(1, 4))), v.powInt(z, -2), f(0)), v.scale(f(1), c))
	case tailAiryAi, tailAiryBi: // that of K and I of the order 1/3
		c := big.NewRat(2, 1)
		if kind == tailAiryBi {
			c = big.NewRat(-2, 1)
		}
		second = v.add(v.scale(v.mul2(v.powInt(z, -2), f(0)), big.NewRat(-5, 36)), v.scale(f(1), c))
	}
	out, left := first, k-1
	if first == nil {
		out, left = second, k-2
	}
	if out == nil || left < 0 {
		return nil
	}
	for ; left > 0; left-- {
		out = v.derivative(out, dfLocalName)
	}
	return v.substitute(out, dfLocalName, at.args[3])
}

// tail expands the derivative of a tail in w.
func (e *gruntzExpansion) tail(a *dfAtom) *gruntzSeries {
	v := e.v
	family, _ := a.args[0].rat()
	index, _ := a.args[1].rat()
	kind, k := gruntzTail(family.Num().Int64()), index.Num().Int64()
	s, _ := e.lead(e.series(a.args[3]))
	switch e.g.compareExponents(s.terms[0].e, dfZeroForm) {
	case 1:
		v.fail("the argument of an asymptotic expansion does not tend to infinity")
	case 0: // z = c + r, where c tends to infinity in a lower class: Taylor's series
		c, rest := e.split(s)
		inverse, last := big.NewRat(1, 1), int64(0)
		return e.compose(rest, func(m int64) *dfForm {
			for ; last < m; last++ {
				inverse = new(big.Rat).Quo(inverse, big.NewRat(last+1, 1))
			}
			return v.scale(v.gruntzTail(kind, k+m, a.args[2], c), inverse)
		})
	}
	rate := v.neg(s.terms[0].e)
	var parts []*gruntzSeries
	found := 0
	for j := int64(0); ; j++ {
		c, rho := kind.term(v, a.args[2], j)
		for i := int64(0); i < k; i++ { // the derivative of z^(-rho) is -rho*z^(-rho-1)
			c = v.neg(v.mul2(c, rho))
			rho = v.add(rho, dfOneForm)
		}
		if found == e.keep {
			return e.add(append(parts, &gruntzSeries{order: v.mul2(rate, rho)})...)
		}
		if j > 4*gruntzMaxTerms {
			// The series ends. GammaInc(n, z) and K of the order n + 1/2 are equal to it, but
			// sqrt(2*pi*z)*exp(-z)*I_(1/2)(z) = 1 - exp(-2z) is not equal to 1: it is so up to every power.
			if kind == tailBesselI {
				parts = append(parts, &gruntzSeries{order: v.mul2(rate, rho)})
			}
			return e.add(parts...)
		}
		if c.isZero() {
			continue
		}
		found++
		if rho.isZero() {
			parts = append(parts, e.constant(c))
		} else {
			parts = append(parts, e.times(e.power(s, v.neg(rho)), c, dfZeroForm))
		}
	}
}

// lambert expands r(a, b) of gruntzLambertName. With a = a0 + a1, b = b0 + b1, r0 = r(a0, b0), r = r0 + d
// and y = d/(1 + r0), the equation of r is
//
//	d*(1 + a0/(1 + r0)) = -b1 - a1*log(1 + r0) - a1*log(1 + y) - a0*(log(1 + y) - y),
//
// and every substitution of d on the right gives more terms of it.
func (e *gruntzExpansion) lambert(at *dfAtom) *gruntzSeries {
	v := e.v
	a0, a1 := e.split(e.series(at.args[0]))
	b0, b1 := e.split(e.series(at.args[1]))
	r0 := dfZeroForm
	if !a0.isZero() || !b0.isZero() {
		if a0.isZero() {
			r0 = v.neg(b0)
		} else {
			r0 = v.call(gruntzLambertName, []*dfForm{a0, b0})
		}
	}
	inverse := v.inv(v.add(dfOneForm, r0))
	if len(a1.terms) == 0 && len(b1.terms) == 0 && a1.order == nil && b1.order == nil {
		return e.constant(r0)
	}
	step := (*dfForm)(nil)
	for _, s := range []*gruntzSeries{a1, b1} {
		if len(s.terms) > 0 {
			step = e.smaller(step, s.terms[0].e)
		} else {
			step = e.smaller(step, s.order)
		}
	}
	head := e.add(b1, e.times(a1, v.log(v.add(dfOneForm, r0)), dfZeroForm))
	factor := v.neg(v.inv(v.add(dfOneForm, v.mul2(a0, inverse))))
	d := &gruntzSeries{order: step}
	for range e.keep {
		y := e.times(d, inverse, dfZeroForm)
		parts := []*gruntzSeries{head, e.mul(a1, e.compose(y, logarithmTerm))}
		if !a0.isZero() {
			// The error of y itself does not enter: the sum starts with y^2.
			parts = append(parts, e.times(e.mul(y, e.compose(y, func(k int64) *dfForm {
				if k == 0 {
					return dfZeroForm
				}
				return dfRatForm(big.NewRat(1-2*(k%2), k+1))
			})), a0, dfZeroForm))
		}
		d = e.times(e.add(parts...), factor, dfZeroForm)
	}
	return e.add(e.constant(r0), d)
}

// ---- the rewriting ----

// resolve rewrites the functions of u. It also makes sure that u is defined for large x: every quantity
// that u divides by is nonzero, and every one under a logarithm or a root is positive.
func (g *gruntz) resolve(u *dfForm) *dfForm {
	if !u.hasSymbol(dfVariableName) {
		return u
	}
	v := g.v
	s := v.newSum()
	for _, t := range u.terms {
		p := dfRatForm(t.c)
		for _, f := range t.f {
			w := dfAtomForm(f.a, dfOneRat)
			switch {
			case f.a.kind == dfMinusOne:
				v.fail("a complex quantity stands in the expression")
			case !f.a.hasSymbol(dfVariableName):
				p = v.mul2(p, dfAtomForm(f.a, f.e))
				continue
			case f.a.kind == dfExp:
				w = v.exp(g.resolve(f.a.args[0]))
			case f.a.kind == dfBase:
				w = g.resolve(f.a.args[0])
			case f.a.kind == dfCall:
				args := make([]*dfForm, len(f.a.args))
				for i, a := range f.a.args {
					args[i] = g.resolve(a)
				}
				w = g.call(f.a.name, args)
			}
			if f.a.kind == dfBase || f.a.kind == dfCall {
				if f.e.IsInt() && f.e.Sign() < 0 {
					g.nonzero(w)
				} else if !f.e.IsInt() {
					g.nonnegative(w)
				}
			}
			p = v.mul2(p, v.pow(w, f.e))
		}
		s.addForm(p, dfOneRat)
	}
	return s.form()
}

func (g *gruntz) nonzero(u *dfForm) {
	if g.sign(u) == 0 {
		g.v.fail("a quantity the expression divides by is 0")
	}
}

func (g *gruntz) nonnegative(u *dfForm) {
	if g.sign(u) < 0 {
		g.v.fail("a root of a negative quantity stands in the expression")
	}
}

func (g *gruntz) positive(u *dfForm) {
	if g.sign(u) <= 0 {
		g.v.fail("the logarithm of a quantity that is not positive stands in the expression")
	}
}

// regularAt reports whether the function a, resolved, is holomorphic at the limit at of its argument.
func (g *gruntz) regularAt(a *dfAtom, at *dfForm) bool {
	switch a.name {
	case "Gamma", "Digamma", "PolyGamma":
		return !gruntzGammaPole(at) && (gruntzIsNumber(at) || g.constantSign(at) > 0)
	case "LambertW": // the principal branch is holomorphic but on (-oo, -1/e]
		return g.constantSign(g.v.add(at, g.v.exp(dfIntForm(-1)))) > 0
	}
	return g.v.regularAt(a, at)
}

func gruntzIsNumber(u *dfForm) bool { _, ok := u.rat(); return ok }

// gruntzGammaPole reports a rational that is not positive and an integer.
func gruntzGammaPole(u *dfForm) bool {
	q, ok := u.rat()
	return ok && q.IsInt() && q.Sign() <= 0
}

// call is the function name of resolved arguments, one of which depends on x.
func (g *gruntz) call(name string, args []*dfForm) *dfForm {
	v := g.v
	two := big.NewRat(2, 1)
	half := func(u *dfForm) *dfForm { return v.scale(u, dfHalfRat) }
	fail := func(why string) *dfForm {
		v.fail(name + " " + why)
		return nil
	}
	lower := strings.ToLower(strings.TrimSpace(name))
	if lower == "max" || lower == "min" {
		out := args[0]
		for _, u := range args[1:] {
			if s := g.sign(v.sub(u, out)); s > 0 && lower == "max" || s < 0 && lower == "min" {
				out = u
			}
		}
		return out
	}
	if strings.HasPrefix(lower, "elliptic") { // the last argument is not the one they are expanded in
		return fail("is not expanded")
	}
	if lower == "beta" && len(args) == 2 { // NIST Handbook 5.12.1
		gamma := func(u *dfForm) *dfForm { return g.unary("Gamma", u) }
		return v.div(v.mul2(gamma(args[0]), gamma(args[1])), gamma(v.add(args[0], args[1])))
	}
	for _, u := range args[:len(args)-1] {
		if u.hasSymbol(dfVariableName) {
			return fail("of a parameter that depends on the variable is not expanded")
		}
	}
	u := args[len(args)-1]
	if len(args) == 1 {
		return g.unary(name, u)
	}
	at := g.limit(u)
	if at.value != nil {
		if (lower == "polygamma" || lower == "psi") && gruntzGammaPole(at.value) {
			return fail("at a pole is not expanded")
		}
		if lower == "polygamma" || lower == "psi" {
			return v.call("PolyGamma", args)
		}
		return v.call(name, args)
	}
	if len(args) != 2 || at.sign < 0 {
		return fail("of an argument that tends to infinity is not expanded")
	}
	a := args[0]
	switch lower {
	case "gammainc":
		return v.mul(v.power(u, v.sub(a, dfOneForm)), v.exp(v.neg(u)), g.tail(tailGammaInc, a, u))
	case "besseli":
		return v.mul(v.exp(u), v.pow(v.scale(v.mul2(dfPiForm, u), two), big.NewRat(-1, 2)), g.tail(tailBesselI, a, u))
	case "besselk":
		return v.mul(v.exp(v.neg(u)), v.pow(half(v.div(dfPiForm, u)), dfHalfRat), g.tail(tailBesselK, a, u))
	case "polygamma", "psi": // the n-th derivative of log(z) + the tail of Digamma
		n, ok := a.rat()
		if !ok || !n.IsInt() || n.Sign() < 0 || n.Num().Cmp(big.NewInt(64)) > 0 {
			return fail("of this order is not expanded")
		}
		return g.digamma(n.Num().Int64(), u)
	}
	return fail("of an argument that tends to infinity is not expanded")
}

// unary is call for one argument.
func (g *gruntz) unary(name string, u *dfForm) *dfForm {
	v := g.v
	one := dfOneForm
	half := func(u *dfForm) *dfForm { return v.scale(u, dfHalfRat) }
	call := func(name string, u *dfForm) *dfForm { return v.call(name, []*dfForm{u}) }
	fail := func(why string) *dfForm {
		v.fail(name + " " + why)
		return nil
	}
	const infinite = "of an argument that tends to infinity is not expanded"

	switch name {
	case "log":
		g.positive(u)
		return v.log(u)
	case "abs":
		return v.scale(u, big.NewRat(int64(g.sign(u)), 1))
	case "sign":
		return dfIntForm(int64(g.sign(u)))
	case "sinh", "cosh", "tanh", "coth", "sech", "csch":
		up, down := v.exp(u), v.exp(v.neg(u))
		sinh, cosh := half(v.sub(up, down)), half(v.add(up, down))
		inverse := func(w *dfForm) *dfForm { g.nonzero(w); return v.inv(w) }
		switch name {
		case "sinh":
			return sinh
		case "cosh":
			return cosh
		case "tanh":
			return v.mul2(sinh, inverse(cosh))
		case "coth":
			return v.mul2(cosh, inverse(sinh))
		case "sech":
			return inverse(cosh)
		}
		return inverse(sinh)
	case "arctanh": // NIST Handbook 4.37.24
		return half(v.sub(g.unary("log", v.add(one, u)), g.unary("log", v.sub(one, u))))
	case "arccosh": // 4.37.19
		g.positive(v.sub(u, one))
		return v.log(v.add(u, v.pow(v.sub(v.mul2(u, u), one), dfHalfRat)))
	case "li": // 6.2.8
		return g.unary("Ei", g.unary("log", u))
	}

	at := g.limit(u)
	if at.value != nil {
		return g.unaryAtFinite(name, u, at.value)
	}
	size := v.scale(u, big.NewRat(int64(at.sign), 1)) // tends to +oo
	side := dfIntForm(int64(at.sign))
	switch strings.ToLower(strings.TrimSpace(name)) {
	case "arctan":
		return v.sub(v.mul2(side, half(dfPiForm)), call("arctan", v.inv(u)))
	case "arcsinh": // 4.37.16
		return v.mul2(side, v.log(v.add(size, v.pow(v.add(v.mul2(u, u), one), dfHalfRat))))
	case "erf": // erfc is written with erf
		return v.mul2(side, v.sub(one, v.mul2(v.exp(v.neg(v.mul2(u, u))), g.tail(tailErfc, dfZeroForm, size))))
	case "erfi":
		return v.mul(side, v.exp(v.mul2(u, u)), g.tail(tailErfi, dfZeroForm, size))
	case "ei":
		if at.sign < 0 { // Ei(-z) = -E1(z), 6.2.6
			return v.neg(v.mul2(v.exp(u), g.tail(tailE1, dfZeroForm, size)))
		}
		return v.mul2(v.exp(u), g.tail(tailEi, dfZeroForm, u))
	case "shi", "chi": // Shi and Chi are (Ei(z) +- E1(z))/2 for z > 0: their derivatives are sinh(z)/z and cosh(z)/z
		up := v.mul2(v.exp(size), g.tail(tailEi, dfZeroForm, size))
		down := v.mul2(v.exp(v.neg(size)), g.tail(tailE1, dfZeroForm, size))
		if name == "Shi" {
			return v.mul2(side, half(v.add(up, down)))
		}
		if at.sign > 0 {
			return half(v.sub(up, down))
		}
	}
	if at.sign < 0 {
		return fail(infinite)
	}
	logGamma := func() *dfForm {
		return v.add(v.mul2(v.sub(u, dfRatForm(dfHalfRat)), v.log(u)), v.neg(u),
			half(v.log(v.scale(dfPiForm, big.NewRat(2, 1)))), g.tail(tailLogGamma, dfZeroForm, u))
	}
	switch strings.ToLower(strings.TrimSpace(name)) {
	case "gamma":
		return v.exp(logGamma())
	case "lngamma", "loggamma", "lgamma":
		return logGamma()
	case "digamma", "psi":
		return g.digamma(0, u)
	case "zeta":
		return g.tail(tailZeta, dfZeroForm, v.exp(u))
	case "lambertw":
		l := v.log(u)
		return v.mul2(l, v.add(one, v.call(gruntzLambertName, []*dfForm{v.inv(l), v.div(v.log(l), l)})))
	case "airyai", "airy_ai", "airy", "ai":
		z := v.scale(v.pow(u, big.NewRat(3, 2)), big.NewRat(2, 3))
		return v.mul(dfRatForm(dfHalfRat), v.exp(v.neg(z)), v.pow(dfPiForm, big.NewRat(-1, 2)), v.pow(u, big.NewRat(-1, 4)), g.tail(tailAiryAi, dfZeroForm, z))
	case "airybi", "airy_bi", "bi":
		z := v.scale(v.pow(u, big.NewRat(3, 2)), big.NewRat(2, 3))
		return v.mul(v.exp(z), v.pow(dfPiForm, big.NewRat(-1, 2)), v.pow(u, big.NewRat(-1, 4)), g.tail(tailAiryBi, dfZeroForm, z))
	}
	return fail(infinite)
}

// unaryAtFinite is a function of an argument u with the finite limit at.
func (g *gruntz) unaryAtFinite(name string, u, at *dfForm) *dfForm {
	v := g.v
	call := func(name string, u *dfForm) *dfForm { return v.call(name, []*dfForm{u}) }
	switch name {
	case "tan", "cot", "sec", "csc":
		sin, cos := call("sin", u), call("cos", u)
		if name == "tan" || name == "sec" {
			g.nonzero(cos)
		} else {
			g.nonzero(sin)
		}
		switch name {
		case "tan":
			return v.div(sin, cos)
		case "cot":
			return v.div(cos, sin)
		case "sec":
			return v.inv(cos)
		}
		return v.inv(sin)
	case "arcsin", "arccos":
		// arcsin(u) = pi/2 - 2*arcsin(sqrt((1 - u)/2)), and arcsin is odd.
		sign := int64(0)
		if at.isOne() {
			sign = 1
		} else if v.neg(at).isOne() {
			sign = -1
		}
		if sign == 0 {
			return call(name, u)
		}
		gap := v.scale(v.sub(dfOneForm, v.scale(u, big.NewRat(sign, 1))), dfHalfRat)
		g.nonnegative(gap)
		quarter := v.scale(dfPiForm, dfHalfRat)
		arcsin := v.scale(v.sub(quarter, v.scale(call("arcsin", v.pow(gap, dfHalfRat)), big.NewRat(2, 1))), big.NewRat(sign, 1))
		if name == "arcsin" {
			return arcsin
		}
		return v.sub(quarter, arcsin)
	case "floor":
		q, rational := at.rat()
		if rational && q.IsInt() {
			if g.sign(v.sub(u, at)) < 0 {
				return v.sub(at, dfOneForm)
			}
			return at
		}
		n, ok := v.floorOfConstant(at)
		if rational {
			n, ok = new(big.Int).Div(q.Num(), q.Denom()), true
		}
		if !ok {
			v.fail("the floor of a quantity could not be decided")
		}
		return dfRatForm(new(big.Rat).SetInt(n))
	case "Gamma", "Digamma":
		if !gruntzGammaPole(at) {
			break
		}
		// Gamma(u) = Gamma(u + n + 1)/(u*(u + 1)*...*(u + n)) at -n, and Digamma likewise (5.5.1, 5.5.2).
		q, _ := at.rat()
		if q.Num().CmpAbs(big.NewInt(32)) > 0 {
			v.fail(name + " at a pole far from 0 is not expanded")
		}
		n := -q.Num().Int64()
		out := call(name, v.add(u, dfIntForm(n+1)))
		for j := int64(0); j <= n; j++ {
			factor := v.add(u, dfIntForm(j))
			g.nonzero(factor)
			if name == "Gamma" {
				out = v.mul2(out, v.inv(factor))
			} else {
				out = v.sub(out, v.inv(factor))
			}
		}
		return out
	}
	if lower := strings.ToLower(name); lower == "lngamma" || lower == "loggamma" || lower == "lgamma" {
		return g.unary("log", g.unary("Gamma", u))
	}
	return call(name, u)
}
