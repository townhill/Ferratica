package polynomial

// The one-dimensional integrals of the logarithm chart (integrate_log_chart.go).

import (
	"math"
	"math/big"
	"math/cmplx"
	"strings"

	"ferratica/ast"
)

// lcPiece is r * V * K dL/alpha with the logarithmic derivative sigma*dn/n (sigma*dM/M) of V and the kernel K of term. key
// names V whatever the order of its factors.
type lcPiece struct {
	r, v, sigma ast.Expr
	key         string
	term        lcTerm
}

// lcSpecial is a term of the answer with a special function: its constant coefficient and the numbers that name its
// exponential, sigma for e^(sigma*L/alpha), q2 and beta for e^(q2*L^2+beta*L).
type lcSpecial struct {
	coef      ast.Expr
	exponents []ast.Expr
	group     *lcGroup // nil for a Gaussian
}

// lcOrder is coef * u^p.
type lcOrder struct{ p, coef ast.Expr }

// lcGroup collects the pieces with equal V, sigma and u: V * sum coef_i * u^(p_i) (and outer logarithms) du.
type lcGroup struct {
	v, sigma, kappa ast.Expr
	u               *lcBinding
	orders          []lcOrder
	elementary      ast.Expr // antiderivative terms found so far, without the factor V
	special         ast.Expr // the finished terms with special functions
}

// lcGaussian collects the pieces with equal V, sigma and exponent.
type lcGaussian struct {
	v, sigma, coef ast.Expr
	quad           []ast.Expr
}

// unit is V/Y^(sigma/alpha), the locally constant factor between the cofactor and exp(sigma*L/alpha). For an integer
// sigma, no carrier and Y = const*n it is that constant to the power -sigma, exactly.
func (c *lcChart) unit(v, sigma ast.Expr) (ast.Expr, bool) {
	if c.d == nil && egIsNum(c.alpha, 1) && speIsIntegerLiteral(sigma) {
		if ratio, ok := c.simp(egDiv(c.n.expr, c.y)); ok && !containsVariable(ratio, c.variable) {
			if exact, ok := c.simp(egDiv(v, ast.NewPower(c.n.expr, sigma))); ok && !containsVariable(exact, c.variable) {
				return egMul(exact, ast.NewPower(ratio, sigma)), true
			}
		}
	}
	e, ok := c.simp(egDiv(sigma, c.alpha))
	if !ok {
		return nil, false
	}
	if lcReadsNegative(e) {
		if e, ok = c.simp(egNeg(e)); !ok {
			return nil, false
		}
		return egMul(v, lcPow(c.y, e)), true
	}
	return egDiv(v, lcPow(c.y, e)), true
}

// lcPow is base^e, written sqrt for e = 1/2 (one principal function).
func lcPow(base, e ast.Expr) ast.Expr {
	if r, ok := extractSimpleRationalLiteral(e); ok && r != nil && r.Cmp(big.NewRat(1, 2)) == 0 {
		return egCall("sqrt", base)
	}
	return ast.NewPower(base, e)
}

// integrate adds up the pieces.
func (c *lcChart) integrate(pieces []lcPiece) (ast.Expr, bool) {
	var total ast.Expr
	groups, gaussians := map[string]*lcGroup{}, map[string]*lcGaussian{}
	var order []*lcGroup
	var gaussOrder []*lcGaussian
	for _, p := range pieces {
		switch {
		case p.term.quad != nil:
			if p.term.u != nil || p.term.outer != nil {
				return nil, false // powers of L times a Gaussian in L are not read
			}
			key := p.key + "|" + sfbpKey(p.sigma)
			for _, q := range p.term.quad {
				key += "|" + sfbpKey(q)
			}
			g := gaussians[key]
			if g == nil {
				g = &lcGaussian{p.v, p.sigma, egNum(0), p.term.quad}
				gaussians[key] = g
				gaussOrder = append(gaussOrder, g)
			}
			g.coef = egAdd(g.coef, p.r)
		case p.term.u == nil && p.term.outer == nil && !egIsNum(p.sigma, 0):
			total = egAdd(total, egMul(egDiv(p.r, p.sigma), p.v)) // int V dV/V = V
		default:
			g, ok := c.groupOf(&p, groups, &order)
			if !ok || !c.addToGroup(g, p) {
				return nil, false
			}
		}
	}
	for _, g := range order {
		part, ok := c.finishGroup(g)
		if !ok {
			return nil, false
		}
		total = egAdd(total, part)
	}
	for _, g := range gaussOrder {
		part, ok := c.gaussian(g)
		if !ok {
			return nil, false
		}
		total = egAdd(total, part)
	}
	return total, total != nil
}

// groupOf finds or makes the group of p. It writes the power of u of p in the group's binding.
func (c *lcChart) groupOf(p *lcPiece, groups map[string]*lcGroup, order *[]*lcGroup) (*lcGroup, bool) {
	u := p.term.u
	switch {
	case p.term.outer != nil && u != nil:
		return nil, false
	case p.term.outer != nil:
		u = p.term.outer.u
	case u != nil:
		v, scale := c.normalPower(u, p.term.p)
		u, p.r = v, egMul(p.r, scale)
	default:
		u = c.proportionalBinding(c.logBinding())
	}
	key := u.key + "|" + sfbpKey(p.sigma) + "|" + p.key
	if g, seen := groups[key]; seen {
		return g, true
	}
	kappa, ok := c.simp(egDiv(p.sigma, egMul(c.alpha, u.b)))
	if !ok {
		return nil, false
	}
	g := &lcGroup{v: p.v, sigma: p.sigma, kappa: kappa, u: u}
	groups[key] = g
	*order = append(*order, g)
	return g, true
}

// addToGroup adds r*V*u^p*[outer] dL/alpha = r/(alpha*b)*V*u^p*[outer] du.
func (c *lcChart) addToGroup(g *lcGroup, p lcPiece) bool {
	scale, ok := c.simp(egDiv(p.r, egMul(c.alpha, g.u.b)))
	if !ok {
		return false
	}
	if p.term.outer == nil {
		return c.addOrder(g, p.term.p, scale)
	}
	// l = log(c*u^q), l' = q/u. For kappa != 0: int l*e^(kappa*u) du = l*e^(kappa*u)/kappa - (q/kappa) int e^(kappa*u)/u du;
	// for kappa = 0: int l du = u*l - q*u.
	if p.term.u != nil {
		return false
	}
	l, q := p.term.outer.expr, p.term.outer.p
	if egIsNum(g.sigma, 0) {
		g.elementary = egAdd(g.elementary, egMul(scale, egMul(g.u.expr, egSub(l, q))))
		return true
	}
	inv, ok := c.simp(egDiv(scale, g.kappa))
	if !ok {
		return false
	}
	g.elementary = egAdd(g.elementary, egMul(inv, l))
	return c.addOrder(g, egNum(-1), egNeg(egMul(inv, q)))
}

// addOrder adds coef*u^p, merged with an equal order.
func (c *lcChart) addOrder(g *lcGroup, p, coef ast.Expr) bool {
	for i, o := range g.orders {
		if c.isZero(egSub(o.p, p)) {
			sum, ok := c.simp(egAdd(o.coef, coef))
			g.orders[i].coef = sum
			return ok
		}
	}
	coef, ok := c.simp(coef)
	g.orders = append(g.orders, lcOrder{p, coef})
	return ok
}

// finishGroup integrates V * sum coef_i*u^(p_i) du.
func (c *lcChart) finishGroup(g *lcGroup) (ast.Expr, bool) {
	if egIsNum(g.sigma, 0) {
		for _, o := range g.orders {
			if egIsNum(o.p, -1) {
				g.elementary = egAdd(g.elementary, egMul(o.coef, egCall("log", g.u.expr)))
				continue
			}
			p1, ok := c.simp(egAdd(o.p, egNum(1)))
			if !ok || c.isZero(p1) {
				return nil, false
			}
			g.elementary = egAdd(g.elementary, egMul(egDiv(o.coef, p1), lcPow(g.u.expr, p1)))
		}
		return egMul(g.v, egOrZero(g.elementary)), true
	}
	classes, ok := c.orderClasses(g.orders)
	if !ok {
		return nil, false
	}
	for _, class := range classes {
		if !c.reduceClass(g, class) {
			return nil, false
		}
	}
	return egAdd(egMul(g.v, egOrZero(g.elementary)), egOrZero(g.special)), true
}

// orderClasses partitions the orders modulo the integers: each class maps the integer offset from its representative
// (-1 for the integers, -1/2 for the half-integers, the lowest order otherwise) to a coefficient. ok is false when an offset
// is past lcMaxTerms or a difference of orders does not normalize.
func (c *lcChart) orderClasses(orders []lcOrder) ([]*lcClass, bool) {
	var classes []*lcClass
	for _, o := range orders {
		placed := false
		for _, class := range classes {
			off, integer, ok := c.integerDifference(o.p, class.base)
			if !ok {
				return nil, false
			}
			if integer {
				class.coefs[off] = o.coef
				placed = true
				break
			}
		}
		if placed {
			continue
		}
		class := &lcClass{base: o.p, coefs: map[int64]ast.Expr{}}
		if r, ok := extractSimpleRationalLiteral(o.p); ok && r != nil {
			for _, rep := range []*big.Rat{big.NewRat(-1, 1), big.NewRat(-1, 2)} {
				if new(big.Rat).Sub(r, rep).IsInt() {
					class.base = egRat(rep)
				}
			}
		}
		off, integer, ok := c.integerDifference(o.p, class.base)
		if !ok || !integer {
			return nil, false
		}
		class.coefs[off] = o.coef
		classes = append(classes, class)
	}
	for _, class := range classes {
		class.normalize()
	}
	return classes, true
}

// lcClass is sum_k coefs[k]*u^(base+k).
type lcClass struct {
	base  ast.Expr
	coefs map[int64]ast.Expr
}

// normalize moves the representative of a class that is neither integer nor half-integer to its lowest order.
func (class *lcClass) normalize() {
	if r, numeric := extractSimpleRationalLiteral(class.base); numeric && r != nil && new(big.Rat).Mul(r, big.NewRat(2, 1)).IsInt() {
		return
	}
	low, _ := class.bounds()
	if low == 0 {
		return
	}
	shifted := map[int64]ast.Expr{}
	for k, v := range class.coefs {
		shifted[k-low] = v
	}
	class.base, class.coefs = egAdd(class.base, egNum(low)), shifted
}

func (class *lcClass) bounds() (low, high int64) {
	first := true
	for k := range class.coefs {
		if first || k < low {
			low = k
		}
		if first || k > high {
			high = k
		}
		first = false
	}
	return low, high
}

// integerDifference is a-b when that is an integer; ok is false when it does not normalize or is past lcMaxTerms.
func (c *lcChart) integerDifference(a, b ast.Expr) (k int64, integer, ok bool) {
	d, ok := c.simp(egSub(a, b))
	if !ok {
		return 0, false, false
	}
	r, numeric := extractSimpleRationalLiteral(d)
	if !numeric || r == nil || !r.IsInt() {
		return 0, false, true
	}
	if !r.Num().IsInt64() || r.Num().Int64() > lcMaxTerms || r.Num().Int64() < -lcMaxTerms {
		return 0, true, false
	}
	return r.Num().Int64(), true, true
}

// reduceClass brings every order of a class to its representative P0 by parts, with I_P = int u^P e^(kappa*u) du:
//
//	I_P = u^P e^(kappa*u)/kappa - (P/kappa) I_(P-1),    I_P = u^(P+1) e^(kappa*u)/(P+1) - (kappa/(P+1)) I_(P+1),
//
// (NIST Handbook 8.8.2 is the same recurrence for the incomplete gamma function). The coefficient of I_(P0) is tested for zero
// exactly, so special functions that cancel do not appear, and an elementary integral has none.
func (c *lcChart) reduceClass(g *lcGroup, class *lcClass) bool {
	low, high := class.bounds()
	order := func(k int64) (ast.Expr, bool) { return c.simp(egAdd(class.base, egNum(k))) }
	get := func(k int64) ast.Expr {
		if v := class.coefs[k]; v != nil {
			return v
		}
		return egNum(0)
	}
	for k := high; k > 0; k-- {
		coef := get(k)
		p, ok := order(k)
		if !ok {
			return false
		}
		byKappa, ok := c.simp(egDiv(coef, g.kappa))
		if !ok {
			return false
		}
		g.elementary = egAdd(g.elementary, egMul(byKappa, lcPow(g.u.expr, p)))
		if class.coefs[k-1], ok = c.simp(egSub(get(k-1), egMul(byKappa, p))); !ok {
			return false
		}
	}
	for k := low; k < 0; k++ {
		coef := get(k)
		p1, ok := order(k + 1)
		if !ok {
			return false
		}
		byP, ok := c.simp(egDiv(coef, p1))
		if !ok {
			return false
		}
		g.elementary = egAdd(g.elementary, egMul(byP, lcPow(g.u.expr, p1)))
		if class.coefs[k+1], ok = c.simp(egSub(get(k+1), egMul(byP, g.kappa))); !ok {
			return false
		}
	}
	coef, ok := c.simp(get(0))
	return ok && c.addSpecial(g, class.base, coef)
}

// addSpecial adds coef * V * int u^P0 e^(kappa*u) du * e^(-kappa*u), nothing for coef = 0.
func (c *lcChart) addSpecial(g *lcGroup, p0, coef ast.Expr) bool {
	if c.isZero(coef) {
		return true
	}
	unit, ok := c.unit(g.v, g.sigma)
	if !ok {
		return false
	}
	shift, ok := c.simp(egNeg(egMul(g.kappa, g.u.a)))
	if !ok {
		return false
	}
	// V*e^(-kappa*u) = unit*exp(-kappa*a), because L = (u-a)/b.
	base, ok := c.baseIntegral(p0, g.kappa, g.u.expr)
	if !ok {
		return false
	}
	c.specials = append(c.specials, lcSpecial{coef, []ast.Expr{g.sigma}, g})
	g.special = egAdd(g.special, egMul(egMul(coef, egMul(unit, egCall("exp", shift))), base))
	return true
}

// baseIntegral is I_P0 = int u^P0 e^(kappa*u) du, kappa != 0: Ei for P0 = -1 (NIST Handbook 6.2.5), the error function
// for P0 = -1/2 (DLMF 7.2.1 with t = sqrt(kappa)*sqrt(u), whose square is kappa*u on every branch), and
// -u^(P+1)*(-kappa*u)^(-P-1)*Gamma(P+1, -kappa*u) otherwise (NIST Handbook 8.8.13; the power ratio is locally constant).
func (c *lcChart) baseIntegral(p0, kappa, u ast.Expr) (ast.Expr, bool) {
	r, numeric := extractSimpleRationalLiteral(p0)
	if numeric && r != nil && r.Cmp(big.NewRat(-1, 1)) == 0 {
		return egCall("Ei", egMul(kappa, u)), true
	}
	minus, okM := c.simp(egNeg(kappa))
	p1, okP := c.simp(egAdd(p0, egNum(1)))
	if !okM || !okP {
		return nil, false
	}
	if numeric && r != nil && r.Cmp(big.NewRat(-1, 2)) == 0 {
		return lcErrorFunction(egNum(1), kappa, minus, egCall("sqrt", u)), true
	}
	z := egMul(minus, u)
	return egMul(egNeg(lcPow(u, p1)), egMul(ast.NewPower(z, egNeg(p1)), egCall("GAMMA", p1, z))), true
}

// lcErrorFunction is (2/scale) * int exp(k*t^2) dt at t = z: sqrt(pi)/(scale*sqrt(k))*erfi(sqrt(k)*z), written with erf
// and minus = -k when k has a leading minus sign: two spellings of one entire function, whatever the sign of k.
func lcErrorFunction(scale, k, minus, z ast.Expr) ast.Expr {
	name := "erfi"
	if lcReadsNegative(k) {
		name, k = "erf", minus
	}
	root := egCall("sqrt", k)
	if egIsNum(k, 1) {
		root = egNum(1)
	}
	return egMul(egDiv(egCall("sqrt", ast.NewVar("pi")), egMul(scale, root)), egCall(name, egMul(root, z)))
}

// lcReadsNegative reports a constant written with a leading minus sign. It only chooses between erf(z) and
// -i*erfi(i*z), two spellings of one entire function.
func lcReadsNegative(k ast.Expr) bool {
	switch n := k.(type) {
	case *ast.UnaryExpr:
		return n.Op == ast.UnaryMinus && !lcReadsNegative(n.Expr)
	case *ast.BinaryExpr:
		if n.Op == ast.BinaryMul || n.Op == ast.BinaryDiv {
			return lcReadsNegative(n.Left) != lcReadsNegative(n.Right)
		}
	}
	return strings.HasPrefix(sfbpKey(k), "-")
}

// gaussian is r/alpha * int V*exp(q0+q1*L+q2*L^2) dL with V = unit*exp(sigma*L/alpha) and beta = q1+sigma/alpha:
// completing the square, exp(q0-beta^2/(4*q2)) * sqrt(pi)/(2*sqrt(q2)) * erfi(sqrt(q2)*(L+beta/(2*q2))) (DLMF 7.2.1).
func (c *lcChart) gaussian(g *lcGaussian) (ast.Expr, bool) {
	q0, q1, q2 := g.quad[0], g.quad[1], g.quad[2]
	coef, okC := c.simp(egDiv(g.coef, c.alpha))
	beta, okB := c.simp(egAdd(q1, egDiv(g.sigma, c.alpha)))
	if !okC || !okB {
		return nil, false
	}
	if c.isZero(coef) {
		return egNum(0), true
	}
	level, okL := c.simp(egSub(q0, egDiv(egPowInt(beta, 2), egMul(egNum(4), q2))))
	shift, okS := c.simp(egDiv(beta, egMul(egNum(2), q2)))
	unit, okU := c.unit(g.v, g.sigma)
	if !okL || !okS || !okU {
		return nil, false
	}
	minus, ok := c.simp(egNeg(q2))
	if !ok {
		return nil, false
	}
	c.specials = append(c.specials, lcSpecial{coef, []ast.Expr{q2, beta}, nil})
	l := egAdd(egCall("log", c.y), shift)
	head := egMul(coef, egMul(unit, egCall("exp", level)))
	return egMul(head, lcErrorFunction(egNum(2), q2, minus, l)), true
}

// independentSpecials reports that the special-function terms cannot add up to an elementary function: every coefficient is
// nonzero at a sample, and two terms of different groups belong to exponentials that differ at a sample. A nonzero sample
// proves the generic value nonzero. False is "not shown", used only to leave an integrand to the core.
func (c *lcChart) independentSpecials() bool {
	for i, s := range c.specials {
		if !c.sampledNonzero(s.coef) {
			return false
		}
		for _, t := range c.specials[:i] {
			if len(s.exponents) != len(t.exponents) || s.group != nil && s.group == t.group {
				continue
			}
			differ := false
			for k := range s.exponents {
				differ = differ || c.sampledNonzero(egSub(s.exponents[k], t.exponents[k]))
			}
			if !differ {
				return false
			}
		}
	}
	return true
}

// lcSampleZero is the size below which a sampled constant may be the rounding of zero: the parameters are of order 1.
const lcSampleZero = 1e-8

// sampledNonzero evaluates the constant e at two parameter sets.
func (c *lcChart) sampledNonzero(e ast.Expr) bool {
	for _, start := range []float64{0.737, 1.291} {
		env := map[string]complex128{}
		for i, name := range collectFreeParams(e, c.variable) {
			env[name] = complex(start+0.389*float64(i), 0.217+0.131*float64(i%3))
		}
		value, err := cdEval(e, c.variable, env)
		if size := cmplx.Abs(value.v); err == nil && size > lcSampleZero && !math.IsInf(size, 0) {
			return true
		}
	}
	return false
}
