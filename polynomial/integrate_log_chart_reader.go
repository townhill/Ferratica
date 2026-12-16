package polynomial

// Reading an integrand as a sum of terms over the chart of one logarithm (integrate_log_chart.go).

import (
	"math/big"

	"ferratica/ast"
)

const (
	// lcMaxTerms bounds the terms of the expanded integrand and lcMaxPower the integer power of a sum that is
	// multiplied out: hang guards on the size of the expansion (CLAUDE.md section 7 override). Past them the route
	// declines, which is "not handled", never a verdict; the correct version has no bound.
	lcMaxTerms = 400
	lcMaxPower = 24
	// lcMaxWork bounds the sum of the sizes (syntax-tree nodes) of the constants that are normalized, and lcMaxNodes the size
	// of one of them: the number of terms does not bound the coefficients of (a+b*L)^24*(c+d*L)^24. The largest
	// RUBI integrand of the route spends 15229 nodes, its largest constant has 2760 (928 rows, 2026-12-03).
	lcMaxWork  = 300000
	lcMaxNodes = 20000
	// lcLogVar stands for L = log(Y) while an exponent is read as a polynomial in L.
	lcLogVar = "wL"
)

// lcAffine is an affine form c0 + c1*x, c1 != 0, kept as written.
type lcAffine struct {
	expr   ast.Expr
	c0, c1 ast.Expr
}

// lcPower is base^exponent with an exponent free of x.
type lcPower struct{ base, exponent ast.Expr }

// lcChart is the chart of L = log(Y): Y = const*n^alpha (d nil) or Y = const*(n/d)^alpha up to a locally constant
// unit, n and d affine and not proportional.
type lcChart struct {
	variable string
	eg       *egCtx
	y        ast.Expr
	yKey     string
	alpha    ast.Expr
	n, d     *lcAffine
	delta    ast.Expr // n1*d0 - n0*d1 for a Moebius chart

	bindings []*lcBinding // the distinct bindings read so far (normalPower)
	affines  []*lcAffine  // the distinct affine carriers read so far (carrierPower)
	specials []lcSpecial  // the special-function terms of the answer (independentSpecials)
	expired  func() bool  // the request's deadline
	spent    int          // work units, see lcMaxWork
}

// charge counts the size of e against the hang guards; false declines.
func (c *lcChart) charge(e ast.Expr) bool {
	n := astNodeCount(e)
	c.spent += n
	return n <= lcMaxNodes && c.spent <= lcMaxWork && (c.expired == nil || !c.expired())
}

// simp and isZero are the exact normalization and zero test of egCtx within the hang guards. A test that is not made is
// "not shown to be zero", and the next simp declines.
func (c *lcChart) simp(e ast.Expr) (ast.Expr, bool) {
	if !c.charge(e) {
		return nil, false
	}
	out, ok := c.eg.simp(e)
	return out, ok && c.charge(out)
}

func (c *lcChart) isZero(e ast.Expr) bool { return c.charge(e) && c.eg.isZero(e) }

// lcBinding is u = a + b*L, a and b free of x.
type lcBinding struct {
	expr, a, b ast.Expr
	key        string
}

// lcOuterLog is the factor log(c*u^p), as written.
type lcOuterLog struct {
	expr ast.Expr
	u    *lcBinding
	p    ast.Expr
}

// lcTerm is
//
//	coef * prod(carrier) * n^intN * d^intD * poly(x) * u^p * exp(quad[0]+quad[1]*L+quad[2]*L^2) * outer,
//
// where the logarithmic derivative of prod(carrier) is symN*dn/n + symD*dd/d.
type lcTerm struct {
	coef       ast.Expr
	carrier    []lcPower
	symN, symD ast.Expr
	intN, intD int64
	poly       []ast.Expr // nil for 1
	u          *lcBinding
	p          ast.Expr
	quad       []ast.Expr
	outer      *lcOuterLog
}

func lcConstant(coef ast.Expr) lcTerm {
	return lcTerm{coef: coef, symN: egNum(0), symD: egNum(0), p: egNum(0)}
}

// lcSplitPowers writes e^exponent as a product of powers of sums and symbols, up to a locally constant unit: what is
// free of x and the branch factors of the nested principal powers have no logarithmic derivative (Corless-Jeffrey
// 1996, Theorem 5 (b), (c), p.31).
func lcSplitPowers(e, exponent ast.Expr, variable string) []lcPower {
	if !containsVariable(e, variable) {
		return nil
	}
	switch n := e.(type) {
	case *ast.UnaryExpr:
		return lcSplitPowers(n.Expr, exponent, variable)
	case *ast.CallExpr:
		if lcIsCall(n, "sqrt") {
			return lcSplitPowers(n.Args[0], egMul(exponent, egRat(big.NewRat(1, 2))), variable)
		}
	case *ast.BinaryExpr:
		switch n.Op {
		case ast.BinaryMul:
			return append(lcSplitPowers(n.Left, exponent, variable), lcSplitPowers(n.Right, exponent, variable)...)
		case ast.BinaryDiv:
			return append(lcSplitPowers(n.Left, exponent, variable), lcSplitPowers(n.Right, egNeg(exponent), variable)...)
		case ast.BinaryPow:
			if !containsVariable(n.Right, variable) {
				return lcSplitPowers(n.Left, egMul(exponent, n.Right), variable)
			}
		}
	}
	return []lcPower{{e, exponent}}
}

// lcIsCall is isCallNamed for a function of one argument.
func lcIsCall(c *ast.CallExpr, names ...string) bool {
	return len(c.Args) == 1 && isCallNamed(c, names...)
}

// lcInnerLogArguments collects the arguments of the logarithms that depend on x and contain no logarithm.
func lcInnerLogArguments(e ast.Expr, variable string, out map[string]ast.Expr) {
	switch n := e.(type) {
	case *ast.UnaryExpr:
		lcInnerLogArguments(n.Expr, variable, out)
	case *ast.BinaryExpr:
		lcInnerLogArguments(n.Left, variable, out)
		lcInnerLogArguments(n.Right, variable, out)
	case *ast.CallExpr:
		if lcIsCall(n, "log", "ln") && containsVariable(n.Args[0], variable) && !containsLogCall(n.Args[0]) {
			out[sfbpKey(n.Args[0])] = n.Args[0]
			return
		}
		for _, a := range n.Args {
			lcInnerLogArguments(a, variable, out)
		}
	}
}

// newLCChart reads the chart of an integrand with exactly one logarithm of x (nested outer logarithms apart).
func newLCChart(parsed ast.Expr, variable string) (*lcChart, bool) {
	args := map[string]ast.Expr{}
	lcInnerLogArguments(parsed, variable, args)
	if len(args) != 1 {
		return nil, false
	}
	c := &lcChart{variable: variable, eg: newEgCtx(variable, parsed)}
	for key, arg := range args {
		c.y, c.yKey = arg, key
	}
	var alphaD ast.Expr
	for _, p := range lcSplitPowers(c.y, egNum(1), variable) {
		w, ok := c.affine(p.base)
		if !ok {
			return nil, false
		}
		switch {
		case c.n == nil:
			c.n, c.alpha = w, p.exponent
		case c.proportional(w, c.n):
			c.alpha = egAdd(c.alpha, p.exponent)
		case c.d == nil:
			c.d, alphaD = w, p.exponent
		case c.proportional(w, c.d):
			alphaD = egAdd(alphaD, p.exponent)
		default:
			return nil, false
		}
	}
	if c.n == nil {
		return nil, false
	}
	var ok bool
	if c.alpha, ok = c.simp(c.alpha); !ok || c.isZero(c.alpha) {
		return nil, false
	}
	if c.d == nil {
		return c, true
	}
	if !c.isZero(egAdd(c.alpha, alphaD)) {
		return nil, false
	}
	c.delta, ok = c.simp(egSub(egMul(c.n.c1, c.d.c0), egMul(c.n.c0, c.d.c1)))
	return c, ok
}

func (c *lcChart) affine(e ast.Expr) (*lcAffine, bool) {
	if containsLogCall(e) {
		return nil, false
	}
	co, ok := c.eg.polyCoeffs(e)
	if !ok || len(co) != 2 {
		return nil, false
	}
	return &lcAffine{e, co[0], co[1]}, true
}

func (c *lcChart) proportional(a, b *lcAffine) bool {
	return c.isZero(egSub(egMul(a.c0, b.c1), egMul(a.c1, b.c0)))
}

// binding reads e = a + b*L.
func (c *lcChart) binding(e ast.Expr) (*lcBinding, bool) {
	a, b, phi, ok := lgDecomposeSum(e, c.variable)
	if !ok || sfbpKey(phi) != c.yKey || c.isZero(b) {
		return nil, false
	}
	return &lcBinding{e, a, b, sfbpKey(e)}, true
}

// proportion returns lambda with u = lambda*v, exactly.
func (c *lcChart) proportion(u, v *lcBinding) (ast.Expr, bool) {
	if u.key == v.key {
		return egNum(1), true
	}
	lambda, ok := c.simp(egDiv(u.b, v.b))
	return lambda, ok && c.isZero(egSub(u.a, egMul(lambda, v.a)))
}

// lcScaledPower reports that (lambda*z)^p = lambda^p*z^p for every z with principal powers: p an integer, or lambda a
// positive number.
func lcScaledPower(lambda, p ast.Expr) bool {
	r, ok := extractSimpleRationalLiteral(lambda)
	return speIsIntegerLiteral(p) || ok && r != nil && r.Sign() > 0
}

// normalPower writes u^p as scale*v^p with v the first binding read that is proportional to u, so that two spellings of one
// binding (A+B*L and B*L+A, 2*A+2*B*L) meet in one group and what cancels is seen to cancel. A pair whose power of the
// ratio is only locally constant keeps two bindings.
func (c *lcChart) normalPower(u *lcBinding, p ast.Expr) (v *lcBinding, scale ast.Expr) {
	for _, known := range c.bindings {
		if lambda, ok := c.proportion(u, known); ok && lcScaledPower(lambda, p) {
			return known, lcConstantPower(lambda, p)
		}
	}
	c.bindings = append(c.bindings, u)
	return u, egNum(1)
}

// lcConstantPower is lambda^p for a pair of lcScaledPower. A positive fraction a/b is written a^p/b^p, so that 2^p and (1/2)^p
// are one constant to the exact zero test.
func lcConstantPower(lambda, p ast.Expr) ast.Expr {
	r, ok := extractSimpleRationalLiteral(lambda)
	if !ok || r == nil || r.Sign() <= 0 {
		return lcPow(lambda, p)
	}
	power := func(k *big.Int) ast.Expr {
		if k.IsInt64() && k.Int64() == 1 {
			return egNum(1)
		}
		return lcPow(egRat(new(big.Rat).SetInt(k)), p)
	}
	return egDiv(power(r.Num()), power(r.Denom()))
}

// proportionalBinding is the first binding read that is proportional to u: it has the same logarithmic derivative.
func (c *lcChart) proportionalBinding(u *lcBinding) *lcBinding {
	v, _ := c.normalPower(u, egNum(1))
	return v
}

func (c *lcChart) logBinding() *lcBinding {
	l := egCall("log", c.y)
	return &lcBinding{l, egNum(0), egNum(1), sfbpKey(l)}
}

func (c *lcChart) bindingTerm(u *lcBinding, p ast.Expr) lcTerm {
	v, scale := c.normalPower(u, p)
	t := lcConstant(scale)
	t.u, t.p = v, p
	return t
}

// terms expands e into a sum of terms.
func (c *lcChart) terms(e ast.Expr) ([]lcTerm, bool) {
	if !containsVariable(e, c.variable) {
		return []lcTerm{lcConstant(e)}, true
	}
	switch n := e.(type) {
	case *ast.UnaryExpr:
		if n.Op != ast.UnaryMinus {
			return nil, false
		}
		ts, ok := c.terms(n.Expr)
		return lcScale(ts, egNum(-1)), ok
	case *ast.Symbol:
		return c.polynomialTerm(e)
	case *ast.CallExpr:
		return c.callTerms(n)
	case *ast.BinaryExpr:
		switch n.Op {
		case ast.BinaryAdd, ast.BinarySub:
			return c.sumTerms(n)
		case ast.BinaryMul:
			l, okL := c.terms(n.Left)
			if !okL {
				return nil, false
			}
			r, okR := c.terms(n.Right)
			if !okR {
				return nil, false
			}
			return c.mulTerms(l, r)
		case ast.BinaryDiv:
			l, okL := c.terms(n.Left)
			if !okL {
				return nil, false
			}
			r, okR := c.powerTerms(n.Right, egNum(-1))
			if !okR {
				return nil, false
			}
			return c.mulTerms(l, r)
		case ast.BinaryPow:
			if !containsVariable(n.Right, c.variable) {
				return c.powerTerms(n.Left, n.Right)
			}
			if !containsVariable(n.Left, c.variable) {
				return c.exponentialTerms(e, n.Right, lcLogOfBase(n.Left))
			}
		}
	}
	return nil, false
}

// lcLogOfBase is log(G), 1 for Euler's number (a declared parameter e has another name here, reserved_symbol_names.go).
func lcLogOfBase(g ast.Expr) ast.Expr {
	if s, ok := g.(*ast.Symbol); ok && isEulerSymbolName(s.Name) {
		return egNum(1)
	}
	return egCall("log", g)
}

func lcScale(ts []lcTerm, k ast.Expr) []lcTerm {
	out := make([]lcTerm, len(ts))
	for i, t := range ts {
		t.coef = egMul(k, t.coef)
		out[i] = t
	}
	return out
}

// sumTerms keeps a polynomial in x and a binding a + b*L in one piece and expands any other sum.
func (c *lcChart) sumTerms(n *ast.BinaryExpr) ([]lcTerm, bool) {
	if !containsLogCall(n) {
		if ts, ok := c.polynomialTerm(n); ok {
			return ts, true
		}
	} else if u, ok := c.binding(n); ok {
		return []lcTerm{c.bindingTerm(u, egNum(1))}, true
	}
	l, okL := c.terms(n.Left)
	if !okL {
		return nil, false
	}
	r, okR := c.terms(n.Right)
	if !okR {
		return nil, false
	}
	if n.Op == ast.BinarySub {
		r = lcScale(r, egNum(-1))
	}
	out := append(append([]lcTerm(nil), l...), r...)
	return out, len(out) <= lcMaxTerms
}

// polynomialTerm reads a polynomial of x over the constants. One proportional to n or d is an exact power of it.
func (c *lcChart) polynomialTerm(e ast.Expr) ([]lcTerm, bool) {
	co, ok := c.eg.polyCoeffs(e)
	if !ok {
		return nil, false
	}
	t := lcConstant(egNum(1))
	t.poly = co
	return []lcTerm{c.pullChartFactors(t)}, true
}

// pullChartFactors moves the factors n and d of poly into intN and intD (exact division over the constants).
func (c *lcChart) pullChartFactors(t lcTerm) lcTerm {
	for _, f := range []struct {
		w *lcAffine
		k *int64
	}{{c.n, &t.intN}, {c.d, &t.intD}} {
		for f.w != nil && len(t.poly) > 1 {
			q, r, ok := c.eg.divCoeffs(t.poly, []ast.Expr{f.w.c0, f.w.c1})
			if !ok || len(q) == 0 || len(r) != 1 || !c.isZero(r[0]) {
				break
			}
			t.poly = q
			*f.k++
		}
	}
	if len(t.poly) == 1 {
		t.coef, t.poly = egMul(t.coef, t.poly[0]), nil
	}
	return t
}

func (c *lcChart) callTerms(n *ast.CallExpr) ([]lcTerm, bool) {
	switch {
	case lcIsCall(n, "sqrt"):
		return c.powerTerms(n.Args[0], egRat(big.NewRat(1, 2)))
	case lcIsCall(n, "exp"):
		return c.exponentialTerms(n, n.Args[0], egNum(1))
	case lcIsCall(n, "log", "ln"):
		if sfbpKey(n.Args[0]) == c.yKey {
			return []lcTerm{c.bindingTerm(c.logBinding(), egNum(1))}, true
		}
		u, p, ok := c.outerArgument(n.Args[0], egNum(1))
		if !ok {
			return nil, false
		}
		t := lcConstant(egNum(1))
		t.outer = &lcOuterLog{n, c.proportionalBinding(u), p}
		return []lcTerm{t}, true
	}
	return nil, false
}

// outerArgument reads e^exponent = const*u^p up to a locally constant unit, u = a + b*L.
func (c *lcChart) outerArgument(e, exponent ast.Expr) (*lcBinding, ast.Expr, bool) {
	powers := lcSplitPowers(e, exponent, c.variable)
	if len(powers) == 1 {
		if u, ok := c.binding(powers[0].base); ok {
			return u, powers[0].exponent, true
		}
	}
	return nil, nil, false
}

// exponentialTerms reads e = exp(arg*logBase) with arg a polynomial of degree at most 2 in L.
func (c *lcChart) exponentialTerms(e, arg, logBase ast.Expr) ([]lcTerm, bool) {
	image, ok := c.replaceLog(arg)
	if !ok {
		return nil, false
	}
	q, ok := c.eg.withVariable(lcLogVar).polyCoeffs(image)
	if !ok || len(q) < 2 || len(q) > 3 {
		return nil, false
	}
	for i := range q {
		if q[i], ok = c.simp(egMul(q[i], logBase)); !ok {
			return nil, false
		}
	}
	t := lcConstant(egNum(1))
	if len(q) == 3 {
		t.quad = q
		return []lcTerm{t}, true
	}
	// exp(q0+q1*L) has the logarithmic derivative alpha*q1*(dn/n - dd/d).
	t.carrier = []lcPower{{e, egNum(1)}}
	t.symN = egMul(c.alpha, q[1])
	if c.d != nil {
		t.symD = egNeg(t.symN)
	}
	return []lcTerm{t}, true
}

// replaceLog writes lcLogVar for L; ok is false when another dependence on x is left.
func (c *lcChart) replaceLog(e ast.Expr) (ast.Expr, bool) {
	var walk func(ast.Expr) ast.Expr
	walk = func(e ast.Expr) ast.Expr {
		switch n := e.(type) {
		case *ast.UnaryExpr:
			return &ast.UnaryExpr{Op: n.Op, Expr: walk(n.Expr)}
		case *ast.BinaryExpr:
			return &ast.BinaryExpr{Op: n.Op, Left: walk(n.Left), Right: walk(n.Right)}
		case *ast.CallExpr:
			if lcIsCall(n, "log", "ln") && sfbpKey(n.Args[0]) == c.yKey {
				return ast.NewVar(lcLogVar)
			}
			args := make([]ast.Expr, len(n.Args))
			for i, a := range n.Args {
				args[i] = walk(a)
			}
			return &ast.CallExpr{Callee: n.Callee, Args: args}
		}
		return e
	}
	out := walk(e)
	return out, !containsVariable(out, c.variable)
}

// powerTerms reads base^exponent, exponent free of x.
func (c *lcChart) powerTerms(base, exponent ast.Expr) ([]lcTerm, bool) {
	if !containsVariable(base, c.variable) {
		return []lcTerm{lcConstant(ast.NewPower(base, exponent))}, true
	}
	if containsLogCall(base) {
		if u, ok := c.binding(base); ok {
			return []lcTerm{c.bindingTerm(u, exponent)}, true
		}
	}
	if r, ok := extractSimpleRationalLiteral(exponent); ok && r != nil && r.IsInt() && r.Num().IsInt64() {
		return c.integerPower(base, r.Num().Int64())
	}
	return c.carrierPower(base, exponent)
}

func (c *lcChart) integerPower(base ast.Expr, k int64) ([]lcTerm, bool) {
	ts, ok := c.terms(base)
	if !ok || k > lcMaxTerms || k < -lcMaxTerms {
		return nil, false
	}
	if len(ts) == 1 {
		if t, ok := c.termPower(ts[0], k); ok {
			return []lcTerm{t}, true
		}
	}
	if k < 1 || k > lcMaxPower {
		return nil, false
	}
	out := ts
	for i := int64(1); i < k; i++ {
		if out, ok = c.mulTerms(out, ts); !ok {
			return nil, false
		}
	}
	return out, true
}

// termPower is t^k for an integer k: exact for principal powers, (z^p)^k = z^(p*k).
func (c *lcChart) termPower(t lcTerm, k int64) (lcTerm, bool) {
	if k == 1 {
		return t, true
	}
	if t.poly != nil || t.outer != nil {
		return t, false
	}
	kn := egNum(k)
	out := lcTerm{coef: egPowInt(t.coef, k), symN: egMul(kn, t.symN), symD: egMul(kn, t.symD), intN: k * t.intN, intD: k * t.intD, u: t.u, p: egMul(kn, t.p)}
	for _, f := range t.carrier {
		out.carrier = append(out.carrier, lcPower{f.base, egMul(kn, f.exponent)})
	}
	for _, q := range t.quad {
		out.quad = append(out.quad, egMul(kn, q))
	}
	return out, true
}

// carrierPower reads base^exponent, exponent not an integer, for a base that is a product of powers of forms
// proportional to n and d: the power itself is kept as a carrier, with its logarithmic exponents beside it.
func (c *lcChart) carrierPower(base, exponent ast.Expr) ([]lcTerm, bool) {
	t := lcConstant(egNum(1))
	for _, p := range lcSplitPowers(base, exponent, c.variable) {
		w, ok := c.affine(p.base)
		switch {
		case !ok:
			return nil, false
		case c.proportional(w, c.n):
			t.symN = egAdd(t.symN, p.exponent)
		case c.d != nil && c.proportional(w, c.d):
			t.symD = egAdd(t.symD, p.exponent)
		default:
			return nil, false
		}
	}
	base, t.coef = c.normalCarrier(base, exponent)
	t.carrier = []lcPower{{base, exponent}}
	return []lcTerm{t}, true
}

// normalCarrier writes base^exponent as scale*known^exponent with the first affine carrier read that is a positive multiple
// of base, for the same reason as normalPower.
func (c *lcChart) normalCarrier(base, exponent ast.Expr) (known, scale ast.Expr) {
	w, ok := c.affine(base)
	if !ok {
		return base, egNum(1)
	}
	for _, v := range c.affines {
		if !c.proportional(w, v) {
			continue
		}
		if lambda, ok := c.simp(egDiv(w.c1, v.c1)); ok && lcScaledPower(lambda, exponent) {
			return v.expr, lcConstantPower(lambda, exponent)
		}
	}
	c.affines = append(c.affines, w)
	return base, egNum(1)
}

func (c *lcChart) mulTerms(a, b []lcTerm) ([]lcTerm, bool) {
	var out []lcTerm
	for _, s := range a {
		for _, t := range b {
			p, ok := c.mulTerm(s, t)
			if !ok || len(out)+len(p) > lcMaxTerms {
				return nil, false
			}
			for _, t := range p {
				if !c.charge(t.coef) {
					return nil, false
				}
			}
			out = append(out, p...)
		}
	}
	return out, true
}

// mulTerm is s*t: one term, or several when a binding is rewritten in the other one.
func (c *lcChart) mulTerm(s, t lcTerm) ([]lcTerm, bool) {
	out := lcTerm{
		coef: egMul(s.coef, t.coef), carrier: lcMergePowers(append(append([]lcPower(nil), s.carrier...), t.carrier...)),
		symN: egAdd(s.symN, t.symN), symD: egAdd(s.symD, t.symD), intN: s.intN + t.intN, intD: s.intD + t.intD,
		outer: s.outer,
	}
	if t.outer != nil {
		if s.outer != nil {
			return nil, false
		}
		out.outer = t.outer
	}
	out.quad = lcAddQuad(s.quad, t.quad)
	var ok bool
	if out.poly, ok = c.mulPoly(s.poly, t.poly); !ok {
		return nil, false
	}
	return c.mulBindings(out, s, t)
}

func lcAddQuad(a, b []ast.Expr) []ast.Expr {
	switch {
	case a == nil:
		return b
	case b == nil:
		return a
	}
	return []ast.Expr{egAdd(a[0], b[0]), egAdd(a[1], b[1]), egAdd(a[2], b[2])}
}

// mulBindings puts the powers of u of s and t on out.
func (c *lcChart) mulBindings(out, s, t lcTerm) ([]lcTerm, bool) {
	switch {
	case s.u == nil || t.u == nil:
		if out.u, out.p = s.u, s.p; s.u == nil {
			out.u, out.p = t.u, t.p
		}
		return []lcTerm{out}, true
	case s.u.key != t.u.key:
		return c.rewriteBinding(out, s, t)
	}
	p, ok := c.simp(egAdd(s.p, t.p))
	if !ok {
		return nil, false
	}
	if out.u, out.p = s.u, p; c.isZero(p) {
		out.u, out.p = nil, egNum(0)
	}
	return []lcTerm{out}, true
}

// rewriteBinding handles two different bindings u, v when one, say v, has an integer power k and is proportional to u, or has a
// positive integer power k: both are affine in L, so v = (a_v - b_v*a_u/b_u) + (b_v/b_u)*u exactly and v^k is a polynomial in u.
func (c *lcChart) rewriteBinding(out, s, t lcTerm) ([]lcTerm, bool) {
	for _, pair := range [][2]lcTerm{{s, t}, {t, s}} {
		u, v := pair[0], pair[1]
		if lambda, ok := c.proportion(v.u, u.u); ok && speIsIntegerLiteral(v.p) {
			out.coef = egMul(out.coef, lcConstantPower(lambda, v.p))
			v.u = u.u
			return c.mulBindings(out, u, v)
		}
	}
	k, ok := lcSmallPower(t.p)
	if !ok {
		s, t = t, s
		if k, ok = lcSmallPower(t.p); !ok {
			return nil, false
		}
	}
	ratio, okR := c.simp(egDiv(t.u.b, s.u.b))
	if !okR {
		return nil, false
	}
	shift, okS := c.simp(egSub(t.u.a, egMul(ratio, s.u.a)))
	if !okS {
		return nil, false
	}
	var terms []lcTerm
	for i := int64(0); i <= k; i++ {
		if i < k && c.isZero(shift) {
			continue
		}
		p, ok := c.simp(egAdd(s.p, egNum(i)))
		if !ok {
			return nil, false
		}
		term := out
		binomial := ast.NewNumberLiteral(new(big.Rat).SetInt(egBinomial(int(k), int(i))))
		term.coef = egMul(out.coef, egMul(binomial, egMul(egPowInt(ratio, i), egPowInt(shift, k-i))))
		if term.u, term.p = s.u, p; c.isZero(p) {
			term.u, term.p = nil, egNum(0)
		}
		terms = append(terms, term)
	}
	return terms, true
}

// lcSmallPower reads a positive integer power within lcMaxPower.
func lcSmallPower(p ast.Expr) (int64, bool) {
	r, ok := extractSimpleRationalLiteral(p)
	if !ok || r == nil || !r.IsInt() || !r.Num().IsInt64() {
		return 0, false
	}
	k := r.Num().Int64()
	return k, k > 0 && k <= lcMaxPower
}

func (c *lcChart) mulPoly(a, b []ast.Expr) ([]ast.Expr, bool) {
	if a == nil {
		return b, true
	}
	if b == nil {
		return a, true
	}
	out := make([]ast.Expr, len(a)+len(b)-1)
	for i := range out {
		var sum ast.Expr = egNum(0)
		for j := range a {
			if i-j >= 0 && i-j < len(b) {
				sum = egAdd(sum, egMul(a[j], b[i-j]))
			}
		}
		s, ok := c.simp(sum)
		if !ok {
			return nil, false
		}
		out[i] = s
	}
	return out, true
}

// lcMergePowers adds the exponents of equal bases (z^p*z^q = z^(p+q), exact for principal powers).
func lcMergePowers(ps []lcPower) []lcPower {
	var out []lcPower
	at := map[string]int{}
	for _, p := range ps {
		key := sfbpKey(p.base)
		if i, seen := at[key]; seen {
			out[i].exponent = egAdd(out[i].exponent, p.exponent)
			continue
		}
		at[key] = len(out)
		out = append(out, p)
	}
	return out
}
