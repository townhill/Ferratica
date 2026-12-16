package polynomial

// Exact arithmetic for the exponential-polylogarithm route (integrate_exp_polylog.go, RUBI batch 22).
//
// The coefficient field is K2 = Q(params)(i)(s), where i^2 = -1 and s^2 = Delta for one real element Delta
// of Q(params) (the discriminant that the denominators a + b*sin(u), a + b*cos(u) share, Delta = a^2 - b^2).
// An element is p + q*s with p, q in Q(params)(i), and each of p, q is a pair of RationalFuncs
// (real part, imaginary part), so every zero test is EXACT: an element is zero exactly when its four
// RationalFuncs are the canonical zero. The parameters are assumed real, which is what makes
// (u + i*v)^-1 = (u - i*v)/(u^2 + v^2) legitimate; the final answer is checked against the original
// integrand at several parameter sets anyway.
//
// Over K2 the denominators that occur are products of powers of linear factors (E - rho), found by
// the quadratic formula (Lang, Algebra VI.8 is not needed: only the quadratic formula in characteristic 0), so
// partial fractions, Laurent expansions and Taylor shifts are plain polynomial arithmetic.

import (
	"math/big"
	"strings"

	"ferratica/ast"
)

// epDecline is the panic value used to abandon an attempt: the route declines, it never gives a verdict.
type epDecline struct{ why string }

func epFail(why string) { panic(epDecline{why}) }

// epCtx holds the field's one adjoined square root and the atom tables for the AST round trip.
type epCtx struct {
	delta    *RationalFunc // s^2 = delta (real); nil until a quadratic needs it
	atomVar  map[string]string
	atomAST  map[string]ast.Expr
	atomSeed int
}

func newEPCtx() *epCtx {
	return &epCtx{atomVar: map[string]string{}, atomAST: map[string]ast.Expr{}}
}

// epK is a + b*i + (c + d*i)*s with a, b, c, d in Q(params).
type epK struct{ a [4]*RationalFunc }

func epRF(r *big.Rat) *RationalFunc { return NewRationalConst(r) }

func epZeroK() epK {
	z := NewRationalZero()
	return epK{[4]*RationalFunc{z, z, z, z}}
}

func epConstK(r *big.Rat) epK {
	k := epZeroK()
	k.a[0] = epRF(r)
	return k
}

func epIntK(n int64) epK { return epConstK(big.NewRat(n, 1)) }

func epIK() epK {
	k := epZeroK()
	k.a[1] = NewRationalOne()
	return k
}

func epIsZero(k epK) bool {
	for _, r := range k.a {
		if r != nil && !r.IsZero() {
			return false
		}
	}
	return true
}

func (c *epCtx) sPart(k epK) bool { return !k.a[2].IsZero() || !k.a[3].IsZero() }

func epAdd(x, y epK) epK {
	var o epK
	for i := range o.a {
		o.a[i] = x.a[i].Add(y.a[i])
	}
	return o
}

func epNeg(x epK) epK {
	var o epK
	for i := range o.a {
		o.a[i] = x.a[i].Neg()
	}
	return o
}

func epSub(x, y epK) epK { return epAdd(x, epNeg(y)) }

func epEqual(x, y epK) bool { return epIsZero(epSub(x, y)) }

// cxMul multiplies (u0 + u1 i)(v0 + v1 i).
func cxMul(u0, u1, v0, v1 *RationalFunc) (*RationalFunc, *RationalFunc) {
	return u0.Mul(v0).Sub(u1.Mul(v1)), u0.Mul(v1).Add(u1.Mul(v0))
}

func (c *epCtx) epMul(x, y epK) epK {
	o := epZeroK()
	p0, p1 := cxMul(x.a[0], x.a[1], y.a[0], y.a[1])
	o.a[0], o.a[1] = p0, p1
	if c.sPart(x) || c.sPart(y) {
		if c.delta == nil {
			epFail("s part without a discriminant")
		}
		// q*q' * delta
		qq0, qq1 := cxMul(x.a[2], x.a[3], y.a[2], y.a[3])
		o.a[0] = o.a[0].Add(qq0.Mul(c.delta))
		o.a[1] = o.a[1].Add(qq1.Mul(c.delta))
		// p*q' + q*p'
		r0, r1 := cxMul(x.a[0], x.a[1], y.a[2], y.a[3])
		t0, t1 := cxMul(x.a[2], x.a[3], y.a[0], y.a[1])
		o.a[2], o.a[3] = r0.Add(t0), r1.Add(t1)
	}
	return o
}

// cxInv returns 1/(u0 + u1 i).
func cxInv(u0, u1 *RationalFunc) (*RationalFunc, *RationalFunc) {
	n := u0.Mul(u0).Add(u1.Mul(u1))
	if n.IsZero() {
		epFail("zero divisor")
	}
	return u0.Div(n), u1.Neg().Div(n)
}

func (c *epCtx) epInv(x epK) epK {
	if epIsZero(x) {
		epFail("inverse of zero")
	}
	o := epZeroK()
	if !c.sPart(x) {
		o.a[0], o.a[1] = cxInv(x.a[0], x.a[1])
		return o
	}
	// 1/(p + q s) = (p - q s)/(p^2 - q^2 delta).
	pp0, pp1 := cxMul(x.a[0], x.a[1], x.a[0], x.a[1])
	qq0, qq1 := cxMul(x.a[2], x.a[3], x.a[2], x.a[3])
	n0 := pp0.Sub(qq0.Mul(c.delta))
	n1 := pp1.Sub(qq1.Mul(c.delta))
	i0, i1 := cxInv(n0, n1)
	o.a[0], o.a[1] = cxMul(x.a[0], x.a[1], i0, i1)
	q0, q1 := cxMul(x.a[2], x.a[3], i0, i1)
	o.a[2], o.a[3] = q0.Neg(), q1.Neg()
	return o
}

func (c *epCtx) epDiv(x, y epK) epK { return c.epMul(x, c.epInv(y)) }

func (c *epCtx) epPowInt(x epK, n int) epK {
	if n < 0 {
		return c.epPowInt(c.epInv(x), -n)
	}
	out := epIntK(1)
	base := x
	for n > 0 {
		if n&1 == 1 {
			out = c.epMul(out, base)
		}
		base = c.epMul(base, base)
		n >>= 1
	}
	return out
}

// epRatConst reads an element of Q (no i, no s, no parameters) as a rational.
func epRatConst(k epK) (*big.Rat, bool) {
	if !k.a[1].IsZero() || !k.a[2].IsZero() || !k.a[3].IsZero() {
		return nil, false
	}
	return ratValueIfConstant(k.a[0])
}

// epGaussConst reads a constant element x + y*i of Q(i).
func epGaussConst(k epK) (x, y *big.Rat, ok bool) {
	if !k.a[2].IsZero() || !k.a[3].IsZero() {
		return nil, nil, false
	}
	x = new(big.Rat)
	y = new(big.Rat)
	if !k.a[0].IsZero() {
		v, okx := ratValueIfConstant(k.a[0])
		if !okx {
			return nil, nil, false
		}
		x = v
	}
	if !k.a[1].IsZero() {
		v, oky := ratValueIfConstant(k.a[1])
		if !oky {
			return nil, nil, false
		}
		y = v
	}
	return x, y, true
}

func epRatSqrt(r *big.Rat) (*big.Rat, bool) {
	if r.Sign() < 0 {
		return nil, false
	}
	n := new(big.Int).Sqrt(r.Num())
	d := new(big.Int).Sqrt(r.Denom())
	if new(big.Int).Mul(n, n).Cmp(r.Num()) != 0 || new(big.Int).Mul(d, d).Cmp(r.Denom()) != 0 {
		return nil, false
	}
	return new(big.Rat).SetFrac(n, d), true
}

// gaussSqrt returns w in Q(i) with w^2 = x + y*i, when there is one.
func gaussSqrt(x, y *big.Rat) (u, v *big.Rat, ok bool) {
	if y.Sign() == 0 {
		if r, okr := epRatSqrt(x); okr {
			return r, new(big.Rat), true
		}
		if r, okr := epRatSqrt(new(big.Rat).Neg(x)); okr {
			return new(big.Rat), r, true
		}
		return nil, nil, false
	}
	norm2 := new(big.Rat).Add(new(big.Rat).Mul(x, x), new(big.Rat).Mul(y, y))
	norm, okn := epRatSqrt(norm2)
	if !okn {
		return nil, nil, false
	}
	u2 := new(big.Rat).Quo(new(big.Rat).Add(norm, x), big.NewRat(2, 1))
	uu, oku := epRatSqrt(u2)
	if !oku || uu.Sign() == 0 {
		return nil, nil, false
	}
	vv := new(big.Rat).Quo(y, new(big.Rat).Mul(big.NewRat(2, 1), uu))
	return uu, vv, true
}

// polyMVContent returns the rational content of p (gcd of its coefficients, sign dropped).
func polyMVContent(p *PolyMV) *big.Rat {
	if p == nil || p.IsZero() {
		return new(big.Rat)
	}
	if p.Var == "" {
		return new(big.Rat).Abs(p.Const)
	}
	g := new(big.Rat)
	for t := p.Head; t != nil; t = t.Next {
		g = epRatGCD(g, polyMVContent(t.Coeff))
	}
	return g
}

// epRatGCD is gcd(a/b, c/d) = gcd(a, c)/lcm(b, d); gcd with zero is the other operand.
func epRatGCD(x, y *big.Rat) *big.Rat {
	if x.Sign() == 0 {
		return new(big.Rat).Set(y)
	}
	if y.Sign() == 0 {
		return new(big.Rat).Set(x)
	}
	n := new(big.Int).GCD(nil, nil, x.Num(), y.Num())
	lcm := new(big.Int).Div(new(big.Int).Mul(x.Denom(), y.Denom()), new(big.Int).GCD(nil, nil, x.Denom(), y.Denom()))
	return new(big.Rat).SetFrac(n, lcm)
}

// polyMVLeadingSign is the sign of the leading coefficient in the canonical term order.
func polyMVLeadingSign(p *PolyMV) int {
	for p != nil && !p.IsZero() && p.Var != "" {
		p = p.Head.Coeff
	}
	if p == nil || p.IsZero() || p.Const == nil {
		return 0
	}
	return p.Const.Sign()
}

// squareFactorRoot returns the largest k with k^2 dividing n (n > 0, small).
func squareFactorRoot(n *big.Int) *big.Int {
	k := big.NewInt(1)
	m := new(big.Int).Set(n)
	for p := int64(2); p <= 1000 && new(big.Int).Mul(big.NewInt(p), big.NewInt(p)).Cmp(m) <= 0; p++ {
		bp := big.NewInt(p)
		for new(big.Int).Rem(m, new(big.Int).Mul(bp, bp)).Sign() == 0 {
			m.Quo(m, new(big.Int).Mul(bp, bp))
			k.Mul(k, bp)
		}
	}
	return k
}

// epSqrt returns w with w^2 = d, adjoining s = sqrt(delta) to the field the first time a non-square
// constant appears. Only one adjoined root is supported.
func (c *epCtx) epSqrt(d epK) epK {
	if epIsZero(d) {
		return epZeroK()
	}
	if x, y, ok := epGaussConst(d); ok {
		if u, v, okS := gaussSqrt(x, y); okS {
			w := epConstK(u)
			w.a[1] = epRF(v)
			return w
		}
	}
	if c.sPart(d) || !d.a[1].IsZero() {
		epFail("sqrt of a non-real or s-dependent element")
	}
	dr := d.a[0]
	// An exact square over Q(params) (4*c^2*R^2) needs no adjoined root, and adjoining one would leave no room
	// for the discriminant that follows it (the biquadratic factorization in splitFactors, RUBI batch 25).
	if sq, ok := exactSquareRootRF(dr.Simplify()); ok && sq != nil {
		return epK{[4]*RationalFunc{sq, NewRationalZero(), NewRationalZero(), NewRationalZero()}}
	}
	if sq, ok := exactSquareRootRF(dr.Neg().Simplify()); ok && sq != nil {
		return epK{[4]*RationalFunc{NewRationalZero(), sq, NewRationalZero(), NewRationalZero()}} // i*sqrt(-d)
	}
	if c.delta == nil {
		// Delta = +-d/k^2 with k^2 the largest square dividing the rational content, oriented so that the
		// leading coefficient is positive (a^2 - b^2 rather than b^2 - a^2).
		cont := polyMVContent(dr.Num)
		k := big.NewRat(1, 1)
		if cont.Sign() > 0 {
			kn := squareFactorRoot(cont.Num())
			kd := squareFactorRoot(cont.Denom())
			k = new(big.Rat).SetFrac(kn, kd)
		}
		scale := new(big.Rat).Quo(big.NewRat(1, 1), new(big.Rat).Mul(k, k))
		delta := dr.Mul(epRF(scale))
		if polyMVLeadingSign(delta.Num)*polyMVLeadingSign(delta.Den) < 0 {
			c.delta = delta.Neg()
			out := epZeroK()
			out.a[3] = epRF(k) // sqrt(d) = k*i*s
			return out
		}
		c.delta = delta
		out := epZeroK()
		out.a[2] = epRF(k)
		return out
	}
	ratio := c.epDiv(d, epK{[4]*RationalFunc{c.delta, NewRationalZero(), NewRationalZero(), NewRationalZero()}})
	x, y, ok := epGaussConst(ratio)
	if !ok {
		epFail("second independent square root")
	}
	u, v, okS := gaussSqrt(x, y)
	if !okS {
		epFail("square root outside Q(i)(s)")
	}
	out := epZeroK()
	out.a[2], out.a[3] = epRF(u), epRF(v)
	return out
}

// ---- AST round trip -----------------------------------------------------------------------

func (c *epCtx) atom(e ast.Expr) epK {
	key := strings.TrimSpace(formatExpr(e))
	name, ok := c.atomVar[key]
	if !ok {
		name = "epa" + strings.Repeat("z", 0) + itoa(c.atomSeed)
		c.atomSeed++
		c.atomVar[key] = name
		c.atomAST[name] = cloneExprAST(e)
	}
	k := epZeroK()
	k.a[0] = NewRationalFunc(NewPolyVar(name), NewPolyConst(big.NewRat(1, 1)))
	return k
}

func itoa(n int) string { return big.NewInt(int64(n)).String() }

// fromAST reads a variable-free expression. Anything that is not field arithmetic becomes an opaque atom.
func (c *epCtx) fromAST(e ast.Expr) epK {
	if e == nil {
		return epZeroK()
	}
	switch n := e.(type) {
	case *ast.NumberLiteral:
		return epConstK(n.Value)
	case *ast.ComplexLiteral:
		re, _ := n.Real.Rat(nil)
		im, _ := n.Imag.Rat(nil)
		if re == nil || im == nil {
			epFail("complex literal")
		}
		k := epConstK(re)
		k.a[1] = epRF(im)
		return k
	case *ast.Symbol:
		if n.Name == "i" || n.Name == "I" {
			return epIK()
		}
		return c.atom(n)
	case *ast.UnaryExpr:
		in := c.fromAST(n.Expr)
		if n.Op == ast.UnaryMinus {
			return epNeg(in)
		}
		return in
	case *ast.BinaryExpr:
		switch n.Op {
		case ast.BinaryAdd:
			return epAdd(c.fromAST(n.Left), c.fromAST(n.Right))
		case ast.BinarySub:
			return epSub(c.fromAST(n.Left), c.fromAST(n.Right))
		case ast.BinaryMul:
			return c.epMul(c.fromAST(n.Left), c.fromAST(n.Right))
		case ast.BinaryDiv:
			return c.epDiv(c.fromAST(n.Left), c.fromAST(n.Right))
		case ast.BinaryPow:
			if p, ok := n.Right.(*ast.NumberLiteral); ok && p.Value.IsInt() && p.Value.Num().IsInt64() {
				if k := p.Value.Num().Int64(); k >= -12 && k <= 12 {
					return c.epPowInt(c.fromAST(n.Left), int(k))
				}
			}
		}
	}
	return c.atom(e)
}

// restore substitutes the atom variables back into a parsed AST.
func (c *epCtx) restore(e ast.Expr) ast.Expr {
	for name, a := range c.atomAST {
		e = substituteSymbolAST(e, name, cloneExprAST(a))
	}
	return e
}

func (c *epCtx) rfToAST(r *RationalFunc) ast.Expr {
	if r.IsZero() {
		return ast.NewNumberLiteral(new(big.Rat))
	}
	e, ok := rationalFuncToAST(r)
	if !ok {
		epFail("cannot print a coefficient")
	}
	return c.restore(e)
}

// sqrtDeltaAST is the printed s.
func (c *epCtx) sqrtDeltaAST() ast.Expr {
	return ast.NewCall("sqrt", c.rfToAST(c.delta))
}

// toAST prints an element.
func (c *epCtx) toAST(k epK) ast.Expr {
	var out ast.Expr
	add := func(t ast.Expr) {
		if out == nil {
			out = t
		} else {
			out = ast.NewAdd(out, t)
		}
	}
	term := func(r *RationalFunc, unit ast.Expr) {
		if r.IsZero() {
			return
		}
		v := c.rfToAST(r)
		if unit != nil {
			v = ast.NewMul(v, unit)
		}
		add(v)
	}
	term(k.a[0], nil)
	term(k.a[1], ast.NewVar("i"))
	if c.sPart(k) {
		sA := c.sqrtDeltaAST()
		term(k.a[2], sA)
		term(k.a[3], ast.NewMul(ast.NewVar("i"), cloneExprAST(sA)))
	}
	if out == nil {
		return ast.NewNumberLiteral(new(big.Rat))
	}
	return out
}

// ---- polynomials over K2 in E ---------------------------------------------------------------

type epPoly []epK

func epTrim(p epPoly) epPoly {
	for len(p) > 0 && epIsZero(p[len(p)-1]) {
		p = p[:len(p)-1]
	}
	return p
}

func epPAdd(x, y epPoly) epPoly {
	n := len(x)
	if len(y) > n {
		n = len(y)
	}
	out := make(epPoly, n)
	for i := range out {
		v := epZeroK()
		if i < len(x) {
			v = epAdd(v, x[i])
		}
		if i < len(y) {
			v = epAdd(v, y[i])
		}
		out[i] = v
	}
	return epTrim(out)
}

func epPNeg(x epPoly) epPoly {
	out := make(epPoly, len(x))
	for i, v := range x {
		out[i] = epNeg(v)
	}
	return out
}

func (c *epCtx) epPMul(x, y epPoly) epPoly {
	if len(x) == 0 || len(y) == 0 {
		return nil
	}
	out := make(epPoly, len(x)+len(y)-1)
	for i := range out {
		out[i] = epZeroK()
	}
	for i, a := range x {
		if epIsZero(a) {
			continue
		}
		for j, b := range y {
			out[i+j] = epAdd(out[i+j], c.epMul(a, b))
		}
	}
	return epTrim(out)
}

func (c *epCtx) epPScale(x epPoly, k epK) epPoly {
	out := make(epPoly, len(x))
	for i, v := range x {
		out[i] = c.epMul(v, k)
	}
	return epTrim(out)
}

// epPShiftE multiplies by E^m (m >= 0).
func epPShiftE(x epPoly, m int) epPoly {
	if len(x) == 0 {
		return nil
	}
	out := make(epPoly, len(x)+m)
	for i := range out {
		if i < m {
			out[i] = epZeroK()
		} else {
			out[i] = x[i-m]
		}
	}
	return out
}

// epLinear is E - root as a polynomial.
func epLinear(root epK) epPoly { return epPoly{epNeg(root), epIntK(1)} }

func (c *epCtx) epPPow(x epPoly, n int) epPoly {
	out := epPoly{epIntK(1)}
	for i := 0; i < n; i++ {
		out = c.epPMul(out, x)
	}
	return out
}

// epPDivMod divides a by b over the field.
func (c *epCtx) epPDivMod(a, b epPoly) (q, r epPoly) {
	b = epTrim(b)
	if len(b) == 0 {
		epFail("division by the zero polynomial")
	}
	r = append(epPoly(nil), epTrim(a)...)
	if len(r) < len(b) {
		return nil, r
	}
	q = make(epPoly, len(r)-len(b)+1)
	for i := range q {
		q[i] = epZeroK()
	}
	lcInv := c.epInv(b[len(b)-1])
	for len(r) >= len(b) {
		shift := len(r) - len(b)
		f := c.epMul(r[len(r)-1], lcInv)
		q[shift] = f
		for j := range b {
			r[shift+j] = epSub(r[shift+j], c.epMul(f, b[j]))
		}
		r = epTrim(r[:len(r)-1])
	}
	return epTrim(q), r
}

// epPTaylor returns the coefficients of p(root + y) in y.
func (c *epCtx) epPTaylor(p epPoly, root epK) epPoly {
	cur := append(epPoly(nil), p...)
	out := make(epPoly, 0, len(p))
	for len(cur) > 0 {
		// synthetic division by (E - root): remainder is the next Taylor coefficient.
		n := len(cur)
		quo := make(epPoly, n-1)
		carry := cur[n-1]
		for i := n - 2; i >= 0; i-- {
			quo[i] = carry
			carry = epAdd(cur[i], c.epMul(carry, root))
		}
		out = append(out, carry)
		cur = quo
	}
	return out
}
