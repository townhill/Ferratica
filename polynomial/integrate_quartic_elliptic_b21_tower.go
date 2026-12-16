package polynomial

// Exact arithmetic in a TOWER OF ALGEBRAIC CONSTANTS for the quartic elliptic route (RUBI batch 21).
//
// The quartic route (integrate_quartic_elliptic_b20.go) carries the roots of the quartic as constants of the
// field K the one-radical engine computes in. Before this file the roots of one irreducible factor were INDEPENDENT
// indeterminates (CLAUDE.md section 7 override of batch 20): the algebraic relations between them were never used, so
// the exact arithmetic over K swelled without bound (sqrt(1+x^2+x^4)/(1+x^2) ran for minutes inside the multivariate
// gcd, which no operand-size meter sees). Here the roots are elements of a tower K_0 = Q(parameters) <= K_1 <= ... of
// simple extensions K_i = K_{i-1}[g_i]/(m_i(g_i)), m_i monic of degree k_i with coefficients in K_{i-1}; the
// generators g_i stand for radical expressions (square roots, a cube root), which are substituted back into the
// finished answer. Every element of K is then kept in the NORMAL FORM sum_{j<k} c_j g^j with c_j in the lower field and
// a denominator free of the generators, so addition, multiplication and zero tests are exact and cheap, and an
// inverse is an extended Euclid in K_{i-1}[g_i] (Lang, Algebra, V Sect. 1-2: K_{i-1}[g]/(m) is a field iff m is
// irreducible, and an element is invertible iff it is coprime to m).
//
// SOUNDNESS. The relation of a generator is only a CLAIM that the algebra is a field. An element whose gcd with m_i is
// not constant (a zero divisor: m_i is reducible over K_{i-1}) makes the inverse DECLINE, never return a value, so a
// reducible relation can lose an answer but never produce a wrong one; and the finished answer is certified against
// the original integrand by complex automatic differentiation in any case. The normal form is installed through
// ekCtx.tower, read by ekSimplified and ekInv (integrate_trig_elliptic_field.go); with no tower they are unchanged.

import (
	"math/big"
)

// ekTowerGen is one generator of the tower: its name (a polynomial variable) and the monic relation m (ascending
// coefficients, m[len(m)-1] = 1) with coefficients in the field of the earlier generators.
type ekTowerGen struct {
	name string
	m    []*RationalFunc
}

// ekTower is the list of generators, innermost first.
type ekTower struct{ gens []ekTowerGen }

func (t *ekTower) top() int { return len(t.gens) - 1 }

// polyCoeffsInVar returns c with p = sum_j c[j] * name^j, whatever the position of name in p's variable chain.
func polyCoeffsInVar(p *PolyMV, name string) []*PolyMV {
	if p == nil || p.IsZero() {
		return nil
	}
	if p.Var == "" {
		return []*PolyMV{p}
	}
	if p.Var == name {
		deg := 0
		for t := p.Head; t != nil; t = t.Next {
			if t.Exp > deg {
				deg = t.Exp
			}
		}
		res := make([]*PolyMV, deg+1)
		for i := range res {
			res[i] = NewPolyZero()
		}
		for t := p.Head; t != nil; t = t.Next {
			res[t.Exp] = res[t.Exp].Add(t.Coeff)
		}
		return res
	}
	var res []*PolyMV
	for t := p.Head; t != nil; t = t.Next {
		sub := polyCoeffsInVar(t.Coeff, name)
		if len(sub) == 0 {
			continue
		}
		mono := polyMVPow(NewPolyVar(p.Var), t.Exp)
		for j, c := range sub {
			for len(res) <= j {
				res = append(res, NewPolyZero())
			}
			res[j] = res[j].Add(c.Mul(mono))
		}
	}
	return res
}

func polyMentionsVar(p *PolyMV, name string) bool {
	if p == nil || p.Var == "" {
		return false
	}
	if p.Var == name {
		return true
	}
	for t := p.Head; t != nil; t = t.Next {
		if polyMentionsVar(t.Coeff, name) {
			return true
		}
	}
	return false
}

// Operations of the field K_l (l = -1 is Q(parameters)): the raw RationalFunc operation followed by the normal form.
func (cx *ekCtx) twAdd(l int, a, b *RationalFunc) *RationalFunc {
	cx.charge(rfTerms(a) + rfTerms(b))
	return cx.twReduce(l, a.Add(b))
}

func (cx *ekCtx) twSub(l int, a, b *RationalFunc) *RationalFunc {
	cx.charge(rfTerms(a) + rfTerms(b))
	return cx.twReduce(l, a.Sub(b))
}

func (cx *ekCtx) twMul(l int, a, b *RationalFunc) *RationalFunc {
	cx.charge(rfTerms(a) * rfTerms(b))
	return cx.twReduce(l, a.Mul(b))
}

func (cx *ekCtx) twInv(l int, a *RationalFunc) *RationalFunc {
	if a.IsZero() {
		panic(errEllipticDecline)
	}
	cx.charge(rfTerms(a))
	return cx.twReduce(l, a.Inv())
}

// twReduce brings r to the normal form of the field K_l.
func (cx *ekCtx) twReduce(l int, r *RationalFunc) *RationalFunc {
	if r.IsZero() {
		return r
	}
	if l < 0 {
		return r.Simplify()
	}
	g := cx.tower.gens[l]
	if !polyMentionsVar(r.Num, g.name) && !polyMentionsVar(r.Den, g.name) {
		return cx.twReduce(l-1, r)
	}
	k := len(g.m) - 1
	num := cx.twVector(l, r.Num)
	den := cx.twVector(l, r.Den)
	inv := cx.twInvVector(l, den)
	return cx.twAssemble(l, cx.twMulVector(l, num, inv), k)
}

// twVector reads p as a polynomial in the generator l and reduces it modulo m_l: a vector of k elements of K_{l-1}.
func (cx *ekCtx) twVector(l int, p *PolyMV) []*RationalFunc {
	g := cx.tower.gens[l]
	k := len(g.m) - 1
	one := newPolyOneDetached()
	var c []*RationalFunc
	for _, pc := range polyCoeffsInVar(p, g.name) {
		c = append(c, cx.twReduce(l-1, NewRationalFunc(pc, one)))
	}
	return cx.twFold(l, c, k)
}

// twFold reduces the coefficient list c (any length) modulo the monic m_l.
func (cx *ekCtx) twFold(l int, c []*RationalFunc, k int) []*RationalFunc {
	g := cx.tower.gens[l]
	c = append([]*RationalFunc(nil), c...)
	for d := len(c) - 1; d >= k; d-- {
		t := c[d]
		if t.IsZero() {
			continue
		}
		for j := 0; j < k; j++ {
			if g.m[j].IsZero() {
				continue
			}
			cx.charge(rfTerms(t) * rfTerms(g.m[j]))
			c[d-k+j] = cx.twReduce(l-1, c[d-k+j].Sub(t.Mul(g.m[j])))
		}
	}
	out := make([]*RationalFunc, k)
	for j := range out {
		if j < len(c) {
			out[j] = c[j]
		} else {
			out[j] = rationalZero
		}
	}
	return out
}

func (cx *ekCtx) twMulVector(l int, a, b []*RationalFunc) []*RationalFunc {
	k := len(a)
	prod := make([]*RationalFunc, 2*k-1)
	for i := range prod {
		prod[i] = rationalZero
	}
	for i, x := range a {
		if x.IsZero() {
			continue
		}
		for j, y := range b {
			if y.IsZero() {
				continue
			}
			cx.charge(rfTerms(x) * rfTerms(y))
			prod[i+j] = prod[i+j].Add(x.Mul(y)) // raw: one reduction per coefficient below
		}
	}
	for i := range prod {
		prod[i] = cx.twReduce(l-1, prod[i])
	}
	return cx.twFold(l, prod, k)
}

// twAssemble writes the vector sum_j v_j g^j as one element of K_l.
func (cx *ekCtx) twAssemble(l int, v []*RationalFunc, k int) *RationalFunc {
	g := NewPolyVar(cx.tower.gens[l].name)
	one := newPolyOneDetached()
	acc := rationalZero
	for j, c := range v {
		if c.IsZero() {
			continue
		}
		acc = acc.Add(c.Mul(NewRationalFunc(polyMVPow(g, j), one)))
	}
	return acc.Simplify()
}

// twInvVector inverts the vector d (an element of K_{l-1}[g]/(m_l)) by an extended Euclid in K_{l-1}[g]. A zero
// element or a non-constant gcd (a zero divisor) declines.
func (cx *ekCtx) twInvVector(l int, d []*RationalFunc) []*RationalFunc {
	k := len(d)
	d = twTrim(d)
	if len(d) == 0 {
		panic(errEllipticDecline)
	}
	out := make([]*RationalFunc, k)
	for i := range out {
		out[i] = rationalZero
	}
	if len(d) == 1 {
		out[0] = cx.twInv(l-1, d[0])
		return out
	}
	r0, r1 := twTrim(cx.tower.gens[l].m), d
	s0, s1 := []*RationalFunc{}, []*RationalFunc{ekConst(1)}
	for len(r1) > 0 {
		q, rem := cx.twDivMod(l-1, r0, r1)
		s2 := cx.twPolySub(l-1, s0, cx.twPolyMul(l-1, q, s1))
		r0, r1, s0, s1 = r1, rem, s1, s2
	}
	if len(r0) != 1 {
		panic(errEllipticDecline) // not coprime to m: a zero divisor
	}
	scale := cx.twInv(l-1, r0[0])
	for i, c := range s0 {
		if i < k {
			out[i] = cx.twMul(l-1, c, scale)
		}
	}
	return out
}

func twTrim(p []*RationalFunc) []*RationalFunc {
	n := len(p)
	for n > 0 && p[n-1].IsZero() {
		n--
	}
	return p[:n]
}

func (cx *ekCtx) twPolyMul(l int, a, b []*RationalFunc) []*RationalFunc {
	if len(a) == 0 || len(b) == 0 {
		return nil
	}
	out := make([]*RationalFunc, len(a)+len(b)-1)
	for i := range out {
		out[i] = rationalZero
	}
	for i, x := range a {
		for j, y := range b {
			out[i+j] = cx.twAdd(l, out[i+j], cx.twMul(l, x, y))
		}
	}
	return twTrim(out)
}

func (cx *ekCtx) twPolySub(l int, a, b []*RationalFunc) []*RationalFunc {
	n := len(a)
	if len(b) > n {
		n = len(b)
	}
	out := make([]*RationalFunc, n)
	for i := range out {
		x, y := rationalZero, rationalZero
		if i < len(a) {
			x = a[i]
		}
		if i < len(b) {
			y = b[i]
		}
		out[i] = cx.twSub(l, x, y)
	}
	return twTrim(out)
}

// twDivMod divides a by b (b nonzero) in K_l[g].
func (cx *ekCtx) twDivMod(l int, a, b []*RationalFunc) (q, r []*RationalFunc) {
	r = append([]*RationalFunc(nil), a...)
	if len(a) < len(b) {
		return nil, twTrim(r)
	}
	q = make([]*RationalFunc, len(a)-len(b)+1)
	for i := range q {
		q[i] = rationalZero
	}
	leadInv := cx.twInv(l, b[len(b)-1])
	for len(twTrim(r)) >= len(b) {
		r = twTrim(r)
		shift := len(r) - len(b)
		c := cx.twMul(l, r[len(r)-1], leadInv)
		q[shift] = c
		for j, bj := range b {
			r[shift+j] = cx.twSub(l, r[shift+j], cx.twMul(l, c, bj))
		}
	}
	return twTrim(q), twTrim(r)
}

// newTowerGenerator appends the generator name with relation m (ascending, monic) and returns it as an element of K.
func (t *ekTower) addGenerator(name string, m []*RationalFunc) *RationalFunc {
	t.gens = append(t.gens, ekTowerGen{name: name, m: m})
	return NewRationalFunc(NewPolyVar(name), newPolyOneDetached())
}

var _ = big.NewInt
