package polynomial

// Reading R(x) * prod (u_i + v_i x)^(q_i) for the linear-radical elliptic route: x-free constants, linear
// forms with rational exponents, and a polynomial numerator.

import (
	"math/big"
	"strings"

	"ferratica/ast"
)

type lrFactor struct {
	u, v lrs
	q    *big.Rat
	key  string
}

type lrParsed struct {
	variable string
	kappa    lrs
	factors  []*lrFactor
	num      lrPoly
	quads    int  // quadratic radicands split through their roots
	maxQuads int  // at most this many (1 by default; 2 for the end-of-chain pass of integrate_linrad_two_quadratics_b21.go)
	split    bool // a fractional power of a product or of c*(linear): the radicals as written differ by a unit
	bad      bool
}

func lrRatAST(q *big.Rat) ast.Expr { return lrRat(q).ast() }

// lrPolyOf reads e as a polynomial in the variable with x-free coefficients.
func lrPolyOf(e ast.Expr, variable string) (lrPoly, bool) {
	if !containsVariable(e, variable) {
		return lrPoly{lrConst(e)}, true
	}
	switch n := e.(type) {
	case *ast.Symbol:
		if n.Name == variable {
			return lrPoly{lrInt(0), lrInt(1)}, true
		}
	case *ast.UnaryExpr:
		p, ok := lrPolyOf(n.Expr, variable)
		if !ok {
			return nil, false
		}
		if n.Op == ast.UnaryMinus {
			return lrPolyScale(p, lrInt(-1)), true
		}
		return p, n.Op == ast.UnaryPlus
	case *ast.BinaryExpr:
		return lrPolyBinary(n, variable)
	}
	return nil, false
}

func lrPolyBinary(n *ast.BinaryExpr, variable string) (lrPoly, bool) {
	if n.Op == ast.BinaryPow {
		k, ok := sfbpSmallInteger(n.Right)
		if !ok || k < 0 || k > 12 {
			return nil, false
		}
		p, ok := lrPolyOf(n.Left, variable)
		if !ok {
			return nil, false
		}
		return lrPolyPow(p, int(k)), true
	}
	if n.Op == ast.BinaryDiv {
		if containsVariable(n.Right, variable) {
			return nil, false
		}
		p, ok := lrPolyOf(n.Left, variable)
		if !ok {
			return nil, false
		}
		d := lrConst(n.Right)
		if d.isZero() {
			return nil, false
		}
		return lrPolyScale(p, lrDiv(lrInt(1), d)), true
	}
	l, okL := lrPolyOf(n.Left, variable)
	r, okR := lrPolyOf(n.Right, variable)
	if !okL || !okR {
		return nil, false
	}
	switch n.Op {
	case ast.BinaryAdd:
		return lrPolyAdd(l, r), true
	case ast.BinarySub:
		return lrPolyAdd(l, lrPolyScale(r, lrInt(-1))), true
	case ast.BinaryMul:
		return lrPolyMul(l, r), true
	}
	return nil, false
}

func lrParse(e ast.Expr, variable string) (*lrParsed, bool) {
	return lrParseWith(e, variable, 1)
}

// lrParseWith is lrParse admitting up to maxQuads quadratic radicands.
func lrParseWith(e ast.Expr, variable string, maxQuads int) (*lrParsed, bool) {
	p := &lrParsed{variable: variable, kappa: lrInt(1), num: lrPoly{lrInt(1)}, maxQuads: maxQuads}
	p.walk(e, big.NewRat(1, 1), 0)
	if p.bad {
		return nil, false
	}
	return p, true
}

func (p *lrParsed) addKappa(c lrs, q *big.Rat) {
	if q.IsInt() && q.Num().IsInt64() && q.Num().Int64() >= -64 && q.Num().Int64() <= 64 {
		p.kappa = lrMul(p.kappa, lrPow(c, int(q.Num().Int64())))
		return
	}
	p.kappa = lrMul(p.kappa, lrs{e: ast.NewPower(c.ast(), lrRatAST(q))})
}

func (p *lrParsed) walk(e ast.Expr, q *big.Rat, depth int) {
	if p.bad || depth > 40 {
		p.bad = true
		return
	}
	if !containsVariable(e, p.variable) {
		p.addKappa(lrConst(e), q)
		return
	}
	switch n := e.(type) {
	case *ast.UnaryExpr:
		if n.Op == ast.UnaryMinus && q.IsInt() {
			p.addKappa(lrInt(-1), q)
			p.walk(n.Expr, q, depth+1)
			return
		}
	case *ast.BinaryExpr:
		switch n.Op {
		case ast.BinaryMul, ast.BinaryDiv:
			if !q.IsInt() {
				p.split = true
			}
			rq := q
			if n.Op == ast.BinaryDiv {
				rq = new(big.Rat).Neg(q)
			}
			p.walk(n.Left, q, depth+1)
			p.walk(n.Right, rq, depth+1)
			return
		case ast.BinaryPow:
			if r, ok := ratOfExpr(n.Right); ok && !containsVariable(n.Right, p.variable) {
				p.walk(n.Left, new(big.Rat).Mul(q, r), depth+1)
				return
			}
			p.bad = true
			return
		}
	case *ast.CallExpr:
		if n.Callee != nil && strings.EqualFold(n.Callee.Name, "sqrt") && len(n.Args) == 1 {
			p.walk(n.Args[0], new(big.Rat).Mul(q, big.NewRat(1, 2)), depth+1)
			return
		}
		p.bad = true
		return
	}
	poly, ok := lrPolyOf(e, p.variable)
	if !ok {
		p.walkLaurent(e, q, depth)
		return
	}
	p.walkPoly(poly, q)
}

func (p *lrParsed) addLinear(u, v lrs, q *big.Rat) {
	key := sfbpKey(u.ast()) + "|" + sfbpKey(v.ast())
	for _, f := range p.factors {
		if f.key == key {
			f.q = new(big.Rat).Add(f.q, q)
			return
		}
	}
	p.factors = append(p.factors, &lrFactor{u: u, v: v, q: new(big.Rat).Set(q), key: key})
}

// walkLaurent reads e as p(x)/x^k (k > 0): the quotient of a fractional power is split, so the unit is kept.
func (p *lrParsed) walkLaurent(e ast.Expr, q *big.Rat, depth int) {
	l, ok := lrLaurentOf(e, p.variable)
	if !ok || l.k <= 0 {
		p.bad = true
		return
	}
	if !q.IsInt() {
		p.split = true
	}
	p.addLinear(lrInt(0), lrInt(1), new(big.Rat).Mul(q, big.NewRat(int64(-l.k), 1)))
	p.walkPoly(l.p, q)
}

func (p *lrParsed) walkPoly(poly lrPoly, q *big.Rat) {
	switch len(poly) {
	case 2:
		p.addLinear(poly[0], poly[1], q)
	case 3, 4, 5:
		if q.IsInt() && q.Sign() > 0 && q.Num().Int64() <= 6 {
			p.num = lrPolyMul(p.num, lrPolyPow(poly, int(q.Num().Int64())))
			return
		}
		if len(poly) == 3 && !q.IsInt() {
			p.addQuadratic(poly, q)
			return
		}
		p.bad = true
	default:
		p.bad = true
	}
}

// addQuadratic reads alpha (x-r1)(x-r2) under a fractional power: sqrt(alpha) and the two roots through
// the discriminant (the roots are algebraic over the parameters; the unit between the written radical and
// the product of principal radicals is kept through split).
func (p *lrParsed) addQuadratic(poly lrPoly, q *big.Rat) {
	c, b, a := poly[0], poly[1], poly[2]
	disc := lrSub(lrMul(b, b), lrMul(lrInt(4), lrMul(a, c)))
	if disc.isZero() {
		p.bad = true
		return
	}
	s := lrSqrt(disc)
	twoA := lrMul(lrInt(2), a)
	r1 := lrDiv(lrAdd(lrNeg(b), s), twoA)
	r2 := lrDiv(lrSub(lrNeg(b), s), twoA)
	p.quads++
	if p.quads > p.maxQuads {
		// Two quadratic radicands ((c+d*x^2)^(1/2)*(e+f*x^2)^(1/2) ...) are answered by the existing Appell F1 routes,
		// which this route must not preempt (RUBI batch 20 regression screen, 1.1.2.3 rows).
		p.bad = true
		return
	}
	p.split = true
	p.addKappa(a, q)
	p.addLinear(lrNeg(r1), lrInt(1), q)
	p.addLinear(lrNeg(r2), lrInt(1), q)
}
