package polynomial

// The steps of the polylogarithm order ladder (integrate_polylog_ladder.go): raising, the constant-w
// raising ladder, lowering by parts and the 2F1 tail.

import (
	"math/big"

	"ferratica/ast"
)

// reduce integrates coef*Li_s(u): piece is the integrated part, next what is still to integrate.
func (p *plgEngine) reduce(g *plgGroup, depth int) (piece, next ast.Expr, ok bool) {
	atom := g.atom
	w, okW := p.dlog(atom.u)
	if !okW {
		return nil, nil, false
	}
	w = p.tidy(w)
	if sfbpIsZero(w) {
		return nil, nil, false
	}
	p.addRef(ast.NewSub(sfbpOne(), cloneExprAST(atom.u)))
	// (raise) the whole coefficient.
	if c := p.tidy(ast.NewDiv(cloneExprAST(g.coef), cloneExprAST(w))); !containsVariable(c, p.variable) {
		return ast.NewMul(c, atom.shifted(1, p.s).expr()), nil, true
	}
	if !containsVariable(w, p.variable) && sfbpIsPolynomial(g.coef, p.variable) {
		return p.raiseLadder(atom, g.coef, w)
	}
	// (raise) term by term, then the pipeline for a term with a call of its own (log(1-u)*Li_2(u)*Du/u is
	// D(Li_2(u)^2/2) in the core's tower).
	var remaining ast.Expr
	order, integer := atom.integerOrder()
	for _, part := range sfbpDistribute(g.coef) {
		if c := p.tidy(ast.NewDiv(cloneExprAST(part), cloneExprAST(w))); !containsVariable(c, p.variable) {
			piece = sfbpAdd(piece, ast.NewMul(c, atom.shifted(1, p.s).expr()))
			continue
		}
		if integer && order >= 2 && plgHasCallOfVariable(part, p.variable) {
			if answer, okP := p.offer(ast.NewMul(cloneExprAST(part), atom.expr())); okP {
				piece = sfbpAdd(piece, answer)
				continue
			}
		}
		remaining = sfbpAdd(remaining, part)
	}
	if remaining == nil {
		return piece, nil, true
	}
	if integer && order <= 0 {
		// A rational function of u: nothing left of the ladder.
		return piece, ast.NewMul(remaining, atom.expr()), true
	}
	if !integer {
		if p.open++; p.open > plgMaxOpenLowerings {
			return nil, nil, false
		}
	}
	// (lower) by parts.
	prim, okP := p.primitive(remaining, depth)
	if !okP {
		return nil, nil, false
	}
	piece = sfbpAdd(piece, ast.NewMul(cloneExprAST(prim), atom.expr()))
	factor := sfbpNegate(ast.NewMul(prim, cloneExprAST(w))) // -P*w, to multiply Li_(s-1)(u)
	lower := atom.shifted(-1, p.s)
	switch {
	case integer && order == 1:
		tail, rest, okT := p.tail(factor, atom.u)
		if !okT {
			return nil, nil, false
		}
		return sfbpAdd(piece, tail), rest, true
	case integer && order == 2 && !plgNumericShape(ast.NewMul(cloneExprAST(factor), cloneExprAST(atom.u)), p.variable):
		// Symbolic exponents: the pipeline has no closed form for the logarithm; keep Li_1 on the ladder.
		one := ast.NewCall("polylog", ast.NewInteger(big.NewInt(1)), cloneExprAST(atom.u))
		return piece, ast.NewMul(factor, one), true
	}
	return piece, ast.NewMul(factor, lower.expr()), true
}

// raiseLadder is the constant-w ladder: int Q*Li_s(u) = sum_j (-1)^j Q^(j)*Li_(s+1+j)(u)/w^(j+1).
func (p *plgEngine) raiseLadder(atom plgAtom, q, w ast.Expr) (ast.Expr, ast.Expr, bool) {
	var piece ast.Expr
	current := cloneExprAST(q)
	wPower := cloneExprAST(w)
	for j := int64(0); j <= plgMaxRaiseDegree; j++ {
		term := ast.Expr(ast.NewDiv(ast.NewMul(cloneExprAST(current), atom.shifted(j+1, p.s).expr()), cloneExprAST(wPower)))
		if j%2 == 1 {
			term = sfbpNegate(term)
		}
		piece = sfbpAdd(piece, term)
		d, ok := p.derivative(current)
		if !ok {
			return nil, nil, false
		}
		current = p.tidy(d)
		if sfbpIsZero(current) {
			return piece, nil, true
		}
		wPower = ast.NewMul(wPower, cloneExprAST(w))
	}
	return nil, nil, false
}

// tail integrates factor*u/(1-u), the bottom of the ladder: by the 2F1 rule when factor*u is homogeneous
// with a symbolic degree, otherwise it is left to the pipeline (rest).
func (p *plgEngine) tail(factor, u ast.Expr) (piece, rest ast.Expr, ok bool) {
	g := ast.Expr(ast.NewMul(cloneExprAST(factor), cloneExprAST(u)))
	whole := ast.NewDiv(g, ast.NewSub(sfbpOne(), cloneExprAST(u)))
	if plgNumericShape(g, p.variable) {
		return nil, whole, true
	}
	lambda, okL := p.homogeneity(g)
	q, okQ := p.homogeneity(u)
	if !okL || !okQ || sfbpIsZero(q) {
		return nil, whole, true
	}
	shifted := p.tidy(ast.NewAdd(lambda, sfbpOne()))
	if sfbpIsZero(shifted) {
		return nil, whole, true
	}
	beta := p.tidy(ast.NewDiv(cloneExprAST(shifted), cloneExprAST(q)))
	if r, isNumber := extractNumericConstant(beta); isNumber && r.IsInt() && r.Sign() <= 0 {
		return nil, whole, true // 2F1(1, beta; beta+1; u) needs beta+1 not in {0, -1, ...}
	}
	f := ast.NewCall("Hypergeometric2F1", sfbpOne(), cloneExprAST(beta),
		p.tidy(ast.NewAdd(cloneExprAST(beta), sfbpOne())), cloneExprAST(u))
	return ast.NewDiv(ast.NewMul(ast.NewMul(g, p.x()), f), shifted), nil, true
}
