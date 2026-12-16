package polynomial

// The reduction of the log-polylog route (integrate_log_polylog.go): int R(x) u_1^p_1 ... by parts, the
// simple-pole weight-1 case through W(beta, alpha), the power rule, and the Li_(k+1) ladder
// (NIST Handbook 25.12.1-25.12.2).

import (
	"math/big"

	"ferratica/ast"
)

func (e *lpEngine) solve(r ast.Expr, exps []int, depth int) (ast.Expr, bool) {
	key := formatExpr(r) + "|" + lpExpKey(exps)
	if v, ok := e.memo[key]; ok {
		return v, true
	}
	if e.failed[key] {
		return nil, false
	}
	// A key that is already being solved further up the stack is a tautology (rule (c) of simplePole exchanges
	// int u^p*v^q/(x-beta) with its mirror image), not progress: decline this path at once. The key itself is
	// not marked failed, because its own frame has not finished.
	if e.active[key] {
		lpDebug("cyclic reduction: R = %s, exps %v", formatExpr(r), exps)
		return nil, false
	}
	e.steps++
	if e.steps > lpMaxSteps || depth > lpMaxDepth {
		return nil, false
	}
	if e.active == nil {
		e.active = map[string]bool{}
	}
	e.active[key] = true
	ans, ok := e.solveUncached(r, exps, depth)
	delete(e.active, key)
	if !ok {
		e.failed[key] = true
		return nil, false
	}
	e.memo[key] = ans
	return ans, true
}

func (e *lpEngine) solveUncached(r ast.Expr, exps []int, depth int) (ast.Expr, bool) {
	// A sum of products of linear factors is read as written (integrate_log_polylog_structural.go); the expanded
	// fraction below is only for what that read declines.
	var dec *lpDecomp
	ok := false
	if !e.expandedOnly {
		dec, ok = e.decomposeStructural(r)
	}
	if !ok {
		r = e.tidy(r)
		if sfbpIsZero(r) {
			return sfbpZero(), true
		}
		if dec, ok = e.decompose(r); !ok {
			return nil, false
		}
	}
	x := e.x()
	// S: antiderivative of the polynomial and higher-pole parts.
	var s ast.Expr
	for k, c := range dec.poly {
		if sfbpIsZero(c) {
			continue
		}
		s = sfbpAdd(s, ast.NewDiv(ast.NewMul(cloneExprAST(c), ast.NewPower(cloneExprAST(x), lpInt(int64(k+1)))), lpInt(int64(k+1))))
	}
	for _, pole := range dec.poles {
		for j, c := range pole.coefs {
			if j < 2 {
				continue
			}
			term := ast.NewDiv(sfbpNegate(cloneExprAST(c)), ast.NewMul(lpInt(int64(j-1)), ast.NewPower(ast.NewSub(cloneExprAST(x), cloneExprAST(pole.beta)), lpInt(int64(j-1)))))
			s = sfbpAdd(s, term)
		}
	}
	var out ast.Expr
	weight := lpWeight(exps)
	if s != nil {
		out = sfbpAdd(out, ast.NewMul(cloneExprAST(s), e.monomial(exps)))
		if weight > 0 {
			for k, p := range exps {
				if p == 0 {
					continue
				}
				next := append([]int(nil), exps...)
				next[k]--
				sub, ok := e.solve(e.timesDu(s, e.syms[k]), next, depth+1)
				if !ok {
					return nil, false
				}
				out = ast.NewSub(out, ast.NewMul(lpInt(int64(p)), sub))
			}
		} else {
			// weight 0: S itself.
			out = cloneExprAST(s)
		}
	}
	for _, pole := range dec.poles {
		c := pole.coefs[1]
		if c == nil {
			continue
		}
		piece, ok := e.simplePole(pole, exps, depth)
		if !ok {
			return nil, false
		}
		out = sfbpAdd(out, ast.NewMul(cloneExprAST(c), piece))
	}
	return sfbpAnswerOrZero(out), true
}

// timesDu is s * D u (D u alone for a nil s) in the form its reader needs. The letter sum keeps the linear
// factors visible for the structural partial fractions. When that read declines (a polynomial part, for one) the
// expanded route runs, and it must get the normalised fraction: expanding the letter sum instead rebuilds the
// denominator from the roots, beta^3 - x^3 for x^3 + d/e, and the root read back from it, (beta^3)^(1/3), is no
// longer recognised as the letter beta (RUBI 3.3 rows log(c*(d+e*x^3)^p)^2*x^m: a division by beta - (beta^3)^(1/3)).
func (e *lpEngine) timesDu(s ast.Expr, sym *lpSymbol) ast.Expr {
	with := func(du ast.Expr) ast.Expr {
		if s == nil {
			return cloneExprAST(du)
		}
		return ast.NewMul(cloneExprAST(s), cloneExprAST(du))
	}
	if sym.duSum != nil && !e.expandedOnly {
		if r := with(sym.duSum); e.structuralReads(r) {
			return r
		}
	}
	return with(sym.du)
}

func (e *lpEngine) logOf(lin ast.Expr) ast.Expr { return ast.NewCall("log", cloneExprAST(lin)) }

// wTerm is int log(x-beta)/(x-alpha) dx.
func (e *lpEngine) wTerm(pole *lpPole, alpha ast.Expr) ast.Expr {
	x := e.x()
	l := e.logOf(pole.lin)
	if e.same(pole.beta, alpha) {
		return ast.NewDiv(ast.NewPower(l, lpInt(2)), lpInt(2))
	}
	arg1 := ast.NewDiv(ast.NewSub(cloneExprAST(x), cloneExprAST(alpha)), ast.NewSub(cloneExprAST(pole.beta), cloneExprAST(alpha)))
	arg2 := ast.NewDiv(ast.NewSub(cloneExprAST(x), cloneExprAST(pole.beta)), ast.NewSub(cloneExprAST(alpha), cloneExprAST(pole.beta)))
	return ast.NewAdd(ast.NewMul(cloneExprAST(l), ast.NewCall("log", arg1)), ast.NewCall("polylog", lpInt(2), arg2))
}

// mobius reads D u = n*Dt/t: t = x-alpha, or t = (x-a1)/(x-a2) for two letters of opposite residues.
func (e *lpEngine) mobius(sym *lpSymbol) (a1, a2, n ast.Expr, ok bool) {
	switch len(sym.letters) {
	case 1:
		return sym.letters[0].beta, nil, sym.letters[0].n, true
	case 2:
		if sfbpIsZero(e.tidy(ast.NewAdd(cloneExprAST(sym.letters[0].n), cloneExprAST(sym.letters[1].n)))) {
			return sym.letters[0].beta, sym.letters[1].beta, sym.letters[0].n, true
		}
	}
	return nil, nil, nil, false
}

// ladder is F_s of the file comment: its differential is u^p dt/(t-s).
func (e *lpEngine) ladder(u ast.Expr, p int, n, t, s ast.Expr) ast.Expr {
	z := ast.NewDiv(cloneExprAST(t), cloneExprAST(s))
	out := ast.Expr(ast.NewMul(ast.NewPower(cloneExprAST(u), lpInt(int64(p))), ast.NewCall("log", ast.NewSub(sfbpOne(), cloneExprAST(z)))))
	coef := new(big.Int).SetInt64(1)
	for k := 1; k <= p; k++ {
		// n^k p!/(p-k)!, the falling factorial p(p-1)...(p-k+1).
		coef.Mul(coef, big.NewInt(int64(p-k+1)))
		term := ast.Expr(ast.NewMul(ast.NewMul(ast.NewInteger(new(big.Int).Set(coef)), ast.NewPower(cloneExprAST(n), lpInt(int64(k)))),
			ast.NewMul(ast.NewPower(cloneExprAST(u), lpInt(int64(p-k))), ast.NewCall("polylog", lpInt(int64(k+1)), cloneExprAST(z)))))
		if k%2 == 0 {
			term = sfbpNegate(term)
		}
		out = ast.NewAdd(out, term)
	}
	return out
}

// simplePole is int M/(x-beta) dx.
func (e *lpEngine) simplePole(pole *lpPole, exps []int, depth int) (ast.Expr, bool) {
	weight := lpWeight(exps)
	if weight == 0 {
		return e.logOf(pole.lin), true
	}
	var ks []int
	for k, p := range exps {
		if p > 0 {
			ks = append(ks, k)
		}
	}
	x := e.x()
	if len(ks) == 1 {
		k := ks[0]
		sym := e.syms[k]
		p := exps[k]
		u := sym.call
		if p == 1 {
			out := ast.Expr(ast.NewMul(cloneExprAST(u), e.logOf(pole.lin)))
			for _, let := range sym.letters {
				out = ast.NewSub(out, ast.NewMul(cloneExprAST(let.n), e.wTerm(pole, let.beta)))
			}
			return out, true
		}
		a1, a2, n, ok := e.mobius(sym)
		if !ok {
			lpDebug("power %d of a symbol that is not one Moebius log", p)
			return nil, false
		}
		var t ast.Expr
		if a2 == nil {
			t = ast.NewSub(cloneExprAST(x), cloneExprAST(a1))
		} else {
			t = ast.NewDiv(ast.NewSub(cloneExprAST(x), cloneExprAST(a1)), ast.NewSub(cloneExprAST(x), cloneExprAST(a2)))
		}
		var out ast.Expr
		powerRule := ast.NewDiv(ast.NewPower(cloneExprAST(u), lpInt(int64(p+1))), ast.NewMul(cloneExprAST(n), lpInt(int64(p+1))))
		switch {
		case e.same(pole.beta, a1):
			out = powerRule
		case a2 != nil && e.same(pole.beta, a2):
			// no dt/(t-tb) piece
		default:
			var tb ast.Expr
			if a2 == nil {
				tb = ast.NewSub(cloneExprAST(pole.beta), cloneExprAST(a1))
			} else {
				tb = ast.NewDiv(ast.NewSub(cloneExprAST(pole.beta), cloneExprAST(a1)), ast.NewSub(cloneExprAST(pole.beta), cloneExprAST(a2)))
			}
			out = e.ladder(u, p, n, t, e.tidy(tb))
		}
		if a2 != nil {
			out = sfbpAdd2(out, sfbpNegate(e.ladder(u, p, n, t, sfbpOne())))
		}
		return out, true
	}
	// u1*u2^2 over the letter of u1: the closed form of weight 4 (integrate_log_polylog_weight4.go). Rule (c)
	// below only exchanges this integral with its mirror image.
	if out, ok := e.weightFourPole(pole, exps, ks); ok {
		return out, true
	}
	// Several symbols: rule (c) with a symbol whose single letter is the pole.
	for _, k := range ks {
		sym := e.syms[k]
		if len(sym.letters) != 1 || !e.same(sym.letters[0].beta, pole.beta) {
			continue
		}
		n := sym.letters[0].n
		p := exps[k]
		scale := ast.NewDiv(sfbpOne(), ast.NewMul(cloneExprAST(n), lpInt(int64(p+1))))
		bumped := append([]int(nil), exps...)
		bumped[k]++
		out := ast.Expr(ast.NewMul(cloneExprAST(scale), e.monomial(bumped)))
		for j, q := range exps {
			if q == 0 || j == k {
				continue
			}
			next := append([]int(nil), bumped...)
			next[j]--
			// u^(p+1) N/v_j * Dv_j, N already contains v_j^q: coefficient q.
			sub, ok := e.solve(e.timesDu(nil, e.syms[j]), next, depth+1)
			if !ok {
				return nil, false
			}
			out = ast.NewSub(out, ast.NewMul(ast.NewMul(cloneExprAST(scale), lpInt(int64(q))), sub))
		}
		return out, true
	}
	// u*v = ((u+kappa*v)^2 - (u-kappa*v)^2)/(4*kappa) when both combinations are single Moebius symbols
	// (inverse_hyperbolic_log_polylog.go, RUBI batch 26).
	if out, ok := e.ihlpProductPole(pole, exps); ok {
		return out, true
	}
	// Two one-letter symbols over a third pole: polarization (integrate_log_polylog_polarization.go).
	if piece, ok := e.polarized(pole, exps, ks, depth); ok {
		return piece, true
	}
	lpDebug("product of symbols over a pole that is no letter: %v at %s", exps, formatExpr(pole.beta))
	return nil, false
}
