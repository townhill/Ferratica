package polynomial

// The product of two different one-letter logarithm symbols over a simple pole that is the letter of
// neither (integrate_log_polylog.go, rule (e); RUBI 8.8 batch 26: by parts on Li_2(c*(a+b*x))/x leaves
// log(x)*log(1-c*(a+b*x))/(a+b*x)).
//
// Let D u_1 = n_1/(x-a_1), D u_2 = n_2/(x-a_2) and v = u_1/n_1 - u_2/n_2 (an EXPRESSION in the user's two
// calls, never a rewritten logarithm). Polarization is an algebraic identity:
//
//	u_1*u_2 = n_1*n_2/2 * ((u_1/n_1)^2 + (u_2/n_2)^2 - v^2).
//
// a_1 != a_2: D v = Dt/t with t = (x-a_1)/(x-a_2), so v^2/(x-beta) is integrated by the ladder F_s of the
// file comment of integrate_log_polylog.go (its proof uses only D u = n*Dt/t; NIST Handbook 25.12.10
// differentiated: d/dz Li_k(z) = Li_(k-1)(z)/z, Li_1(z) = -log(1-z)), and the two squares are rule (d).
// The result is in Li_2 and Li_3 of three cross ratios: every weight-three integral of this shape is
// classical.
//
// a_1 = a_2: D v = 0, v is locally constant, and u_1*u_2 = (n_2/n_1)*u_1^2 - n_2*v*u_1 (log(x-1) beside
// log(1-x)): the constant v stays in the answer as the expression it is.

import "ferratica/ast"

func (e *lpEngine) polarized(pole *lpPole, exps []int, ks []int, depth int) (ast.Expr, bool) {
	if len(ks) != 2 || exps[ks[0]] != 1 || exps[ks[1]] != 1 {
		return nil, false
	}
	s1, s2 := e.syms[ks[0]], e.syms[ks[1]]
	if len(s1.letters) != 1 || len(s2.letters) != 1 {
		return nil, false
	}
	a1, a2 := s1.letters[0].beta, s2.letters[0].beta
	n1, n2 := s1.letters[0].n, s2.letters[0].n
	if e.same(pole.beta, a1) || e.same(pole.beta, a2) {
		return nil, false
	}
	power := func(k, p int) (ast.Expr, bool) {
		only := make([]int, len(exps))
		only[k] = p
		return e.simplePole(pole, only, depth+1)
	}
	v := ast.NewSub(ast.NewDiv(cloneExprAST(s1.call), cloneExprAST(n1)), ast.NewDiv(cloneExprAST(s2.call), cloneExprAST(n2)))
	sq1, ok1 := power(ks[0], 2)
	if !ok1 {
		return nil, false
	}
	if e.same(a1, a2) {
		lin1, okL := power(ks[0], 1)
		if !okL {
			return nil, false
		}
		first := ast.NewMul(ast.NewDiv(cloneExprAST(n2), cloneExprAST(n1)), sq1)
		return ast.NewSub(first, ast.NewMul(ast.NewMul(cloneExprAST(n2), v), lin1)), true
	}
	sq2, ok2 := power(ks[1], 2)
	if !ok2 {
		return nil, false
	}
	x := e.x()
	t := ast.NewDiv(ast.NewSub(cloneExprAST(x), cloneExprAST(a1)), ast.NewSub(cloneExprAST(x), cloneExprAST(a2)))
	tb := e.tidy(ast.NewDiv(ast.NewSub(cloneExprAST(pole.beta), cloneExprAST(a1)), ast.NewSub(cloneExprAST(pole.beta), cloneExprAST(a2))))
	// dx/(x-beta) = dt/(t-tb) - dt/(t-1).
	vSquare := ast.NewSub(e.ladder(v, 2, sfbpOne(), t, tb), e.ladder(v, 2, sfbpOne(), t, sfbpOne()))
	sum := ast.NewSub(
		ast.NewAdd(ast.NewDiv(sq1, ast.NewPower(cloneExprAST(n1), lpInt(2))), ast.NewDiv(sq2, ast.NewPower(cloneExprAST(n2), lpInt(2)))),
		vSquare)
	return ast.NewMul(ast.NewDiv(ast.NewMul(cloneExprAST(n1), cloneExprAST(n2)), lpInt(2)), sum), true
}
