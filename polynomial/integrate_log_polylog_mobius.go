package polynomial

// The Moebius chart of the logarithm-polylogarithm route (integrate_log_polylog.go, round 3, family J).
//
// THE CLASS. R(x) times a polynomial in logarithm symbols u_j = log(g_j(x)) as the user wrote them, where the
// product has no reduction in x itself (a pole that is a letter of a two-letter symbol and of no one-letter symbol,
// e.g. log((b*c-a*d)/(b*(c+d*x)))*log(e*(a+b*x)/(c+d*x))^2/((c+d*x)*(a*g+b*g*x)), RUBI 3.2.2) but becomes one in the
// variable  t = (x - p)/(x - q)  for two of its points p, q (letters or poles):
//
//	x = (p - q*t)/(1 - t),     dx = (p - q)/(1 - t)^2 dt,     dt/t = dx/(x-p) - dx/(x-q).
//
// Every call log(g(x)) is read in t as the SAME value, log(g(x(t))) (x(t) evaluates to the user's x because
// t(x(t)) = t, so no branch term arises), the reduction runs on the image in t (a one-letter symbol over a pole that is
// its own letter, the Moebius ladders F_s of integrate_log_polylog.go: NIST Handbook 25.12.1-25.12.2), and the answer
// is carried back by t = (x-p)/(x-q) with every image call replaced by the user's call. The reduction uses a symbol
// only through D u, which t-substitution preserves; the replacement of the image call by the user's call changes
// nothing in any derivative. Candidates (p, q) are tried in a fixed order under the work counter of lpCore; a decline
// is "not handled", never a verdict, and the answer is certified by the caller against the ORIGINAL integrand.

import (
	"ferratica/ast"
)

const lpMobiusMaxPairs = 8

// lpMobiusPoints are the distinct points (as elements of Q(params)) of the integrand: the letters of every symbol
// first, then the poles of the rational cofactors.
func lpMobiusPoints(work ast.Expr, variable string, safe []string) ([]ast.Expr, bool) {
	eng := &lpEngine{variable: variable, params: safe, memo: map[string]ast.Expr{}, failed: map[string]bool{}}
	eng.s = &sfbpEngine{variable: variable, params: safe, inner: sfbpMaxInner, memo: map[string]ast.Expr{}}
	if !eng.findSymbols(work) || len(eng.syms) == 0 {
		return nil, false
	}
	var pts []ast.Expr
	add := func(b ast.Expr) {
		for _, p := range pts {
			if eng.same(p, b) {
				return
			}
		}
		pts = append(pts, b)
	}
	for _, s := range eng.syms {
		if _, _, _, ok := eng.mobius(s); ok && len(s.letters) == 2 {
			add(s.letters[0].beta)
			add(s.letters[1].beta)
		}
	}
	for _, s := range eng.syms {
		for _, l := range s.letters {
			add(l.beta)
		}
	}
	terms, ok := eng.expand(work)
	if !ok {
		return nil, false
	}
	for _, t := range terms {
		if dec, ok := eng.decomposeStructural(t.coef); ok {
			for _, p := range dec.poles {
				add(p.beta)
			}
		}
	}
	return pts, len(pts) >= 2
}

// lpMobiusImage is the integrand in t: f(x(t))*dx/dt, with the Jacobian (p-q)/(1-t)^2.
func lpMobiusImage(work ast.Expr, variable, t string, p, q ast.Expr) ast.Expr {
	one := sfbpOne()
	tv := ast.NewVar(t)
	xOfT := ast.NewDiv(ast.NewSub(cloneExprAST(p), ast.NewMul(cloneExprAST(q), cloneExprAST(tv))), ast.NewSub(cloneExprAST(one), cloneExprAST(tv)))
	img := substituteSymbolAST(cloneExprAST(work), variable, xOfT)
	jac := ast.NewDiv(ast.NewSub(cloneExprAST(p), cloneExprAST(q)), ast.NewPower(ast.NewSub(cloneExprAST(one), cloneExprAST(tv)), lpInt(2)))
	return ast.NewMul(img, jac)
}

// lpMobiusCalls lists the log calls of work with their image calls (the same call with x replaced by x(t)).
func lpMobiusCalls(work ast.Expr, variable string, xOfT ast.Expr, out map[string]ast.Expr) {
	switch n := work.(type) {
	case *ast.BinaryExpr:
		lpMobiusCalls(n.Left, variable, xOfT, out)
		lpMobiusCalls(n.Right, variable, xOfT, out)
	case *ast.UnaryExpr:
		lpMobiusCalls(n.Expr, variable, xOfT, out)
	case *ast.CallExpr:
		if n.Callee != nil && containsVariable(n, variable) {
			img := substituteSymbolAST(cloneExprAST(n), variable, xOfT)
			out[sfbpKey(img)] = n
		}
		for _, a := range n.Args {
			lpMobiusCalls(a, variable, xOfT, out)
		}
	}
}

// lpMobiusAnswer tries the charts t = (x-p)/(x-q); the answer is in x, with the user's calls.
func lpMobiusAnswer(work ast.Expr, variable string, safe []string) (ast.Expr, bool) {
	pts, ok := lpMobiusPoints(work, variable, safe)
	if !ok {
		return nil, false
	}
	tName := freshVariableName("tmb", work)
	tried := 0
	for _, p := range pts {
		for _, q := range pts {
			if p == q || sfbpKey(p) == sfbpKey(q) {
				continue
			}
			if tried++; tried > lpMobiusMaxPairs {
				return nil, false
			}
			if total, ok := lpMobiusTry(work, variable, tName, p, q, safe); ok {
				return total, true
			}
		}
	}
	return nil, false
}

func lpMobiusTry(work ast.Expr, variable, t string, p, q ast.Expr, safe []string) (ast.Expr, bool) {
	tv := ast.NewVar(t)
	xOfT := ast.NewDiv(ast.NewSub(cloneExprAST(p), ast.NewMul(cloneExprAST(q), cloneExprAST(tv))), ast.NewSub(sfbpOne(), cloneExprAST(tv)))
	calls := map[string]ast.Expr{}
	lpMobiusCalls(work, variable, xOfT, calls)
	inT, ok := lpCore(lpMobiusImage(work, variable, t, p, q), t, safe)
	if !ok {
		return nil, false
	}
	for key, call := range calls {
		inT = sfbpReplaceSubexpr(inT, key, cloneExprAST(call))
	}
	back := ast.NewDiv(ast.NewSub(ast.NewVar(variable), cloneExprAST(p)), ast.NewSub(ast.NewVar(variable), cloneExprAST(q)))
	return substituteSymbolAST(inT, t, back), true
}
