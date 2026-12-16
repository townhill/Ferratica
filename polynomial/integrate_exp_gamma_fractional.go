package polynomial

// Fractional powers of one affine base in integrate_exp_gamma.go: F^(c*(a+b*x))*(d+e*x)^(4/3), f^(a+b*(c+d*x)^(1/3)).
//
// With B = c0 + d*x and q the common denominator of the exponents of B, v = B^(1/q) (principal) makes the
// integrand a rational function of v: every B^(r) is v^(r*q) exactly, since (B^(1/q))^j = B^(j/q) for an integer j
// and the principal power. Then g = A + k*v^N and R = sum r_i v^i, and with u = B, dx = du/d, the terms
// r_i u^(i/q) exp(k u^(N/q)) are the theorem of integrate_exp_gamma.go with m = i/q, n = N/q (rational).

import (
	"math/big"
	"strings"

	"ferratica/ast"
)

const egFractionalVar = "vq"

// egFractionalBase finds the single affine base carrying non-integer rational powers, and the lcm of their denominators.
func egFractionalBase(es []ast.Expr, variable string) (base ast.Expr, q int64, ok bool) {
	q = 1
	key := ""
	ok = true
	var walk func(e ast.Expr)
	note := func(b ast.Expr, den int64) {
		if !containsVariable(b, variable) {
			return
		}
		k := strings.TrimSpace(formatExpr(b))
		if key != "" && key != k {
			ok = false
		}
		key, base = k, b
		g := new(big.Int).GCD(nil, nil, big.NewInt(q), big.NewInt(den))
		q = q / g.Int64() * den
	}
	walk = func(e ast.Expr) {
		switch n := e.(type) {
		case *ast.BinaryExpr:
			if n.Op == ast.BinaryPow {
				if lit, isLit := extractSimpleRationalLiteral(n.Right); isLit && lit != nil && !lit.IsInt() && lit.Denom().IsInt64() {
					note(n.Left, lit.Denom().Int64())
				}
			}
			walk(n.Left)
			walk(n.Right)
		case *ast.UnaryExpr:
			walk(n.Expr)
		case *ast.CallExpr:
			if n.Callee != nil && strings.EqualFold(n.Callee.Name, "sqrt") && len(n.Args) == 1 {
				note(n.Args[0], 2)
			}
			for _, a := range n.Args {
				walk(a)
			}
		}
	}
	for _, e := range es {
		walk(e)
	}
	return base, q, ok && key != ""
}

// egSubstituteBase writes e in v = B^(1/q).
func egSubstituteBase(e, base ast.Expr, q int64, c0, d ast.Expr, variable string) ast.Expr {
	bKey := strings.TrimSpace(formatExpr(base))
	v := ast.Expr(ast.NewVar(egFractionalVar))
	var rec func(e ast.Expr) ast.Expr
	rec = func(e ast.Expr) ast.Expr {
		if strings.TrimSpace(formatExpr(e)) == bKey {
			return egPowInt(v, q)
		}
		switch n := e.(type) {
		case *ast.Symbol:
			if n.Name == variable {
				return egDiv(egSub(egPowInt(v, q), c0), d)
			}
		case *ast.UnaryExpr:
			return &ast.UnaryExpr{Op: n.Op, Expr: rec(n.Expr)}
		case *ast.BinaryExpr:
			if n.Op == ast.BinaryPow && strings.TrimSpace(formatExpr(n.Left)) == bKey {
				if lit, ok := extractSimpleRationalLiteral(n.Right); ok && lit != nil {
					p := new(big.Rat).Mul(lit, big.NewRat(q, 1))
					return egPowRat(v, p)
				}
			}
			return &ast.BinaryExpr{Op: n.Op, Left: rec(n.Left), Right: rec(n.Right)}
		case *ast.CallExpr:
			if n.Callee != nil && strings.EqualFold(n.Callee.Name, "sqrt") && len(n.Args) == 1 && strings.TrimSpace(formatExpr(n.Args[0])) == bKey {
				return egPowInt(v, q/2)
			}
			args := make([]ast.Expr, len(n.Args))
			for i, a := range n.Args {
				args[i] = rec(a)
			}
			return &ast.CallExpr{Callee: n.Callee, Args: args}
		}
		return e
	}
	return rec(e)
}

// expGammaFractionalAnswer is expGammaAnswer for an integrand with fractional powers of one affine base.
func expGammaFractionalAnswer(f egFactored, parsed ast.Expr, variable string) (ast.Expr, bool, bool) {
	base, q, ok := egFractionalBase([]ast.Expr{f.r, f.g}, variable)
	if !ok {
		return nil, false, false
	}
	if q > 12 {
		return nil, false, true
	}
	c := newEgCtx(variable, parsed)
	bc, ok := c.polyCoeffs(base)
	if !ok || len(bc) != 2 {
		return nil, false, true
	}
	cv := c.withVariable(egFractionalVar)
	gv := egSubstituteBase(f.g, base, q, bc[0], bc[1], variable)
	rv := egSubstituteBase(f.r, base, q, bc[0], bc[1], variable)
	if containsVariable(gv, variable) || containsVariable(rv, variable) {
		return nil, false, true
	}
	gn, gd, ok := cv.norm(gv)
	if !ok {
		return nil, false, true
	}
	gpc, okA := cv.polyCoeffs(gn)
	gqc, okB := cv.polyCoeffs(gd)
	if !okA || !okB {
		return nil, false, true
	}
	sh, ok := cv.exponentShape(gpc, gqc)
	if !ok || !egIsNum(sh.rho, 0) || sh.n == 1 || sh.n == -1 && q == 1 {
		if !ok || !egIsNum(sh.rho, 0) {
			return nil, false, true
		}
	}
	rn, rd, ok := cv.norm(rv)
	if !ok {
		return nil, false, true
	}
	rnc, okN := cv.polyCoeffs(rn)
	rdc, okD := cv.polyCoeffs(rd)
	if !okN || !okD {
		return nil, false, true
	}
	acc, ok := cv.gammaLaurent(rnc, rdc, sh, base, q, egDiv(egNum(1), bc[1]))
	if !ok {
		return nil, false, true
	}
	expFull := egCall("exp", cloneExprAST(f.g))
	expA := egCall("exp", cv.restore(sh.a))
	total := egAdd(egMul(expFull, egOrZero(acc.elem)), egMul(expA, egOrZero(acc.specialSum(variable))))
	return egMul(egMul(f.c, f.unit), total), true, true
}
