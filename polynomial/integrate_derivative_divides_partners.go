package polynomial

// Pythagorean partners and exponential multiples for the derivative-divides substitution
// (Ferratica-b20d2; RUBI Bondarenko lines 26-28).
//
//	cosh(x)*log(1+cosh(x)^2)^2,   cosh(x)*log(cosh(x)^2+sinh(x))^2,   log(1+exp(x))/(1+exp(2*x)).
//
// The route of integrate_derivative_divides.go needs f = h(g)*g' with every x removed by an exact
// identity of values. Three more identities, each true wherever both sides are defined:
//
//	g = sinh(t):  cosh(t)^(2k) = (1 + g^2)^k        (NIST Handbook 4.35.11, cosh^2 - sinh^2 = 1)
//	g = cosh(t):  sinh(t)^(2k) = (g^2 - 1)^k        (the same identity)
//	g = sin(t):   cos(t)^(2k)  = (1 - g^2)^k        (NIST Handbook 4.21.12, sin^2 + cos^2 = 1)
//	g = cos(t):   sin(t)^(2k)  = (1 - g^2)^k        (the same identity)
//	g = exp(t):   exp(m*t)     = g^m, m an integer  (NIST Handbook 4.2.32, exp(a)^m = exp(m*a) for integer m)
//
// Only EVEN powers of the partner are rewritten (an odd power would need a square root and a branch),
// and only integer multiples of the exponent. Because g itself need not occur in the integrand
// (cosh(x)*log(1+cosh(x)^2)^2 has no sinh), the partner of every sin/cos/sinh/cosh call is offered as
// a candidate after the integrand's own subexpressions, so no earlier candidate is displaced.

import (
	"math/big"
	"strings"

	"ferratica/ast"
)

// ddPartnerMaxMultiple bounds the integer m of exp(m*t) = g^m that is recognized.
const ddPartnerMaxMultiple = 12

// ddPartnerName maps a call name to its Pythagorean partner, or "".
func ddPartnerName(name string) string {
	switch strings.ToLower(name) {
	case "sin":
		return "cos"
	case "cos":
		return "sin"
	case "sinh":
		return "cosh"
	case "cosh":
		return "sinh"
	}
	return ""
}

// ddPartnerCandidates lists, for every sin/cos/sinh/cosh call of e that depends on the variable, the
// partner call of the same argument when it is not already one of the listed candidates.
func ddPartnerCandidates(e ast.Expr, variable string, have []ast.Expr) []ast.Expr {
	seen := map[string]bool{}
	for _, h := range have {
		seen[strings.TrimSpace(formatExpr(h))] = true
	}
	var out []ast.Expr
	var walk func(x ast.Expr)
	walk = func(x ast.Expr) {
		switch n := x.(type) {
		case *ast.CallExpr:
			if n.Callee != nil && len(n.Args) == 1 && containsVariable(n.Args[0], variable) {
				if p := ddPartnerName(n.Callee.Name); p != "" {
					cand := ast.NewCall(p, cloneExprAST(n.Args[0]))
					if key := strings.TrimSpace(formatExpr(cand)); !seen[key] {
						seen[key] = true
						out = append(out, cand)
					}
				}
			}
			for _, a := range n.Args {
				walk(a)
			}
		case *ast.BinaryExpr:
			walk(n.Left)
			walk(n.Right)
		case *ast.UnaryExpr:
			walk(n.Expr)
		}
	}
	walk(e)
	return out
}

// ddPartnerSquare returns the polynomial in u that equals base^2 when base is the Pythagorean partner
// of g with the same argument: 1+u^2, u^2-1 or 1-u^2.
func ddPartnerSquare(base, g ast.Expr, u ast.Expr, variable string) (ast.Expr, bool) {
	bc, ok1 := base.(*ast.CallExpr)
	gc, ok2 := g.(*ast.CallExpr)
	if !ok1 || !ok2 || bc.Callee == nil || gc.Callee == nil || len(bc.Args) != 1 || len(gc.Args) != 1 {
		return nil, false
	}
	gName := strings.ToLower(gc.Callee.Name)
	if ddPartnerName(gName) != strings.ToLower(bc.Callee.Name) || !containsVariable(bc.Args[0], variable) {
		return nil, false
	}
	a, b := strings.TrimSpace(formatExpr(bc.Args[0])), strings.TrimSpace(formatExpr(gc.Args[0]))
	if a != b && !ddSameExpr(a, b, variable) {
		return nil, false
	}
	one := ast.NewNumberLiteral(big.NewRat(1, 1))
	uSq := ast.NewPower(cloneExprAST(u), ast.NewNumberLiteral(big.NewRat(2, 1)))
	switch gName {
	case "sinh":
		return ast.NewAdd(one, uSq), true
	case "cosh":
		return ast.NewSub(uSq, one), true
	default: // sin, cos
		return ast.NewSub(one, uSq), true
	}
}

// ddExpMultiple returns m with arg = m*theta for g = exp(theta), m an integer with 2 <= |m| <=
// ddPartnerMaxMultiple or m = -1, decided by the exact zero test of ddSameExpr.
func ddExpMultiple(arg, g ast.Expr, variable string) (int64, bool) {
	gc, ok := g.(*ast.CallExpr)
	if !ok || gc.Callee == nil || !strings.EqualFold(gc.Callee.Name, "exp") || len(gc.Args) != 1 {
		return 0, false
	}
	if !containsVariable(arg, variable) {
		return 0, false
	}
	argText := strings.TrimSpace(formatExpr(arg))
	for m := int64(-ddPartnerMaxMultiple); m <= ddPartnerMaxMultiple; m++ {
		if m == 0 || m == 1 {
			continue
		}
		multiple := strings.TrimSpace(formatExpr(ast.NewMul(ast.NewNumberLiteral(big.NewRat(m, 1)), cloneExprAST(gc.Args[0]))))
		if ddClearlyDistinct(argText, multiple, variable) {
			continue
		}
		if ddSameExpr(argText, multiple, variable) {
			return m, true
		}
	}
	return 0, false
}

// ddRewritePartners applies the identities of the file comment everywhere inside e (after g itself
// has been replaced by u): even powers of the partner call, and exp of an integer multiple.
func ddRewritePartners(e, g, u ast.Expr, variable string) ast.Expr {
	switch n := e.(type) {
	case *ast.CallExpr:
		if n.Callee != nil && strings.EqualFold(n.Callee.Name, "exp") && len(n.Args) == 1 {
			if m, ok := ddExpMultiple(n.Args[0], g, variable); ok {
				return ast.NewPower(cloneExprAST(u), ast.NewNumberLiteral(big.NewRat(m, 1)))
			}
		}
		args := make([]ast.Expr, len(n.Args))
		for i, a := range n.Args {
			args[i] = ddRewritePartners(a, g, u, variable)
		}
		return &ast.CallExpr{Callee: n.Callee, Args: args}
	case *ast.BinaryExpr:
		if n.Op == ast.BinaryPow {
			if lit, ok := extractSimpleRationalLiteral(n.Right); ok && lit != nil && lit.IsInt() && lit.Num().IsInt64() {
				if k := lit.Num().Int64(); k != 0 && k%2 == 0 {
					if sq, ok := ddPartnerSquare(n.Left, g, u, variable); ok {
						return ddPowerOf(sq, k/2)
					}
				}
			}
		}
		return &ast.BinaryExpr{Op: n.Op, Left: ddRewritePartners(n.Left, g, u, variable), Right: ddRewritePartners(n.Right, g, u, variable)}
	case *ast.UnaryExpr:
		return &ast.UnaryExpr{Op: n.Op, Expr: ddRewritePartners(n.Expr, g, u, variable)}
	}
	return cloneExprAST(e)
}

// ddIsPartnerSquare reports whether ddPartnerSquare applies.
func ddIsPartnerSquare(base, g, u ast.Expr, variable string) bool {
	_, ok := ddPartnerSquare(base, g, u, variable)
	return ok
}

// ddPowerOf returns base^k (base itself for k = 1).
func ddPowerOf(base ast.Expr, k int64) ast.Expr {
	if k == 1 {
		return base
	}
	return ast.NewPower(base, ast.NewNumberLiteral(big.NewRat(k, 1)))
}
