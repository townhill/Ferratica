package polynomial

import (
	"math/big"
	"strings"

	"ferratica/ast"
)

// rewriteNestedSqrtChainToPower rewrites nested radicals of the form sqrt(sqrt(...sqrt(x)...))
// into a single rational power x^(1/2^n).
//
// This is intentionally conservative: it only triggers when the final radicand is exactly
// the integration variable, and the nesting is purely consecutive sqrt calls.
func rewriteNestedSqrtChainToPower(expr ast.Expr, variable string) ast.Expr {
	if expr == nil || variable == "" {
		return expr
	}

	switch e := expr.(type) {
	case *ast.CallExpr:
		if e == nil || e.Callee == nil || len(e.Args) != 1 {
			return expr
		}
		fn := strings.ToLower(e.Callee.Name)
		if fn != "sqrt" {
			// Recurse into arguments for other calls.
			args := make([]ast.Expr, len(e.Args))
			for i, a := range e.Args {
				args[i] = rewriteNestedSqrtChainToPower(a, variable)
			}
			return &ast.CallExpr{Callee: e.Callee, Args: args}
		}

		// Count consecutive sqrt nesting.
		depth := 0
		cur := expr
		for depth < 12 { // safety cap
			c, ok := cur.(*ast.CallExpr)
			if !ok || c == nil || c.Callee == nil || strings.ToLower(c.Callee.Name) != "sqrt" || len(c.Args) != 1 {
				break
			}
			depth++
			cur = c.Args[0]
		}

		// Only rewrite when depth>=2 and the final argument is exactly the base variable.
		if depth >= 2 {
			if s, ok := cur.(*ast.Symbol); ok && s != nil && s.Name == variable {
				den := new(big.Int).Lsh(big.NewInt(1), uint(depth))
				exp := big.NewRat(1, 1)
				exp = exp.Quo(exp, new(big.Rat).SetInt(den))
				return ast.NewPower(ast.NewVariable(variable), ast.NewNumberLiteral(exp))
			}
		}

		// Otherwise, recurse normally.
		return &ast.CallExpr{Callee: e.Callee, Args: []ast.Expr{rewriteNestedSqrtChainToPower(e.Args[0], variable)}}

	case *ast.BinaryExpr:
		if e == nil {
			return expr
		}
		return &ast.BinaryExpr{
			Op:    e.Op,
			Left:  rewriteNestedSqrtChainToPower(e.Left, variable),
			Right: rewriteNestedSqrtChainToPower(e.Right, variable),
		}
	case *ast.UnaryExpr:
		if e == nil {
			return expr
		}
		return &ast.UnaryExpr{Op: e.Op, Expr: rewriteNestedSqrtChainToPower(e.Expr, variable)}
	default:
		return expr
	}
}
