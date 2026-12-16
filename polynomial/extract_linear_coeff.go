package polynomial

import (
	"ferratica/ast"
	"math/big"
)

// extractLinearCoeff extracts coefficient a from expression a*x or just x (a=1)
func extractLinearCoeff(expr ast.Expr, variable string) (*big.Rat, bool) {
	switch e := expr.(type) {
	case *ast.Symbol:
		if e.Name == variable {
			return big.NewRat(1, 1), true
		}
		return nil, false

	case *ast.BinaryExpr:
		if e.Op == ast.BinaryMul {
			// Try: number * x
			if lit, ok := e.Left.(*ast.NumberLiteral); ok {
				if sym, ok := e.Right.(*ast.Symbol); ok && sym.Name == variable {
					return lit.Value, true
				}
			}
			// Try: x * number
			if lit, ok := e.Right.(*ast.NumberLiteral); ok {
				if sym, ok := e.Left.(*ast.Symbol); ok && sym.Name == variable {
					return lit.Value, true
				}
			}
		}
		return nil, false

	case *ast.UnaryExpr:
		if e.Op == ast.UnaryMinus {
			if c, ok := extractLinearCoeff(e.Expr, variable); ok {
				return new(big.Rat).Neg(c), true
			}
		}
		return nil, false

	default:
		return nil, false
	}
}
