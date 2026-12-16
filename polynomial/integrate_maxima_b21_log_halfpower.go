package polynomial

// Half-integer powers as powers of the square-root call (RUBI batch 21, Maxima 3.1: (d+e*x^2)^(3/2)*(a+b*log(c*x^n))).
//
// For any complex Q and integer k, with the principal power Q^p = exp(p*Log Q) (NIST Handbook 4.2.2) and
// sqrt(Q) = Q^(1/2) = exp(Log(Q)/2):
//
//	Q^(k/2) = exp((k/2)*Log Q) = (exp(Log(Q)/2))^k = sqrt(Q)^k,
//
// an identity of values with no unit. The logarithm-radical Euler chart (integrate_log_radical_chart.go) reads
// the radical only as a sqrt CALL, so it never saw (d+e*x^2)^(3/2); this normalisation lets it.

import (
	"math/big"

	"ferratica/ast"
)

// lqrHalfPowersToSqrt rewrites every Q^(k/2) (k odd, Q depending on the variable, Q not already a sqrt call)
// as sqrt(Q)^k.
func lqrHalfPowersToSqrt(e ast.Expr, variable string) ast.Expr {
	switch n := e.(type) {
	case *ast.BinaryExpr:
		left, right := lqrHalfPowersToSqrt(n.Left, variable), lqrHalfPowersToSqrt(n.Right, variable)
		if n.Op == ast.BinaryPow && containsVariable(left, variable) {
			if q, ok := epLitRat(right); ok && !q.IsInt() && q.Denom().Cmp(big.NewInt(2)) == 0 && q.Num().IsInt64() {
				root := ast.NewCall("sqrt", cloneExprAST(left))
				k := new(big.Rat).SetInt(q.Num())
				if k.Cmp(big.NewRat(1, 1)) == 0 {
					return root
				}
				return ast.NewPower(root, ast.NewNumberLiteral(k))
			}
		}
		return &ast.BinaryExpr{Op: n.Op, Left: left, Right: right}
	case *ast.UnaryExpr:
		return &ast.UnaryExpr{Op: n.Op, Expr: lqrHalfPowersToSqrt(n.Expr, variable)}
	case *ast.CallExpr:
		args := make([]ast.Expr, len(n.Args))
		for i, a := range n.Args {
			args[i] = lqrHalfPowersToSqrt(a, variable)
		}
		return &ast.CallExpr{Callee: n.Callee, Args: args}
	}
	return e
}

// lqrPairLinearRadicals reassociates every product chain so that two sqrt calls of linear forms stand as one
// adjacent pair Mul(sqrt(L1), sqrt(L2)), the shape lqrProductRadical reads. Reordering the factors of a product
// is an identity; nothing else changes.
func lqrPairLinearRadicals(e ast.Expr, variable string) ast.Expr {
	switch n := e.(type) {
	case *ast.BinaryExpr:
		left, right := lqrPairLinearRadicals(n.Left, variable), lqrPairLinearRadicals(n.Right, variable)
		out := &ast.BinaryExpr{Op: n.Op, Left: left, Right: right}
		if n.Op != ast.BinaryMul {
			return out
		}
		var factors []ast.Expr
		var flat func(ast.Expr)
		flat = func(x ast.Expr) {
			if b, ok := x.(*ast.BinaryExpr); ok && b.Op == ast.BinaryMul {
				flat(b.Left)
				flat(b.Right)
				return
			}
			factors = append(factors, x)
		}
		flat(out)
		var roots, rest []ast.Expr
		for _, f := range factors {
			if c, ok := lqrIsSqrtCall(f); ok && containsVariable(c, variable) && len(roots) < 2 {
				roots = append(roots, f)
			} else {
				rest = append(rest, f)
			}
		}
		if len(roots) != 2 || len(rest) == 0 {
			return out
		}
		prod := rest[0]
		for _, f := range rest[1:] {
			prod = ast.NewMul(prod, f)
		}
		return ast.NewMul(prod, ast.NewMul(roots[0], roots[1]))
	case *ast.UnaryExpr:
		return &ast.UnaryExpr{Op: n.Op, Expr: lqrPairLinearRadicals(n.Expr, variable)}
	case *ast.CallExpr:
		args := make([]ast.Expr, len(n.Args))
		for i, a := range n.Args {
			args[i] = lqrPairLinearRadicals(a, variable)
		}
		return &ast.CallExpr{Callee: n.Callee, Args: args}
	}
	return e
}
