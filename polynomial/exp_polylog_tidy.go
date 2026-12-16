package polynomial

// Display-only tidying of the answers of integrate_exp_polylog.go. Every rewrite is an identity of
// values (1*x = x, x^1 = x, a - (-b) = a + b, the sign of a product pulled to the front); the route
// certifies the string it RETURNS, after tidying, against the original integrand.

import (
	"math/big"

	"ferratica/ast"
)

func epIsLiteral(e ast.Expr, v int64) bool {
	n, ok := e.(*ast.NumberLiteral)
	return ok && n.Value.IsInt() && n.Value.Num().IsInt64() && n.Value.Num().Int64() == v
}

// epSplitSign returns whether e carries an overall minus sign and the expression without it.
func epSplitSign(e ast.Expr) (bool, ast.Expr) {
	switch n := e.(type) {
	case *ast.NumberLiteral:
		if n.Value.Sign() < 0 {
			return true, ast.NewNumberLiteral(new(big.Rat).Neg(n.Value))
		}
	case *ast.UnaryExpr:
		if n.Op == ast.UnaryMinus {
			s, inner := epSplitSign(n.Expr)
			return !s, inner
		}
	case *ast.BinaryExpr:
		switch n.Op {
		case ast.BinaryMul:
			sl, l := epSplitSign(n.Left)
			sr, r := epSplitSign(n.Right)
			if sl || sr {
				return sl != sr, epMulClean(l, r)
			}
		case ast.BinaryDiv:
			sl, l := epSplitSign(n.Left)
			sr, r := epSplitSign(n.Right)
			if sl || sr {
				return sl != sr, &ast.BinaryExpr{Op: ast.BinaryDiv, Left: l, Right: r}
			}
		}
	}
	return false, e
}

func epMulClean(l, r ast.Expr) ast.Expr {
	if epIsLiteral(l, 1) {
		return r
	}
	if epIsLiteral(r, 1) {
		return l
	}
	return &ast.BinaryExpr{Op: ast.BinaryMul, Left: l, Right: r}
}

func epNegate(e ast.Expr) ast.Expr { return &ast.UnaryExpr{Op: ast.UnaryMinus, Expr: e} }

// epTidyAST rewrites bottom-up.
func epTidyAST(e ast.Expr) ast.Expr {
	switch n := e.(type) {
	case *ast.CallExpr:
		args := make([]ast.Expr, len(n.Args))
		for i, a := range n.Args {
			args[i] = epTidyAST(a)
		}
		return &ast.CallExpr{Callee: n.Callee, Args: args}
	case *ast.UnaryExpr:
		in := epTidyAST(n.Expr)
		if n.Op == ast.UnaryMinus {
			s, core := epSplitSign(in)
			if s {
				return core
			}
			return epNegate(core)
		}
		return in
	case *ast.BinaryExpr:
		l, r := epTidyAST(n.Left), epTidyAST(n.Right)
		switch n.Op {
		case ast.BinaryMul:
			s, core := epSplitSign(epMulClean(l, r))
			if s {
				return epNegate(core)
			}
			return core
		case ast.BinaryDiv:
			if epIsLiteral(r, 1) {
				return l
			}
			s, core := epSplitSign(&ast.BinaryExpr{Op: ast.BinaryDiv, Left: l, Right: r})
			if s {
				return epNegate(core)
			}
			return core
		case ast.BinaryPow:
			if epIsLiteral(r, 1) {
				return l
			}
		case ast.BinaryAdd, ast.BinarySub:
			sr, rc := epSplitSign(r)
			plus := (n.Op == ast.BinaryAdd) != sr
			if plus {
				return ast.NewAdd(l, rc)
			}
			return ast.NewSub(l, rc)
		}
		return &ast.BinaryExpr{Op: n.Op, Left: l, Right: r}
	}
	return e
}
