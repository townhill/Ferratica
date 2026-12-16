package polynomial

import (
	"ferratica/ast"
	"math/big"
	"strings"
)

func isSignLikeName(name string) bool {
	switch strings.ToLower(strings.TrimSpace(name)) {
	case "sgn", "sign":
		return true
	default:
		return false
	}
}

func isSignLikeCall(expr ast.Expr) bool {
	call, ok := expr.(*ast.CallExpr)
	return ok && call != nil && call.Callee != nil && len(call.Args) == 1 && isSignLikeName(call.Callee.Name)
}

func containsSignLikeCall(expr ast.Expr) bool {
	if expr == nil {
		return false
	}
	switch e := expr.(type) {
	case *ast.UnaryExpr:
		if e == nil {
			return false
		}
		return containsSignLikeCall(e.Expr)
	case *ast.BinaryExpr:
		if e == nil {
			return false
		}
		return containsSignLikeCall(e.Left) || containsSignLikeCall(e.Right)
	case *ast.CallExpr:
		if isSignLikeCall(e) {
			return true
		}
		if e == nil {
			return false
		}
		for _, arg := range e.Args {
			if containsSignLikeCall(arg) {
				return true
			}
		}
		return false
	default:
		return false
	}
}

func rewriteSignCallsAST(expr ast.Expr) ast.Expr {
	if expr == nil {
		return nil
	}
	switch e := expr.(type) {
	case *ast.NumberLiteral, *ast.Symbol, *ast.ComplexLiteral:
		return expr
	case *ast.UnaryExpr:
		if e == nil {
			return nil
		}
		return &ast.UnaryExpr{Op: e.Op, Expr: rewriteSignCallsAST(e.Expr)}
	case *ast.BinaryExpr:
		if e == nil {
			return nil
		}
		return &ast.BinaryExpr{
			Op:    e.Op,
			Left:  rewriteSignCallsAST(e.Left),
			Right: rewriteSignCallsAST(e.Right),
		}
	case *ast.CallExpr:
		if e == nil || e.Callee == nil {
			return expr
		}
		args := make([]ast.Expr, len(e.Args))
		for i, arg := range e.Args {
			args[i] = rewriteSignCallsAST(arg)
		}
		if len(args) == 1 && isSignLikeName(e.Callee.Name) {
			return simplifySignLikeASTArg(args[0])
		}
		return &ast.CallExpr{Callee: &ast.Symbol{Name: e.Callee.Name}, Args: args}
	default:
		return expr
	}
}

func simplifySignLikeASTArg(arg ast.Expr) ast.Expr {
	if arg == nil {
		return zeroExprAST()
	}
	if inner, ok := arg.(*ast.CallExpr); ok && inner != nil && inner.Callee != nil && len(inner.Args) == 1 && isSignLikeName(inner.Callee.Name) {
		return simplifySignLikeASTArg(inner.Args[0])
	}
	if unary, ok := arg.(*ast.UnaryExpr); ok && unary != nil && unary.Op == ast.UnaryMinus {
		inner := simplifySignLikeASTArg(unary.Expr)
		if lit, ok := inner.(*ast.NumberLiteral); ok && lit != nil && lit.Value != nil {
			return ast.NewNumberLiteral(new(big.Rat).Neg(lit.Value))
		}
		return rewriteNeutralElements(&ast.UnaryExpr{Op: ast.UnaryMinus, Expr: inner})
	}
	if rewritten, ok := rewriteAssumptionSignArg(arg); ok {
		return rewritten
	}
	cc, err := evalStandaloneComplexSymbolicExpr(arg)
	if err != nil || cc == nil {
		return ast.NewCall("sgn", cloneExprAST(arg))
	}
	cc = collapseStandaloneComplexConstExpr(cc)
	cc = &complexConstExpr{
		Re: collapseStandaloneRealConstantAST(simplifyKnownConstantCallsAST(rewriteNeutralElements(cloneExprAST(cc.Re)))),
		Im: collapseStandaloneRealConstantAST(simplifyKnownConstantCallsAST(rewriteNeutralElements(cloneExprAST(cc.Im)))),
	}
	if isZeroStandaloneComplexExpr(cc.Re) && isZeroStandaloneComplexExpr(cc.Im) {
		return zeroExprAST()
	}
	if isZeroStandaloneComplexExpr(cc.Im) {
		if sign, signErr := realExprSign(cc.Re); signErr == nil {
			return ast.NewNumberLiteral(big.NewRat(int64(sign), 1))
		}
		return ast.NewCall("sgn", cloneExprAST(cc.Re))
	}
	modulus := collapseStandaloneRealConstantAST(simplifyKnownConstantCallsAST(rewriteNeutralElements(complexModulusExpr(cc))))
	return simplifyKnownConstantCallsAST(rewriteNeutralElements(ast.NewDiv(complexExprToAST(cc), modulus)))
}
