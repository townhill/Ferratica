package polynomial

import (
	"ferratica/ast"
	"strings"
)

func isAbsLikeName(name string) bool {
	switch strings.ToLower(strings.TrimSpace(name)) {
	case "abs", "modulus":
		return true
	default:
		return false
	}
}

func isAbsLikeCall(expr ast.Expr) bool {
	call, ok := expr.(*ast.CallExpr)
	return ok && call != nil && call.Callee != nil && len(call.Args) == 1 && isAbsLikeName(call.Callee.Name)
}

func containsAbsLikeCall(expr ast.Expr) bool {
	if expr == nil {
		return false
	}
	switch e := expr.(type) {
	case *ast.UnaryExpr:
		if e == nil {
			return false
		}
		return containsAbsLikeCall(e.Expr)
	case *ast.BinaryExpr:
		if e == nil {
			return false
		}
		return containsAbsLikeCall(e.Left) || containsAbsLikeCall(e.Right)
	case *ast.CallExpr:
		if isAbsLikeCall(e) {
			return true
		}
		if e == nil {
			return false
		}
		for _, arg := range e.Args {
			if containsAbsLikeCall(arg) {
				return true
			}
		}
		return false
	default:
		return false
	}
}

func rewriteAbsCallsAST(expr ast.Expr) ast.Expr {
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
		return &ast.UnaryExpr{Op: e.Op, Expr: rewriteAbsCallsAST(e.Expr)}
	case *ast.BinaryExpr:
		if e == nil {
			return nil
		}
		return &ast.BinaryExpr{
			Op:    e.Op,
			Left:  rewriteAbsCallsAST(e.Left),
			Right: rewriteAbsCallsAST(e.Right),
		}
	case *ast.CallExpr:
		if e == nil || e.Callee == nil {
			return expr
		}
		args := make([]ast.Expr, len(e.Args))
		for i, arg := range e.Args {
			args[i] = rewriteAbsCallsAST(arg)
		}
		if len(args) == 1 && isAbsLikeName(e.Callee.Name) {
			return simplifyAbsLikeASTArg(args[0])
		}
		return &ast.CallExpr{Callee: &ast.Symbol{Name: e.Callee.Name}, Args: args}
	default:
		return expr
	}
}

func simplifyAbsLikeASTArg(arg ast.Expr) ast.Expr {
	if arg == nil {
		return zeroExprAST()
	}
	if inner, ok := arg.(*ast.CallExpr); ok && inner != nil && inner.Callee != nil && len(inner.Args) == 1 && isAbsLikeName(inner.Callee.Name) {
		return simplifyAbsLikeASTArg(inner.Args[0])
	}
	if unary, ok := arg.(*ast.UnaryExpr); ok && unary != nil && unary.Op == ast.UnaryMinus {
		return simplifyAbsLikeASTArg(unary.Expr)
	}
	if rewritten, ok := rewriteAssumptionAbsArg(arg); ok {
		return rewritten
	}
	cc, err := evalStandaloneComplexSymbolicExpr(arg)
	if err != nil || cc == nil {
		return ast.NewCall("abs", cloneExprAST(arg))
	}
	cc = collapseStandaloneComplexConstExpr(cc)
	cc = &complexConstExpr{
		Re: collapseStandaloneRealConstantAST(simplifyKnownConstantCallsAST(rewriteNeutralElements(cloneExprAST(cc.Re)))),
		Im: collapseStandaloneRealConstantAST(simplifyKnownConstantCallsAST(rewriteNeutralElements(cloneExprAST(cc.Im)))),
	}
	if isZeroStandaloneComplexExpr(cc.Im) {
		if sign, signErr := realExprSign(cc.Re); signErr == nil {
			switch {
			case sign > 0:
				return cloneExprAST(cc.Re)
			case sign < 0:
				return &ast.UnaryExpr{Op: ast.UnaryMinus, Expr: cloneExprAST(cc.Re)}
			default:
				return zeroExprAST()
			}
		}
		return ast.NewCall("abs", cloneExprAST(cc.Re))
	}
	return complexModulusExpr(cc)
}
