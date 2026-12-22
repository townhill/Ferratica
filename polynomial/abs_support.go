package polynomial

import (
	"ferratica/ast"
	"math/big"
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

// absOfRadicalsAsRadicalsOfAbs writes |v^q| as |v|^q for a rational q (so |sqrt(v)| as |v|^(1/2)),
// through products and quotients. It is exact on principal branches: |exp(q*Log v)| = exp(q*ln|v|).
// The derivative rule D|u| = u*u'/|u| needs a real u, and sqrt(x) is imaginary for x < 0, where the
// rule had the wrong sign (Ferratica-rfhiq).
func absOfRadicalsAsRadicalsOfAbs(expr ast.Expr) ast.Expr {
	if !containsAbsLikeCall(expr) {
		return expr
	}
	return mapExprAST(expr, func(n ast.Expr) ast.Expr {
		if !isAbsLikeCall(n) {
			return n
		}
		if moved, ok := absThroughRadicals(n.(*ast.CallExpr).Args[0]); ok {
			return moved
		}
		return n
	})
}

// absThroughRadicals returns |arg| with the absolute value under every radical factor; ok is false
// when arg has no radical factor.
func absThroughRadicals(arg ast.Expr) (out ast.Expr, ok bool) {
	abs := func(e ast.Expr) (ast.Expr, bool) {
		if moved, ok := absThroughRadicals(e); ok {
			return moved, true
		}
		return ast.NewCall("abs", e), false
	}
	switch n := arg.(type) {
	case *ast.UnaryExpr:
		return absThroughRadicals(n.Expr)
	case *ast.CallExpr:
		if n.Callee != nil && len(n.Args) == 1 && strings.EqualFold(n.Callee.Name, "sqrt") {
			inner, _ := abs(n.Args[0])
			return ast.NewPower(inner, ast.NewNumberLiteral(big.NewRat(1, 2))), true
		}
	case *ast.BinaryExpr:
		switch n.Op {
		case ast.BinaryMul, ast.BinaryDiv:
			left, okLeft := abs(n.Left)
			right, okRight := abs(n.Right)
			return &ast.BinaryExpr{Op: n.Op, Left: left, Right: right}, okLeft || okRight
		case ast.BinaryPow:
			exponent, rational := evalNumericRat(n.Right)
			if !rational || exponent == nil {
				return nil, false
			}
			base, okBase := abs(n.Left)
			return ast.NewPower(base, n.Right), okBase || !exponent.IsInt()
		}
	}
	return nil, false
}
