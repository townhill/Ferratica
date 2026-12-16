package polynomial

import (
	"math/big"
	"strings"

	"ferratica/ast"
)

// rewriteChebyshevHypergeometric2F1ToIncompleteBeta rewrites the specific Gauss
// 2F1 family emitted for non-elementary Chebyshev differential binomials into an
// equivalent IncompleteBeta form. This keeps verification and diff support inside
// the existing special-function derivative semantics without requiring generic 2F1
// differentiation.
func rewriteChebyshevHypergeometric2F1ToIncompleteBeta(expr ast.Expr, variable string) ast.Expr {
	if expr == nil {
		return nil
	}

	switch e := expr.(type) {
	case *ast.UnaryExpr:
		if e == nil {
			return nil
		}
		next := &ast.UnaryExpr{Op: e.Op, Expr: rewriteChebyshevHypergeometric2F1ToIncompleteBeta(e.Expr, variable)}
		if rewritten, ok := tryRewriteChebyshev2F1Product(next, variable); ok {
			return rewritten
		}
		return next
	case *ast.BinaryExpr:
		if e == nil {
			return nil
		}
		next := &ast.BinaryExpr{
			Op:    e.Op,
			Left:  rewriteChebyshevHypergeometric2F1ToIncompleteBeta(e.Left, variable),
			Right: rewriteChebyshevHypergeometric2F1ToIncompleteBeta(e.Right, variable),
		}
		if rewritten, ok := tryRewriteChebyshev2F1Product(next, variable); ok {
			return rewritten
		}
		return next
	case *ast.CallExpr:
		if e == nil {
			return nil
		}
		args := make([]ast.Expr, len(e.Args))
		for i, arg := range e.Args {
			args[i] = rewriteChebyshevHypergeometric2F1ToIncompleteBeta(arg, variable)
		}
		next := &ast.CallExpr{Callee: e.Callee, Args: args}
		if rewritten, ok := tryRewriteChebyshev2F1Product(next, variable); ok {
			return rewritten
		}
		return next
	default:
		return expr
	}
}

func tryRewriteChebyshev2F1Product(expr ast.Expr, variable string) (ast.Expr, bool) {
	factors := flattenMulFactors(expr)
	if len(factors) == 0 {
		return nil, false
	}

	constFactors := make([]ast.Expr, 0, len(factors))
	alpha := big.NewRat(0, 1)
	var hypCall *ast.CallExpr

	for _, factor := range factors {
		if isHypergeometric2F1Call(factor) {
			if hypCall != nil {
				return nil, false
			}
			hypCall = factor.(*ast.CallExpr)
			continue
		}
		if exp, ok := matchVarPowerFactor(factor, variable); ok {
			alpha.Add(alpha, exp)
			continue
		}
		if isConstantWrtVar(factor, variable) {
			constFactors = append(constFactors, factor)
			continue
		}
		return nil, false
	}

	if hypCall == nil {
		return nil, false
	}

	s, q, n, k, ok := extractChebyshev2F1Parameters(hypCall, variable)
	if !ok || s.Sign() == 0 || k.Sign() == 0 {
		return nil, false
	}

	expectedAlpha := new(big.Rat).Mul(new(big.Rat).Set(n), s)
	if alpha.Cmp(expectedAlpha) != 0 {
		return nil, false
	}

	uNumerator := constTimesVarPowerExpr(new(big.Rat).Set(k), variable, n)
	if uNumerator == nil {
		return nil, false
	}
	uExpr := ast.NewDiv(
		uNumerator,
		ast.NewAdd(ast.NewNumberLiteral(big.NewRat(1, 1)), uNumerator),
	)

	scaleFactors := make([]ast.Expr, 0, len(constFactors)+1)
	scaleFactors = append(scaleFactors, constFactors...)
	scaleFactors = append(scaleFactors, ast.NewNumberLiteral(new(big.Rat).Set(s)))
	scaleExpr := ast.NewDiv(
		buildMulFromFactors(scaleFactors),
		rationalPowerExpr(ast.NewNumberLiteral(new(big.Rat).Set(k)), s),
	)

	betaParam := new(big.Rat).Sub(new(big.Rat).Set(q), s)
	incompleteBeta := ast.NewCall(
		"IncompleteBeta",
		ast.NewNumberLiteral(new(big.Rat).Set(s)),
		ast.NewNumberLiteral(betaParam),
		uExpr,
	)

	return simplifyOutputAST(buildMulFromFactors([]ast.Expr{scaleExpr, incompleteBeta}), variable), true
}

func isHypergeometric2F1Call(expr ast.Expr) bool {
	call, ok := expr.(*ast.CallExpr)
	if !ok || call == nil || call.Callee == nil || len(call.Args) != 4 {
		return false
	}
	name := strings.ToLower(strings.TrimSpace(call.Callee.Name))
	return name == "hypergeometric2f1" || name == "hyp2f1"
}

func extractChebyshev2F1Parameters(call *ast.CallExpr, variable string) (s, q, n, k *big.Rat, ok bool) {
	if call == nil || len(call.Args) != 4 {
		return nil, nil, nil, nil, false
	}

	a, okA := evalNumericRationalConstant(call.Args[0])
	b, okB := evalNumericRationalConstant(call.Args[1])
	c, okC := evalNumericRationalConstant(call.Args[2])
	if !okA || !okB || !okC {
		return nil, nil, nil, nil, false
	}

	one := big.NewRat(1, 1)
	switch {
	case c.Cmp(new(big.Rat).Add(new(big.Rat).Set(a), one)) == 0:
		s = new(big.Rat).Set(a)
		q = new(big.Rat).Set(b)
	case c.Cmp(new(big.Rat).Add(new(big.Rat).Set(b), one)) == 0:
		s = new(big.Rat).Set(b)
		q = new(big.Rat).Set(a)
	default:
		return nil, nil, nil, nil, false
	}

	k, n, ok = matchSignedChebyshev2F1Arg(call.Args[3], variable)
	if !ok {
		return nil, nil, nil, nil, false
	}
	return s, q, n, k, true
}

func matchSignedChebyshev2F1Arg(expr ast.Expr, variable string) (coeff, exp *big.Rat, ok bool) {
	if expr == nil {
		return nil, nil, false
	}
	if unary, ok := expr.(*ast.UnaryExpr); ok && unary != nil && unary.Op == ast.UnaryMinus {
		isVar, c, e, ok := matchConstTimesVarPowerTerm(unary.Expr, variable)
		if !ok || !isVar || c == nil || c.Sign() == 0 {
			return nil, nil, false
		}
		return c, e, true
	}
	isVar, c, e, ok := matchConstTimesVarPowerTerm(expr, variable)
	if !ok || !isVar || c == nil || c.Sign() == 0 {
		return nil, nil, false
	}
	return new(big.Rat).Neg(c), e, true
}
