package polynomial

import (
	"ferratica/ast"
	"math/big"
	"strings"
)

func rewriteQuadraticSurdDenestingAST(expr ast.Expr) ast.Expr {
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
		return &ast.UnaryExpr{Op: e.Op, Expr: rewriteQuadraticSurdDenestingAST(e.Expr)}
	case *ast.BinaryExpr:
		if e == nil {
			return nil
		}
		return &ast.BinaryExpr{
			Op:    e.Op,
			Left:  rewriteQuadraticSurdDenestingAST(e.Left),
			Right: rewriteQuadraticSurdDenestingAST(e.Right),
		}
	case *ast.CallExpr:
		if e == nil || e.Callee == nil {
			return expr
		}
		args := make([]ast.Expr, len(e.Args))
		for i, arg := range e.Args {
			args[i] = rewriteQuadraticSurdDenestingAST(arg)
		}
		if len(args) == 1 && strings.EqualFold(strings.TrimSpace(e.Callee.Name), "sqrt") {
			if denested, ok := denestQuadraticSurdArg(args[0]); ok {
				return rewriteNeutralElements(simplifyKnownConstantCallsAST(denested))
			}
		}
		return ast.NewCall(e.Callee.Name, args...)
	default:
		return expr
	}
}

func denestQuadraticSurdArg(arg ast.Expr) (ast.Expr, bool) {
	bin, ok := arg.(*ast.BinaryExpr)
	if !ok || bin == nil {
		return nil, false
	}
	a, coeff, b, ok := splitRationalAndScaledSqrt(bin)
	if !ok || a == nil || coeff == nil || b == nil || coeff.Sign() == 0 {
		return nil, false
	}
	coeff2b := new(big.Rat).Mul(new(big.Rat).Mul(coeff, coeff), b)
	c2 := new(big.Rat).Sub(new(big.Rat).Mul(a, a), coeff2b)
	if c2.Sign() < 0 {
		return nil, false
	}
	c, ok := sqrtRational(c2)
	if !ok {
		return nil, false
	}
	two := big.NewRat(2, 1)
	p2 := new(big.Rat).Quo(new(big.Rat).Add(a, c), two)
	q2 := new(big.Rat).Quo(new(big.Rat).Sub(a, c), two)
	if p2.Sign() < 0 || q2.Sign() < 0 {
		return nil, false
	}
	p := ast.NewCall("sqrt", ast.NewNumberLiteral(p2))
	q := ast.NewCall("sqrt", ast.NewNumberLiteral(q2))
	if coeff.Sign() > 0 {
		return ast.NewAdd(p, q), true
	}
	return ast.NewSub(p, q), true
}

func splitRationalAndScaledSqrt(bin *ast.BinaryExpr) (a, coeff, radicand *big.Rat, ok bool) {
	if bin == nil {
		return nil, nil, nil, false
	}
	switch bin.Op {
	case ast.BinaryAdd:
		if a, ok := asRatDefinite(bin.Left); ok {
			if coeff, radicand, ok := scaledSqrtRational(bin.Right); ok && radicand.Sign() > 0 {
				return a, coeff, radicand, true
			}
		}
		if a, ok := asRatDefinite(bin.Right); ok {
			if coeff, radicand, ok := scaledSqrtRational(bin.Left); ok && radicand.Sign() > 0 {
				return a, coeff, radicand, true
			}
		}
	case ast.BinarySub:
		if a, ok := asRatDefinite(bin.Left); ok {
			if coeff, radicand, ok := scaledSqrtRational(bin.Right); ok && radicand.Sign() > 0 {
				return a, new(big.Rat).Neg(coeff), radicand, true
			}
		}
		if a, ok := asRatDefinite(bin.Right); ok {
			if coeff, radicand, ok := scaledSqrtRational(bin.Left); ok && radicand.Sign() > 0 {
				return new(big.Rat).Neg(a), coeff, radicand, true
			}
		}
	}
	return nil, nil, nil, false
}

func scaledSqrtRational(expr ast.Expr) (coeff, radicand *big.Rat, ok bool) {
	if r, ok := sqrtRationalRadicand(expr); ok {
		return big.NewRat(1, 1), r, true
	}
	if u, ok := expr.(*ast.UnaryExpr); ok && u != nil && u.Op == ast.UnaryMinus {
		coeff, radicand, ok := scaledSqrtRational(u.Expr)
		if !ok {
			return nil, nil, false
		}
		return new(big.Rat).Neg(coeff), radicand, true
	}
	if bin, ok := expr.(*ast.BinaryExpr); ok && bin != nil && bin.Op == ast.BinaryMul {
		if c, ok := asRatDefinite(bin.Left); ok {
			if r, ok := sqrtRationalRadicand(bin.Right); ok {
				return c, r, true
			}
		}
		if c, ok := asRatDefinite(bin.Right); ok {
			if r, ok := sqrtRationalRadicand(bin.Left); ok {
				return c, r, true
			}
		}
	}
	return nil, nil, false
}

func sqrtRationalRadicand(expr ast.Expr) (*big.Rat, bool) {
	call, ok := expr.(*ast.CallExpr)
	if !ok || call == nil || call.Callee == nil || len(call.Args) != 1 || !strings.EqualFold(strings.TrimSpace(call.Callee.Name), "sqrt") {
		return nil, false
	}
	r, ok := asRatDefinite(call.Args[0])
	return r, ok
}
