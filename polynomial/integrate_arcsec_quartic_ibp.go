package polynomial

import (
	"math/big"

	"ferratica/ast"
)

// tryIntegrateArcsecQuarticRootIBP handles the theorem-backed family
//
//	c*x^3*arcsec(x)/sqrt(x^4-1)
//
// (also accepting asec as an input alias). With w=arcsec(x) and dv=x^3/sqrt(x^4-1) dx, integration by
// parts gives (1/2)*sqrt(x^4-1)*arcsec(x) - (1/2)*integral sqrt(x^4-1)*D(arcsec(x)) dx.
//
// D arcsec(x) = 1/(x^2*sqrt(1-1/x^2)) on the principal branch for every x (NIST Handbook 4.23.8 with
// 4.24.7-4.24.8). The form 1/(x*sqrt(x^2-1)) of DLMF 4.24.11 holds only for x > 1, and the primitive
// built on it, (1/2)*sqrt(x^4-1)*arcsec(x) - (1/2)*sqrt(x^2+1) - (1/4)*log((sqrt(x^2+1)-1)/(sqrt(x^2+1)+1)),
// was wrong for x < -1 (relative error 0.26 at x = -2 + 0.1i; Ferratica-egnyy). With
// sigma = sqrt(x^4-1)/(x*sqrt(1-1/x^2)*sqrt(x^2+1)), sigma^2 = 1, so sigma is locally constant
// (Corless-Jeffrey 1996, Thm 5), and sqrt(x^4-1)*D(arcsec(x)) = sigma*sqrt(x^2+1)/x. The residual
// integral sqrt(x^2+1)/x is the standard Euler-substitution primitive s + (1/2)*log((s-1)/(s+1)),
// s = sqrt(x^2+1). It is written through T = sigma*s = sqrt(x^4-1)/(x*sqrt(1-1/x^2)), T^2 = x^2+1, since
// sigma*log((s-1)/(s+1)) = log((T-1)/(T+1)) up to a locally constant i*pi*k: then only the independent
// radicals sqrt(x^4-1) and sqrt(1-1/x^2) (the one D arcsec uses) occur, so exact verification needs no
// branch components and no display rewrite merges dependent radicals. The primitive is
//
//	(1/2)*sqrt(x^4-1)*arcsec(x) - (1/2)*T - (1/4)*log((T-1)/(T+1)),
//
// and D[-(1/2)*T - (1/4)*log((T-1)/(T+1))] = -(1/2)*T'*T^2/(T^2-1) = -(1/2)*sigma*s/x.
func tryIntegrateArcsecQuarticRootIBP(expr ast.Expr, variable string) (string, bool) {
	if expr == nil || variable == "" {
		return "", false
	}
	scale, ok := matchArcsecQuarticRootIBPIntegrand(expr, variable)
	if !ok || scale == nil || scale.Sign() == 0 {
		return "", false
	}

	x := variable
	t := "(sqrt(" + x + "^4-1)/(" + x + "*sqrt(1-1/" + x + "^2)))"
	primitive := "(1/2)*sqrt(" + x + "^4-1)*arcsec(" + x + ")" +
		" - (1/2)*" + t +
		" - (1/4)*log((" + t + "-1)/(" + t + "+1))"
	return normalizeKeptPatternResult(applyOuterScale(scale, primitive)), true
}

func matchArcsecQuarticRootIBPIntegrand(expr ast.Expr, variable string) (*big.Rat, bool) {
	factors := flattenMulFactorsReciprocal(expr, false)
	if len(factors) == 0 {
		return nil, false
	}

	scale := big.NewRat(1, 1)
	sawX3 := false
	sawArcsec := false
	sawRootDenom := false

	for _, factor := range factors {
		if factor == nil {
			return nil, false
		}
		if c, ok := evalNumericRationalConstant(factor); ok {
			scale.Mul(scale, c)
			continue
		}
		if c, pow, ok := matchConstTimesXPow(factor, variable); ok && c != nil && pow == 3 && !sawX3 {
			scale.Mul(scale, c)
			sawX3 = true
			continue
		}
		if matchArcsecOfVariable(factor, variable) && !sawArcsec {
			sawArcsec = true
			continue
		}
		if matchReciprocalSqrtX4MinusOne(factor, variable) && !sawRootDenom {
			sawRootDenom = true
			continue
		}
		return nil, false
	}

	if !sawX3 || !sawArcsec || !sawRootDenom {
		return nil, false
	}
	return scale, true
}

func matchArcsecOfVariable(expr ast.Expr, variable string) bool {
	call, ok := expr.(*ast.CallExpr)
	return ok && call != nil && len(call.Args) == 1 &&
		isCallNamed(call, "arcsec", "asec") &&
		isSymbolNamed(call.Args[0], variable)
}

func matchReciprocalSqrtX4MinusOne(expr ast.Expr, variable string) bool {
	if pow, ok := expr.(*ast.BinaryExpr); ok && pow != nil && pow.Op == ast.BinaryPow {
		exp, ok := evalNumericRationalConstant(pow.Right)
		return ok && exp != nil && exp.Cmp(big.NewRat(-1, 2)) == 0 &&
			matchX4MinusOne(pow.Left, variable)
	}
	return false
}

func matchX4MinusOne(expr ast.Expr, variable string) bool {
	coeff, constant, ok := matchAX4PlusConstForArcsecIBP(expr, variable)
	if !ok || coeff == nil || constant == nil {
		return false
	}
	return coeff.Cmp(big.NewRat(1, 1)) == 0 && constant.Cmp(big.NewRat(-1, 1)) == 0
}

func matchAX4PlusConstForArcsecIBP(expr ast.Expr, variable string) (*big.Rat, *big.Rat, bool) {
	if expr == nil {
		return nil, nil, false
	}
	if c, ok := matchAX4ForArcsecIBP(expr, variable); ok {
		return c, big.NewRat(0, 1), true
	}
	if c, ok := evalNumericRationalConstant(expr); ok {
		return big.NewRat(0, 1), c, true
	}

	bin, ok := expr.(*ast.BinaryExpr)
	if !ok || bin == nil {
		return nil, nil, false
	}
	switch bin.Op {
	case ast.BinaryAdd:
		a1, c1, ok1 := matchAX4PlusConstForArcsecIBP(bin.Left, variable)
		a2, c2, ok2 := matchAX4PlusConstForArcsecIBP(bin.Right, variable)
		if !ok1 || !ok2 {
			return nil, nil, false
		}
		return new(big.Rat).Add(a1, a2), new(big.Rat).Add(c1, c2), true
	case ast.BinarySub:
		a1, c1, ok1 := matchAX4PlusConstForArcsecIBP(bin.Left, variable)
		a2, c2, ok2 := matchAX4PlusConstForArcsecIBP(bin.Right, variable)
		if !ok1 || !ok2 {
			return nil, nil, false
		}
		return new(big.Rat).Sub(a1, a2), new(big.Rat).Sub(c1, c2), true
	default:
		return nil, nil, false
	}
}

func matchAX4ForArcsecIBP(expr ast.Expr, variable string) (*big.Rat, bool) {
	if expr == nil {
		return nil, false
	}
	if isVarPowerForArcsecIBP(expr, variable, 4) {
		return big.NewRat(1, 1), true
	}
	if mul, ok := expr.(*ast.BinaryExpr); ok && mul != nil && mul.Op == ast.BinaryMul {
		if c, ok := evalNumericRationalConstant(mul.Left); ok && isVarPowerForArcsecIBP(mul.Right, variable, 4) {
			return c, true
		}
		if c, ok := evalNumericRationalConstant(mul.Right); ok && isVarPowerForArcsecIBP(mul.Left, variable, 4) {
			return c, true
		}
	}
	if unary, ok := expr.(*ast.UnaryExpr); ok && unary != nil && unary.Op == ast.UnaryMinus {
		if c, ok := matchAX4ForArcsecIBP(unary.Expr, variable); ok {
			return new(big.Rat).Neg(c), true
		}
	}
	return nil, false
}

func isVarPowerForArcsecIBP(expr ast.Expr, variable string, power int64) bool {
	bin, ok := expr.(*ast.BinaryExpr)
	if !ok || bin == nil || bin.Op != ast.BinaryPow || !isSymbolNamed(bin.Left, variable) {
		return false
	}
	exp, ok := evalNumericRationalConstant(bin.Right)
	if !ok || exp == nil || !exp.IsInt() {
		return false
	}
	return exp.Num().Cmp(big.NewInt(power)) == 0
}
