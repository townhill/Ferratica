package polynomial

import (
	"ferratica/ast"
	"math/big"
)

// tryIntegrateAffineSign handles numeric affine sign families:
// ∫ c*sgn(a*x+b) dx = c*abs(a*x+b)/a, for a != 0.
func tryIntegrateAffineSign(expr ast.Expr, variable string) (string, bool) {
	if expr == nil || variable == "" {
		return "", false
	}
	scale, target, ok := matchNumericScaledSignCall(expr)
	if !ok || target == nil {
		return "", false
	}
	a, _, ok := matchLinearInX(target.Args[0], variable)
	if !ok || a == nil || a.Sign() == 0 {
		return "", false
	}
	coeff := new(big.Rat).Quo(scale, new(big.Rat).Set(a))
	u := formatExpr(target.Args[0])
	return applyOuterScale(coeff, "abs("+u+")"), true
}
