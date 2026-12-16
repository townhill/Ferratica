package polynomial

import (
	"math/big"

	"ferratica/ast"
)

// tryIntegrateRationalOfSqrtQuadraticSymbolicNormalized extends the symbolic
// Euler route from explicit sqrt(g) syntax to every odd half-integer power of
// g. These powers generate the same quadratic function field:
//
//	g^((2k+1)/2) = g^k sqrt(g),
//	g^(-(2k+1)/2) = 1/(g^k sqrt(g)).
//
// The normalization only changes representation. Integration and acceptance
// remain delegated to the exact Euler substitution and its differentiation
// certificate.
func tryIntegrateRationalOfSqrtQuadraticSymbolicNormalized(expr ast.Expr, variable string) (string, bool) {
	if result, ok := tryIntegrateRationalOfSqrtQuadraticSymbolic(expr, variable); ok {
		return result, true
	}

	normalized, changed := normalizeOddHalfIntegerPowers(expr, variable)
	if !changed {
		return "", false
	}
	return tryIntegrateRationalOfSqrtQuadraticSymbolic(normalized, variable)
}

// normalizeOddHalfIntegerPowers rewrites variable-dependent powers with a
// reduced exponent whose denominator is 2 and numerator is odd. Integer and
// higher radical powers are deliberately left unchanged.
func normalizeOddHalfIntegerPowers(expr ast.Expr, variable string) (ast.Expr, bool) {
	if expr == nil {
		return nil, false
	}

	switch node := expr.(type) {
	case *ast.UnaryExpr:
		inner, changed := normalizeOddHalfIntegerPowers(node.Expr, variable)
		if !changed {
			return expr, false
		}
		return &ast.UnaryExpr{Op: node.Op, Expr: inner}, true

	case *ast.BinaryExpr:
		left, leftChanged := normalizeOddHalfIntegerPowers(node.Left, variable)
		right, rightChanged := normalizeOddHalfIntegerPowers(node.Right, variable)
		current := ast.Expr(&ast.BinaryExpr{Op: node.Op, Left: left, Right: right})

		if node.Op == ast.BinaryPow && containsVariable(left, variable) {
			exponent, ok := evalNumericRationalConstant(right)
			if ok && exponent != nil && exponent.Denom().Cmp(big.NewInt(2)) == 0 && exponent.Num().Bit(0) == 1 {
				return oddHalfIntegerPowerAsSqrt(left, exponent), true
			}
		}
		if !leftChanged && !rightChanged {
			return expr, false
		}
		return current, true

	case *ast.CallExpr:
		args := make([]ast.Expr, len(node.Args))
		changed := false
		for i, arg := range node.Args {
			normalizedArg, changedArg := normalizeOddHalfIntegerPowers(arg, variable)
			args[i] = normalizedArg
			changed = changed || changedArg
		}
		if !changed {
			return expr, false
		}
		callee := ""
		if node.Callee != nil {
			callee = node.Callee.Name
		}
		return ast.NewCall(callee, args...), true
	}

	return expr, false
}

func oddHalfIntegerPowerAsSqrt(base ast.Expr, exponent *big.Rat) ast.Expr {
	absNumerator := new(big.Int).Abs(new(big.Int).Set(exponent.Num()))
	integerPower := new(big.Int).Sub(absNumerator, big.NewInt(1))
	integerPower.Quo(integerPower, big.NewInt(2))

	baseForSqrt := cloneExprAST(base)
	result := ast.Expr(ast.NewCall("sqrt", baseForSqrt))
	if integerPower.Sign() > 0 {
		power := cloneExprAST(base)
		if integerPower.Cmp(big.NewInt(1)) != 0 {
			power = ast.NewPower(power, ast.NewInteger(integerPower))
		}
		result = ast.NewMul(power, result)
	}
	if exponent.Sign() < 0 {
		result = ast.NewDiv(ast.NewNumberLiteral(big.NewRat(1, 1)), result)
	}
	return rewriteNeutralElements(result)
}
