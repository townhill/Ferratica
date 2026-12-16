package polynomial

import (
	"ferratica/ast"
	"fmt"
	"math/big"
	"strings"
)

// AbelSummationString applies Abel's finite summation-by-parts transform.
//
// With no optional argument it returns the exact symbolic transform.
// With an optional bound M it also appends the finite Abel-lemma estimate
// |sum a_k b_k| <= M*b_m when b_k is certified nonnegative decreasing.
func AbelSummationString(aExpr, bExpr, variable, lower, upper string, optArgs ...string) (string, error) {
	variable = normalizeStandaloneVariable(variable, "k")
	if len(optArgs) > 1 {
		return "", fmt.Errorf("usage: abel_sum(a, b, k, m, n[, M])")
	}

	lowerAST, err := parseStandaloneExpr(lower)
	if err != nil {
		return "", err
	}
	lowerAST = normalizeStandaloneExpr(lowerAST, variable)
	if containsVariable(lowerAST, variable) {
		return "", fmt.Errorf("lower endpoint must be constant with respect to %s", variable)
	}
	upperAST, err := parseStandaloneExpr(upper)
	if err != nil {
		return "", err
	}
	upperAST = normalizeStandaloneExpr(upperAST, variable)
	if containsVariable(upperAST, variable) {
		return "", fmt.Errorf("upper endpoint must be constant with respect to %s", variable)
	}

	partialText, err := abelPartialSumText(aExpr, variable, lowerAST)
	if err != nil {
		return "", err
	}
	bAtUpper, err := substituteSingleVarIntoString(bExpr, variable, upperAST)
	if err != nil {
		return "", err
	}
	endpointTerm := fmt.Sprintf("A(%s)*(%s)", ast.Format(upperAST), bAtUpper)

	shiftedB, err := substituteSingleVarIntoString(bExpr, variable, ast.NewAdd(ast.NewVariable(variable), ast.NewNumberLiteral(big.NewRat(1, 1))))
	if err != nil {
		return "", err
	}
	diffB, err := subtractStandaloneStrings(bExpr, shiftedB, variable)
	if err != nil {
		return "", err
	}
	upperMinusOne, err := subtractStandaloneStrings(upper, "1", variable)
	if err != nil {
		return "", err
	}

	main := endpointTerm
	sumSymbol := fmt.Sprintf("sum_{%s=%s}^{%s} A(%s)*(%s)", variable, lower, upperMinusOne, variable, diffB)
	if !isStandaloneZero(diffB) {
		main = normalizeSeriesSigns(endpointTerm + " + " + sumSymbol)
	}

	header := fmt.Sprintf("A(%s) = %s", variable, partialText)
	transform := fmt.Sprintf("sum_{%s=%s}^{%s} (%s)*(%s) = %s", variable, lower, upper, aExpr, bExpr, main)
	lines := []string{header, transform}

	if len(optArgs) == 1 {
		boundLine, err := abelBoundText(bExpr, variable, lowerAST, lower, upper, optArgs[0])
		if err != nil {
			return "", err
		}
		lines = append(lines, boundLine)
	}
	return strings.Join(lines, "\n"), nil
}

func abelPartialSumText(aExpr, variable string, lowerAST ast.Expr) (string, error) {
	parsedA, err := parseStandaloneExpr(aExpr)
	if err != nil {
		return "", err
	}
	parsedA = normalizeStandaloneExpr(parsedA, variable)
	if !containsVariable(parsedA, variable) {
		width, err := subtractStandaloneStrings(variable, ast.Format(lowerAST), variable)
		if err != nil {
			return "", err
		}
		widthPlusOne, err := addStandaloneStrings(width, "1", variable)
		if err != nil {
			return "", err
		}
		return multiplyStandaloneStrings(simplifyStandaloneFormattedExpr(parsedA, variable), widthPlusOne, variable)
	}
	if sum, ok, err := GosperSummationString(aExpr, variable); err == nil && ok {
		shifted, err := substituteSingleVarIntoString(sum, variable, ast.NewAdd(ast.NewVariable(variable), ast.NewNumberLiteral(big.NewRat(1, 1))))
		if err != nil {
			return "", err
		}
		base, err := substituteSingleVarIntoString(sum, variable, lowerAST)
		if err != nil {
			return "", err
		}
		return subtractStandaloneStrings(shifted, base, variable)
	}
	return fmt.Sprintf("sum_{j=%s}^{%s} (%s)", ast.Format(lowerAST), variable, aExpr), nil
}

func multiplyStandaloneStrings(left, right, variable string) (string, error) {
	leftExpr, err := parseStandaloneExpr(left)
	if err != nil {
		return "", err
	}
	rightExpr, err := parseStandaloneExpr(right)
	if err != nil {
		return "", err
	}
	product := ast.NewMul(leftExpr, rightExpr)
	return simplifyStandaloneFormattedExpr(product, variable), nil
}

func addStandaloneStrings(left, right, variable string) (string, error) {
	leftExpr, err := parseStandaloneExpr(left)
	if err != nil {
		return "", err
	}
	rightExpr, err := parseStandaloneExpr(right)
	if err != nil {
		return "", err
	}
	sum := ast.NewAdd(leftExpr, rightExpr)
	return simplifyStandaloneFormattedExpr(sum, variable), nil
}

func abelBoundText(bExpr, variable string, lowerAST ast.Expr, lower, upper, boundExpr string) (string, error) {
	certified, reason, err := certifyAbelMonotoneNonnegative(bExpr, variable, lowerAST)
	if err != nil {
		return "", err
	}
	if !certified {
		return "", fmt.Errorf("Abel bound unavailable: %s", reason)
	}
	boundAST, err := parseStandaloneExpr(boundExpr)
	if err != nil {
		return "", err
	}
	boundAST = normalizeStandaloneExpr(boundAST, variable)
	if containsVariable(boundAST, variable) {
		return "", fmt.Errorf("bound M must be constant with respect to %s", variable)
	}
	boundText := simplifyStandaloneFormattedExpr(boundAST, variable)
	bAtLower, err := substituteSingleVarIntoString(bExpr, variable, lowerAST)
	if err != nil {
		return "", err
	}
	return fmt.Sprintf("If |A(%s)| <= %s and %s, then |sum_{%s=%s}^{%s} (%s)*(%s)| <= (%s)*(%s)", variable, boundText, reason, variable, lower, upper, "a("+variable+")", "b("+variable+")", boundText, bAtLower), nil
}

func certifyAbelMonotoneNonnegative(bExpr, variable string, lowerAST ast.Expr) (bool, string, error) {
	parsed, err := parseStandaloneExpr(bExpr)
	if err != nil {
		return false, "", err
	}
	parsed = normalizeStandaloneExpr(parsed, variable)
	if ok := certifyGeometricDecreasing(parsed, variable); ok {
		return true, "b(k) is certified nonnegative decreasing as a geometric tail", nil
	}
	if ok := certifyReciprocalPowerDecreasing(parsed, variable, lowerAST); ok {
		return true, "b(k) is certified nonnegative decreasing as a reciprocal power tail", nil
	}
	return false, "supported monotone certification currently covers positive geometric tails and reciprocal powers", nil
}

func certifyGeometricDecreasing(expr ast.Expr, variable string) bool {
	pow, ok := expr.(*ast.BinaryExpr)
	if !ok || pow.Op != ast.BinaryPow {
		return false
	}
	sym, ok := pow.Right.(*ast.Symbol)
	if !ok || sym.Name != variable {
		return false
	}
	rat, ok := evalNumericRat(pow.Left)
	if !ok || rat == nil {
		return false
	}
	return rat.Sign() > 0 && rat.Cmp(big.NewRat(1, 1)) < 0
}

func certifyReciprocalPowerDecreasing(expr ast.Expr, variable string, lowerAST ast.Expr) bool {
	base, expRat, ok := reciprocalPowerBaseAndExponent(expr)
	if !ok || expRat == nil || expRat.Sign() <= 0 {
		return false
	}
	linearConst, ok := linearVariableShiftConst(base, variable)
	if !ok {
		return false
	}
	lowerRat, ok := evalNumericRat(lowerAST)
	if !ok || lowerRat == nil {
		return false
	}
	start := new(big.Rat).Add(new(big.Rat).Set(lowerRat), linearConst)
	return start.Sign() > 0
}

func reciprocalPowerBaseAndExponent(expr ast.Expr) (ast.Expr, *big.Rat, bool) {
	if bin, ok := expr.(*ast.BinaryExpr); ok {
		if bin.Op == ast.BinaryDiv {
			one, ok := evalNumericRat(bin.Left)
			if ok && one != nil && one.Cmp(big.NewRat(1, 1)) == 0 {
				if pow, ok := bin.Right.(*ast.BinaryExpr); ok && pow.Op == ast.BinaryPow {
					expRat, ok := evalNumericRat(pow.Right)
					if ok && expRat != nil {
						return pow.Left, expRat, true
					}
				}
				return bin.Right, big.NewRat(1, 1), true
			}
		}
		if bin.Op == ast.BinaryPow {
			expRat, ok := evalNumericRat(bin.Right)
			if ok && expRat != nil && expRat.Sign() < 0 {
				return bin.Left, new(big.Rat).Neg(expRat), true
			}
		}
	}
	return nil, nil, false
}

func linearVariableShiftConst(expr ast.Expr, variable string) (*big.Rat, bool) {
	expr = normalizeStandaloneExpr(expr, variable)
	if sym, ok := expr.(*ast.Symbol); ok && sym.Name == variable {
		return big.NewRat(0, 1), true
	}
	bin, ok := expr.(*ast.BinaryExpr)
	if !ok {
		return nil, false
	}
	switch bin.Op {
	case ast.BinaryAdd:
		if sym, ok := bin.Left.(*ast.Symbol); ok && sym.Name == variable {
			if c, ok := evalNumericRat(bin.Right); ok && c != nil {
				return c, true
			}
		}
		if sym, ok := bin.Right.(*ast.Symbol); ok && sym.Name == variable {
			if c, ok := evalNumericRat(bin.Left); ok && c != nil {
				return c, true
			}
		}
	case ast.BinarySub:
		if sym, ok := bin.Left.(*ast.Symbol); ok && sym.Name == variable {
			if c, ok := evalNumericRat(bin.Right); ok && c != nil {
				return new(big.Rat).Neg(c), true
			}
		}
	}
	return nil, false
}
