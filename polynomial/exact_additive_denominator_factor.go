package polynomial

import (
	"math/big"

	"ferratica/ast"
)

// factorExactCommonAdditiveDenominator rewrites N/(A*f1+...+A*fk) as
// N/(A*(f1+...+fk)) when A is a syntactically identical multiplicative factor in
// every denominator summand.  It is intentionally exact and presentation-local:
// no polynomial GCD, radical merging, or assumption-sensitive simplification is used.
func factorExactCommonAdditiveDenominator(expr ast.Expr) ast.Expr {
	quotient, ok := expr.(*ast.BinaryExpr)
	if !ok || quotient == nil || quotient.Op != ast.BinaryDiv {
		return expr
	}
	factored, ok := factorExactCommonAdditiveProductWithin(quotient.Right)
	if !ok {
		return expr
	}
	return ast.NewDiv(cloneExprAST(quotient.Left), factored)
}

// factorExactCommonAdditiveProductWithin preserves scalar and product wrappers
// around the additive denominator. Power-pullback construction commonly emits
// n*(A*f1+...+A*fk), where n is the exact Jacobian denominator.
func factorExactCommonAdditiveProductWithin(expr ast.Expr) (ast.Expr, bool) {
	if factored, ok := factorExactCommonAdditiveProduct(expr); ok {
		return factored, true
	}
	switch e := expr.(type) {
	case *ast.UnaryExpr:
		if e == nil {
			return expr, false
		}
		inner, ok := factorExactCommonAdditiveProductWithin(e.Expr)
		if !ok {
			return expr, false
		}
		return &ast.UnaryExpr{Op: e.Op, Expr: inner}, true
	case *ast.BinaryExpr:
		if e == nil || e.Op != ast.BinaryMul {
			return expr, false
		}
		if left, ok := factorExactCommonAdditiveProductWithin(e.Left); ok {
			return ast.NewMul(left, cloneExprAST(e.Right)), true
		}
		if right, ok := factorExactCommonAdditiveProductWithin(e.Right); ok {
			return ast.NewMul(cloneExprAST(e.Left), right), true
		}
	}
	return expr, false
}

type signedProductFactors struct {
	negative bool
	factors  []ast.Expr
}

// combineExactAdditiveQuotients reverses presentation-only distribution over an
// identical denominator:
//
//	A/D + B/D - C/D = (A+B-C)/D.
//
// The denominator key is syntactic after neutral-element cleanup.  No common
// denominator is manufactured and no cancellation is assumed, so the rewrite
// is an identity in every coefficient field where the input expression exists.
func combineExactAdditiveQuotients(expr ast.Expr) ast.Expr {
	terms := splitStandaloneAdditiveTerms(expr)
	if len(terms) < 2 {
		return expr
	}
	type quotientGroup struct {
		denominator ast.Expr
		numerators  []ast.Expr
	}
	groups := make([]quotientGroup, 0, len(terms))
	groupByKey := make(map[string]int)
	for _, term := range terms {
		unsigned, negative := stripExactUnarySign(term)
		numerator := unsigned
		denominator := ast.Expr(ast.NewNumberLiteral(big.NewRat(1, 1)))
		if quotient, ok := unsigned.(*ast.BinaryExpr); ok && quotient != nil && quotient.Op == ast.BinaryDiv {
			numerator = quotient.Left
			denominator = quotient.Right
		}
		denominator = rewriteNeutralElements(denominator)
		key := ast.FormatS(denominator)
		groupIndex, exists := groupByKey[key]
		if !exists {
			groupIndex = len(groups)
			groupByKey[key] = groupIndex
			groups = append(groups, quotientGroup{denominator: cloneExprAST(denominator)})
		}
		numerator = cloneExprAST(numerator)
		if negative {
			numerator = negateStandaloneExpr(numerator)
		}
		groups[groupIndex].numerators = append(groups[groupIndex].numerators, numerator)
	}

	changed := false
	combined := make([]ast.Expr, 0, len(groups))
	for _, group := range groups {
		numerator := joinStandaloneAdditiveTerms(group.numerators)
		if len(group.numerators) > 1 {
			changed = true
		}
		if one, ok := extractNumericConstant(group.denominator); ok && one.Cmp(big.NewRat(1, 1)) == 0 {
			combined = append(combined, numerator)
			continue
		}
		combined = append(combined, ast.NewDiv(numerator, group.denominator))
	}
	if !changed {
		return expr
	}
	return joinStandaloneAdditiveTerms(combined)
}

// normalizeExactIntegerPowersOfProducts pushes a nonnegative integer power
// through multiplication and division and combines nested numeric powers.  For
// integer n these are ring identities, unlike the generally branch-sensitive
// reverse rewrite (A*B)^p for noninteger p.
func normalizeExactIntegerPowersOfProducts(expr ast.Expr) ast.Expr {
	switch e := expr.(type) {
	case *ast.UnaryExpr:
		if e == nil {
			return expr
		}
		return &ast.UnaryExpr{Op: e.Op, Expr: normalizeExactIntegerPowersOfProducts(e.Expr)}
	case *ast.CallExpr:
		if e == nil {
			return expr
		}
		args := make([]ast.Expr, len(e.Args))
		for i, arg := range e.Args {
			args[i] = normalizeExactIntegerPowersOfProducts(arg)
		}
		return &ast.CallExpr{Callee: e.Callee, Args: args}
	case *ast.BinaryExpr:
		if e == nil {
			return expr
		}
		left := normalizeExactIntegerPowersOfProducts(e.Left)
		right := normalizeExactIntegerPowersOfProducts(e.Right)
		if e.Op != ast.BinaryPow {
			return &ast.BinaryExpr{Op: e.Op, Left: left, Right: right}
		}
		n, ok := extractNumericConstant(right)
		if !ok || n.Sign() < 0 || !n.IsInt() {
			return &ast.BinaryExpr{Op: e.Op, Left: left, Right: right}
		}
		if base, innerExponent, matched := rationalPowerFactor(left); matched && innerExponent != nil {
			return buildPowerWithExponent(base, new(big.Rat).Mul(innerExponent, n))
		}
		if inner, ok := left.(*ast.BinaryExpr); ok && inner != nil {
			switch inner.Op {
			case ast.BinaryMul:
				return normalizeExactIntegerPowersOfProducts(ast.NewMul(
					buildPowerWithExponent(inner.Left, n),
					buildPowerWithExponent(inner.Right, n),
				))
			case ast.BinaryDiv:
				return normalizeExactIntegerPowersOfProducts(ast.NewDiv(
					buildPowerWithExponent(inner.Left, n),
					buildPowerWithExponent(inner.Right, n),
				))
			case ast.BinaryPow:
				if innerExponent, ok := extractNumericConstant(inner.Right); ok {
					return buildPowerWithExponent(inner.Left, new(big.Rat).Mul(innerExponent, n))
				}
			}
		}
		return &ast.BinaryExpr{Op: e.Op, Left: left, Right: right}
	default:
		return expr
	}
}

func factorExactCommonAdditiveProduct(expr ast.Expr) (ast.Expr, bool) {
	terms := splitStandaloneAdditiveTerms(expr)
	if len(terms) < 2 {
		return expr, false
	}
	products := make([]signedProductFactors, len(terms))
	for i, term := range terms {
		term, products[i].negative = stripExactUnarySign(term)
		collectMulFactorsSimple(term, &products[i].factors)
		if len(products[i].factors) == 0 {
			return expr, false
		}
	}

	common := make([]ast.Expr, 0, len(products[0].factors))
	available := make([]map[string]int, len(products))
	for i := range products {
		available[i] = make(map[string]int)
		for _, factor := range products[i].factors {
			available[i][ast.FormatS(rewriteNeutralElements(factor))]++
		}
	}
	for _, factor := range products[0].factors {
		if _, numeric := extractNumericConstant(factor); numeric {
			continue
		}
		key := ast.FormatS(rewriteNeutralElements(factor))
		present := true
		for i := range available {
			if available[i][key] == 0 {
				present = false
				break
			}
		}
		if !present {
			continue
		}
		common = append(common, cloneExprAST(factor))
		for i := range available {
			available[i][key]--
		}
	}
	if len(common) == 0 {
		return expr, false
	}

	remainingTerms := make([]ast.Expr, 0, len(products))
	for i, product := range products {
		remainingCounts := make(map[string]int)
		for _, factor := range common {
			remainingCounts[ast.FormatS(rewriteNeutralElements(factor))]++
		}
		remaining := make([]ast.Expr, 0, len(product.factors))
		for _, factor := range product.factors {
			key := ast.FormatS(rewriteNeutralElements(factor))
			if remainingCounts[key] > 0 {
				remainingCounts[key]--
				continue
			}
			remaining = append(remaining, cloneExprAST(factor))
		}
		term := multiplyStandaloneFactorsAST(remaining...)
		if products[i].negative {
			term = negateStandaloneExpr(term)
		}
		remainingTerms = append(remainingTerms, term)
	}
	commonProduct := multiplyStandaloneFactorsAST(common...)
	return ast.NewMul(commonProduct, joinStandaloneAdditiveTerms(remainingTerms)), true
}

func stripExactUnarySign(expr ast.Expr) (ast.Expr, bool) {
	negative := false
	for {
		unary, ok := expr.(*ast.UnaryExpr)
		if !ok || unary == nil {
			break
		}
		switch unary.Op {
		case ast.UnaryMinus:
			negative = !negative
			expr = unary.Expr
		case ast.UnaryPlus:
			expr = unary.Expr
		default:
			return expr, negative
		}
	}
	if literal, ok := expr.(*ast.NumberLiteral); ok && literal != nil && literal.Value != nil && literal.Value.Sign() < 0 {
		negative = !negative
		return ast.NewNumberLiteral(new(big.Rat).Neg(literal.Value)), negative
	}
	return expr, negative
}
