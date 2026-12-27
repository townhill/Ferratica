package polynomial

import (
	"fmt"
	"math/big"
	"strings"

	"ferratica/ast"
)

// tryIntegrateHypTrigProduct integrates elementary products of one hyperbolic and one circular
// trig function with general affine arguments:
//
//	sinh(a*x)*sin(b*x), sinh(a*x)*cos(b*x), cosh(a*x)*sin(b*x), cosh(a*x)*cos(b*x)
//
// where a, b are rational constants.
//
// Closed forms (derivable via repeated integration by parts):
//
//	∫ sinh(ax)·sin(bx) dx = (a·cosh(ax)·sin(bx) − b·sinh(ax)·cos(bx)) / (a² + b²)
//	∫ sinh(ax)·cos(bx) dx = (a·cosh(ax)·cos(bx) + b·sinh(ax)·sin(bx)) / (a² + b²)
//	∫ cosh(ax)·sin(bx) dx = (a·sinh(ax)·sin(bx) − b·cosh(ax)·cos(bx)) / (a² + b²)
//	∫ cosh(ax)·cos(bx) dx = (a·sinh(ax)·cos(bx) + b·cosh(ax)·sin(bx)) / (a² + b²)
//
// When a or b is no rational number, as in cosh(x)*cos(pi*x), hypTrigProductOfConstants has the same formulas.
func tryIntegrateHypTrigProduct(expr ast.Expr, variable string) (string, bool) {
	coeffStr := "1"
	f := expr

	// Allow a numeric constant coefficient.
	if mul, ok := expr.(*ast.BinaryExpr); ok && mul != nil && mul.Op == ast.BinaryMul {
		if c, okC := extractNumericConstant(mul.Left); okC {
			coeffStr = formatRational(c)
			f = mul.Right
		} else if c, okC := extractNumericConstant(mul.Right); okC {
			coeffStr = formatRational(c)
			f = mul.Left
		}
	}

	mul, ok := f.(*ast.BinaryExpr)
	if !ok || mul == nil || mul.Op != ast.BinaryMul {
		return "", false
	}

	left, okL := mul.Left.(*ast.CallExpr)
	right, okR := mul.Right.(*ast.CallExpr)
	if !okL || !okR {
		if product, ok := hypTrigProductOfConstants(expr, variable); ok {
			return formatExpr(product), true
		}
		return "", false
	}
	if left == nil || right == nil || left.Callee == nil || right.Callee == nil {
		return "", false
	}
	if len(left.Args) != 1 || len(right.Args) != 1 {
		return "", false
	}

	lName := strings.ToLower(left.Callee.Name)
	rName := strings.ToLower(right.Callee.Name)

	// Identify which is hyperbolic and which is circular trig.
	var hyper, trig string
	var hyperArg, trigArg ast.Expr
	if (lName == "sinh" || lName == "cosh") && (rName == "sin" || rName == "cos") {
		hyper, trig = lName, rName
		hyperArg, trigArg = left.Args[0], right.Args[0]
	} else if (rName == "sinh" || rName == "cosh") && (lName == "sin" || lName == "cos") {
		hyper, trig = rName, lName
		hyperArg, trigArg = right.Args[0], left.Args[0]
	} else {
		return "", false
	}

	// Extract rational coefficients a, b from hyp(a*x) and trig(b*x).
	a, okA := extractLinearCoeff(hyperArg, variable)
	b, okB := extractLinearCoeff(trigArg, variable)
	if !okA || !okB {
		if product, ok := hypTrigProductOfConstants(expr, variable); ok {
			return formatExpr(product), true
		}
		return "", false
	}

	// Compute denominator: a² + b²
	a2 := new(big.Rat).Mul(a, a)
	b2 := new(big.Rat).Mul(b, b)
	denom := new(big.Rat).Add(a2, b2)
	if denom.Sign() == 0 {
		return "", false // Degenerate case
	}

	// Format the function arguments (e.g., "2*x" or "x").
	hyperArgStr := formatAffineArg(a, variable)
	trigArgStr := formatAffineArg(b, variable)

	// Build the antiderivative using the general formulas.
	// Each case yields: (term1 + term2) / denom
	var term1Sign, term2Sign string
	var term1Hyp, term1Trig, term2Hyp, term2Trig string
	var term1Coeff, term2Coeff *big.Rat

	// The dual hyperbolic function: sinh ↔ cosh
	dualHyp := "cosh"
	if hyper == "cosh" {
		dualHyp = "sinh"
	}

	switch hyper + "*" + trig {
	case "sinh*sin":
		// (a·cosh(ax)·sin(bx) − b·sinh(ax)·cos(bx)) / (a²+b²)
		term1Coeff, term1Hyp, term1Trig, term1Sign = a, dualHyp, "sin", "+"
		term2Coeff, term2Hyp, term2Trig, term2Sign = b, hyper, "cos", "-"
	case "sinh*cos":
		// (a·cosh(ax)·cos(bx) + b·sinh(ax)·sin(bx)) / (a²+b²)
		term1Coeff, term1Hyp, term1Trig, term1Sign = a, dualHyp, "cos", "+"
		term2Coeff, term2Hyp, term2Trig, term2Sign = b, hyper, "sin", "+"
	case "cosh*sin":
		// (a·sinh(ax)·sin(bx) − b·cosh(ax)·cos(bx)) / (a²+b²)
		term1Coeff, term1Hyp, term1Trig, term1Sign = a, dualHyp, "sin", "+"
		term2Coeff, term2Hyp, term2Trig, term2Sign = b, hyper, "cos", "-"
	case "cosh*cos":
		// (a·sinh(ax)·cos(bx) + b·cosh(ax)·sin(bx)) / (a²+b²)
		term1Coeff, term1Hyp, term1Trig, term1Sign = a, dualHyp, "cos", "+"
		term2Coeff, term2Hyp, term2Trig, term2Sign = b, hyper, "sin", "+"
	default:
		return "", false
	}

	// Format each term as: (coeff/denom)*hypFunc(hyperArg)*trigFunc(trigArg)
	c1 := new(big.Rat).Set(term1Coeff)
	c1.Quo(c1, denom)
	c2 := new(big.Rat).Set(term2Coeff)
	c2.Quo(c2, denom)
	if term2Sign == "-" {
		c2.Neg(c2)
	}

	base := formatHypTrigTerm(c1, term1Hyp, hyperArgStr, term1Trig, trigArgStr) +
		formatHypTrigTermWithSign(c2, term2Hyp, hyperArgStr, term2Trig, trigArgStr)

	// Apply the outer constant coefficient.
	_ = term1Sign // always "+" for term1 (absorbed into c1)
	if coeffStr == "1" {
		return base, true
	}
	if coeffStr == "-1" {
		return "-(" + base + ")", true
	}
	return "(" + coeffStr + ")*(" + base + ")", true
}

// hypTrigProductOfConstants integrates C*H(a*x+c)*T(b*x+d), H one of sinh and cosh, T one of sin and cos, where
// the constants are free of the variable and a and b are not both rational. The formulas are those of
// tryIntegrateHypTrigProduct: a shift of an argument changes neither derivative. With a^2 + b^2 = 0, as in
// cosh(x)*cos(i*x), they do not apply and the integral is declined here.
func hypTrigProductOfConstants(expr ast.Expr, variable string) (ast.Expr, bool) {
	numerator, denominator, sign := collectMulFactors(expr)
	constants := []ast.Expr{ast.NewNumberLiteral(big.NewRat(int64(sign), 1))}
	var hyperbolic, circular *ast.CallExpr
	for _, factor := range numerator {
		if !containsVariable(factor, variable) {
			constants = append(constants, factor)
			continue
		}
		call, ok := factor.(*ast.CallExpr)
		if !ok || len(call.Args) != 1 {
			return nil, false
		}
		switch strings.ToLower(call.Callee.Name) {
		case "sinh", "cosh":
			if hyperbolic != nil {
				return nil, false
			}
			hyperbolic = call
		case "sin", "cos":
			if circular != nil {
				return nil, false
			}
			circular = call
		default:
			return nil, false
		}
	}
	if hyperbolic == nil || circular == nil {
		return nil, false
	}
	for _, factor := range denominator {
		if containsVariable(factor, variable) {
			return nil, false
		}
	}
	a, _, okA := affineInSymbol(hyperbolic.Args[0], variable)
	b, _, okB := affineInSymbol(circular.Args[0], variable)
	if !okA || !okB {
		return nil, false
	}
	a, b = rewriteNeutralElements(a), rewriteNeutralElements(b)
	_, rationalA := extractNumericConstant(a)
	_, rationalB := extractNumericConstant(b)
	if rationalA && rationalB {
		return nil, false
	}
	var determinant ast.Expr = ast.NewAdd(squareConstantExpr(a), squareConstantExpr(b))
	if zero, err := dsEntryOf(formatExpr(determinant)).isZero(""); err != nil || zero {
		return nil, false
	}
	if exact, err := SimplifyExactString(formatExpr(determinant)); err == nil {
		if number, err := parseStandaloneExpr(exact); err == nil {
			if _, rational := extractNumericConstant(number); rational {
				determinant = number // 1 + sqrt(2)^2
			}
		}
	}
	if formatExpr(a) == formatExpr(b) { // a/(a^2 + a^2) = 1/(2*a)
		determinant = ast.NewMul(ast.NewNumberLiteral(big.NewRat(2, 1)), a)
		one := ast.NewNumberLiteral(big.NewRat(1, 1))
		a, b = one, one
	}
	times := func(factors ...ast.Expr) ast.Expr {
		return buildMulFromFactors(factors)
	}
	dual := map[string]string{"sinh": "cosh", "cosh": "sinh", "sin": "cos", "cos": "sin"}
	h, t := strings.ToLower(hyperbolic.Callee.Name), strings.ToLower(circular.Callee.Name)
	first := times(a, ast.NewCall(dual[h], hyperbolic.Args[0]), ast.NewCall(t, circular.Args[0]))
	second := times(b, ast.NewCall(h, hyperbolic.Args[0]), ast.NewCall(dual[t], circular.Args[0]))
	combined := ast.NewAdd(first, second)
	if t == "sin" {
		combined = ast.NewSub(first, second)
	}
	result := ast.NewDiv(times(append(constants, combined)...), times(append(denominator, determinant)...))
	return rewriteNeutralElements(simplifyKnownConstantCallsAST(result)), true
}

// formatAffineArg formats a*variable as a string, e.g. "2*x", "x", "-3*x".
func formatAffineArg(a *big.Rat, variable string) string {
	if a.Cmp(big.NewRat(1, 1)) == 0 {
		return variable
	}
	if a.Cmp(big.NewRat(-1, 1)) == 0 {
		return "-" + variable
	}
	return formatRational(a) + "*" + variable
}

// formatHypTrigTerm formats coeff*hypFunc(hArg)*trigFunc(tArg) as a string.
// This is for the first term (always positive sign start).
func formatHypTrigTerm(coeff *big.Rat, hypFunc, hArg, trigFunc, tArg string) string {
	cStr := formatRational(coeff)
	if cStr == "1" {
		return hypFunc + "(" + hArg + ")*" + trigFunc + "(" + tArg + ")"
	}
	if cStr == "-1" {
		return "-" + hypFunc + "(" + hArg + ")*" + trigFunc + "(" + tArg + ")"
	}
	return "(" + cStr + ")*" + hypFunc + "(" + hArg + ")*" + trigFunc + "(" + tArg + ")"
}

// formatHypTrigTermWithSign formats a signed term: " + coeff*hyp*trig" or " + (-coeff)*hyp*trig".
func formatHypTrigTermWithSign(coeff *big.Rat, hypFunc, hArg, trigFunc, tArg string) string {
	if coeff.Sign() == 0 {
		return ""
	}
	term := hypFunc + "(" + hArg + ")*" + trigFunc + "(" + tArg + ")"
	cStr := formatRational(coeff)
	if cStr == "1" {
		return " + " + term
	}
	if cStr == "-1" {
		return " + (-1)*" + term
	}
	return fmt.Sprintf(" + (%s)*%s", cStr, term)
}
