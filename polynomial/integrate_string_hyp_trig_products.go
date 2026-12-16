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
	if !okL || !okR || left == nil || right == nil || left.Callee == nil || right.Callee == nil {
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
