package polynomial

// Powers of b*cos(theta) + c*sin(theta) + K with K^2 = b^2 + c^2 (Ferratica-3pgle, RUBI 4.7.7):
//
//	sqrt(b*cos(d+e*x)+c*sin(d+e*x)+sqrt(b^2+c^2)),   1/(b*cos(d+e*x)+c*sin(d+e*x)-sqrt(b^2+c^2))^(3/2).
//
// THEOREM. Let theta = alpha + e*x (e a nonzero constant), u = b*cos(theta) + c*sin(theta) and
// v = c*cos(theta) - b*sin(theta). Then D(u) = e*v, D(v) = -e*u and u^2 + v^2 = b^2 + c^2 = K^2
// (cos^2 + sin^2 = 1, NIST Handbook 4.21.12), so v^2 = (K - u)(K + u). For any constant exponent p,
//
//	U = (u + K)^(1/2) * (K - u)^(1/2) / v
//
// satisfies U^2 = (K^2 - u^2)/v^2 = 1: U is algebraic over the constants, hence LOCALLY CONSTANT
// (Bronstein, Symbolic Integration I, Lemma 3.3.2), and (u + K)^p = U * v * (u + K)^(p-1/2) * (K - u)^(-1/2)
// as values (z^p = z^(1/2) z^(p-1/2) for one principal log). With du = e*v dx,
//
//	int (u + K)^p dx = (U/e) * H(u),   H(u) = int (u + k)^(p-1/2) (k - u)^(-1/2) du,
//
// where k is an independent constant symbol in the inner integral (only k^2 = b^2 + c^2 was used
// above, and it enters through v alone). H is elementary for every integer or half-integer p: the
// substitution w = sqrt(k - u) makes the inner integrand rational. The assembled answer is accepted only
// after the branch-aware complex-AD certificate against the ORIGINAL integrand.
//
// HYPERBOLIC COUNTERPART (RUBI 6.7.1). For u = b*cosh(theta) + c*sinh(theta) and
// v = c*cosh(theta) + b*sinh(theta), D(u) = e*v and u^2 - v^2 = b^2 - c^2 (cosh^2 - sinh^2 = 1, NIST
// Handbook 4.32.1), so K^2 = b^2 - c^2 gives v^2 = (u - K)(u + K), and U = (u + K)^(1/2) * (u - K)^(1/2) / v
// is locally constant by the same lemma, with
//
//	int (u + K)^p dx = (U/e) * H(u),   H(u) = int (u + k)^(p-1/2) (u - k)^(-1/2) du.
//
// A positive integer p is a polynomial in cosh and sinh, the exact core's and not this route's.

import (
	"math/big"
	"strings"

	"ferratica/ast"
	"ferratica/parser"
)

// tryIntegrateRotatedAmplitudePower integrates C * (b*cos(theta) + c*sin(theta) + K)^p with
// K^2 = b^2 + c^2 exactly and p a nonzero rational. ok=false is "not handled".
func tryIntegrateRotatedAmplitudePower(expr ast.Expr, variable string) (string, bool) {
	return rotatedAmplitudePower(expr, variable, false)
}

// tryIntegrateRotatedAmplitudePowerHyperbolic is the same for b*cosh(theta) + c*sinh(theta) + K, K^2 = b^2 - c^2. It
// is a candidate of its own because it runs first in the pre-exact chain: the routes after that point integrate
// this radicand through the exact core for minutes before declining. The circular form keeps its later place, where
// the phase-shift route answers 1/(cos(z)+sin(z)+sqrt(2)) before it, in tan.
func tryIntegrateRotatedAmplitudePowerHyperbolic(expr ast.Expr, variable string) (string, bool) {
	return rotatedAmplitudePower(expr, variable, true)
}

func rotatedAmplitudePower(expr ast.Expr, variable string, wantHyperbolic bool) (string, bool) {
	if expr == nil || variable == "" || !containsTrigCall(expr) {
		return "", false
	}
	coef := big.NewRat(1, 1)
	var constFactors []ast.Expr
	var base ast.Expr
	var p *big.Rat
	var collect func(e ast.Expr, sign int) bool
	collect = func(e ast.Expr, sign int) bool {
		switch n := e.(type) {
		case *ast.BinaryExpr:
			switch n.Op {
			case ast.BinaryMul:
				return collect(n.Left, sign) && collect(n.Right, sign)
			case ast.BinaryDiv:
				return collect(n.Left, sign) && collect(n.Right, -sign)
			}
		case *ast.UnaryExpr:
			if n.Op == ast.UnaryMinus {
				coef.Neg(coef)
				return collect(n.Expr, sign)
			}
		}
		if !containsVariable(e, variable) {
			if r, ok := extractNumericConstant(e); ok {
				if r.Sign() == 0 {
					return false
				}
				if sign > 0 {
					coef.Mul(coef, r)
				} else {
					coef.Quo(coef, r)
				}
				return true
			}
			if sign > 0 {
				constFactors = append(constFactors, cloneExprAST(e))
			} else {
				constFactors = append(constFactors, ast.NewDiv(ast.NewNumberLiteral(big.NewRat(1, 1)), cloneExprAST(e)))
			}
			return true
		}
		if base != nil {
			return false
		}
		b, exp, expSym, ok := peelRadicalFactor(e, variable)
		if !ok || expSym != nil || exp == nil || exp.Sign() == 0 {
			return false
		}
		base, p = b, new(big.Rat).Mul(exp, big.NewRat(int64(sign), 1))
		return true
	}
	if !collect(expr, 1) || base == nil || p == nil {
		return "", false
	}
	// p must make the inner integral elementary: an integer or a half-integer.
	twoP := new(big.Rat).Mul(p, big.NewRat(2, 1))
	if !twoP.IsInt() || !twoP.Num().IsInt64() || twoP.Num().Int64() > 24 || twoP.Num().Int64() < -24 {
		return "", false
	}
	// base = b*cos(theta) + c*sin(theta) + K, or its hyperbolic counterpart.
	sinCoeff, cosCoeff, hyperbolic, theta, konst, ok := matchRotatedAmplitudeBase(base, variable)
	if !ok || hyperbolic != wantHyperbolic {
		return "", false
	}
	if hyperbolic && p.IsInt() && p.Sign() > 0 {
		return "", false
	}
	var kAST ast.Expr
	for _, t := range konst {
		if kAST == nil {
			kAST = cloneExprAST(t)
		} else {
			kAST = ast.NewAdd(kAST, cloneExprAST(t))
		}
	}
	b, c := wrapTrigFactor(sinCoeff), wrapTrigFactor(cosCoeff)
	kText := strings.TrimSpace(formatExpr(kAST))
	// K^2 = b^2 + c^2 (hyperbolic: K^2 = c^2 - b^2), decided exactly over Q(params) with K's radicals
	// as algebraic extensions.
	amplitude := "(" + kText + ")^2-(" + b + ")^2-(" + c + ")^2"
	if hyperbolic {
		amplitude = "(" + kText + ")^2+(" + b + ")^2-(" + c + ")^2"
	}
	if !radicalStringIsZero(amplitude) {
		return "", false
	}
	deriv, ok := parseDerivativeExpr(theta, variable)
	if !ok || deriv == nil || !isConstantWrtVar(deriv, variable) {
		return "", false
	}
	slope := strings.TrimSpace(formatExpr(deriv))
	if trigSymbolicIsZero(slope) {
		return "", false
	}
	thetaText := strings.TrimSpace(formatExpr(theta))
	params := extractSymbolicParams(expr, variable)
	uVar := freshVariableName("u", expr)
	kVar := freshVariableName("k", ast.NewMul(expr, &ast.Symbol{Name: uVar}))
	pm := new(big.Rat).Sub(p, big.NewRat(1, 2))
	inner := "(" + uVar + "+" + kVar + ")^(" + pm.RatString() + ")*(" + kVar + "-" + uVar + ")^(-1/2)"
	if hyperbolic {
		inner = "(" + uVar + "+" + kVar + ")^(" + pm.RatString() + ")*(" + uVar + "-" + kVar + ")^(-1/2)"
	}
	outcome, err := integrateInnerOutcome(inner, uVar, append(append([]string(nil), params...), kVar))
	if err != nil || outcome == nil {
		return "", false
	}
	h := strings.TrimSpace(outcome.Formatted)
	if h == "" || isNonElementaryOutputString(h) || strings.Contains(strings.ToLower(h), "non-elementary") ||
		strings.Contains(h, "Σ") {
		return "", false
	}
	hAST, perrs := parser.Parse(h)
	if len(perrs) > 0 || hAST == nil || containsVariable(hAST, variable) {
		return "", false
	}
	uText := "(" + c + "*cos(" + thetaText + ")+" + b + "*sin(" + thetaText + "))"
	vText := "(" + b + "*cos(" + thetaText + ")-" + c + "*sin(" + thetaText + "))"
	// Note the naming: matchScaledSinCosTerm's sin coefficient is b here, so u = c*cos + b*sin and
	// v = D(u)/e = b*cos - c*sin (hyperbolic: u = c*cosh + b*sinh and v = b*cosh + c*sinh).
	if hyperbolic {
		uText = "(" + c + "*cosh(" + thetaText + ")+" + b + "*sinh(" + thetaText + "))"
		vText = "(" + b + "*cosh(" + thetaText + ")+" + c + "*sinh(" + thetaText + "))"
	}
	uAST, err1 := parseStandaloneExpr(uText)
	vAST, err2 := parseStandaloneExpr(vText)
	if err1 != nil || err2 != nil {
		return "", false
	}
	back := substituteSymbolAST(substituteSymbolAST(hAST, kVar, cloneExprAST(kAST)), uVar, uAST)
	var complement ast.Expr = ast.NewSub(cloneExprAST(kAST), cloneExprAST(uAST))
	if hyperbolic {
		complement = ast.NewSub(cloneExprAST(uAST), cloneExprAST(kAST))
	}
	unit := ast.NewDiv(
		ast.NewMul(
			ast.NewCall("sqrt", ast.NewAdd(cloneExprAST(uAST), cloneExprAST(kAST))),
			ast.NewCall("sqrt", complement)),
		vAST)
	var factor ast.Expr = unit
	if slopeAST := simplifyOutputAST(cloneExprAST(deriv), variable); slopeAST != nil {
		if lit, isLit := extractNumericConstant(slopeAST); !isLit || lit.Cmp(big.NewRat(1, 1)) != 0 {
			factor = ast.NewDiv(unit, slopeAST)
		}
	} else {
		factor = ast.NewDiv(unit, cloneExprAST(deriv))
	}
	if coef.Cmp(big.NewRat(1, 1)) != 0 {
		factor = ast.NewMul(ast.NewNumberLiteral(coef), factor)
	}
	for _, cf := range constFactors {
		factor = ast.NewMul(factor, cf)
	}
	answer := strings.TrimSpace(formatExpr(ast.NewMul(factor, back)))
	if answer == "" {
		return "", false
	}
	if !verifyHypergeometricAnswerByComplexAD(strings.TrimSpace(formatExpr(expr)), answer, variable).Certifies() {
		return "", false
	}
	return answer, true
}

// matchRotatedAmplitudeBase reads base = b*sin(theta) + c*cos(theta) + K, or the same with sinh and
// cosh, with all of b, c and K present and constant.
func matchRotatedAmplitudeBase(base ast.Expr, variable string) (sinCoeff, cosCoeff string, hyperbolic bool, theta ast.Expr, konst []ast.Expr, ok bool) {
	names := []string{"sin", "cos"}
	for _, term := range collectAddTerms(base) {
		if !containsVariable(term, variable) {
			konst = append(konst, term)
			continue
		}
		if theta == nil {
			if _, _, _, isHyperbolic := matchScaledCallTerm(term, variable, "sinh", "cosh"); isHyperbolic {
				hyperbolic = true
				names = []string{"sinh", "cosh"}
			}
		}
		fn, arg, coeff, matched := matchScaledCallTerm(term, variable, names...)
		if !matched || arg == nil || !symbolicCoeffIsConstant(coeff, variable) {
			return "", "", false, nil, nil, false
		}
		if theta != nil && !sameExprKey(theta, arg) {
			return "", "", false, nil, nil, false
		}
		theta = arg
		switch fn {
		case names[0]:
			if sinCoeff != "" {
				return "", "", false, nil, nil, false
			}
			sinCoeff = coeff
		case names[1]:
			if cosCoeff != "" {
				return "", "", false, nil, nil, false
			}
			cosCoeff = coeff
		}
	}
	if theta == nil || sinCoeff == "" || cosCoeff == "" || len(konst) == 0 {
		return "", "", false, nil, nil, false
	}
	return sinCoeff, cosCoeff, hyperbolic, theta, konst, true
}
