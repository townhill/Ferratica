package polynomial

import (
	"ferratica/ast"
	"fmt"
	"math/big"
	"strings"
)

// LaplacePeriodicString applies the periodic-function theorem
// L{f}(s) = (1/(1-exp(-p*s))) * integral_0^p e^(-s*t) f(t) dt.
func LaplacePeriodicString(expr, timeVar, transformVar, periodExpr string) (string, error) {
	timeVar = normalizeStandaloneVariable(timeVar, "t")
	transformVar = normalizeStandaloneVariable(transformVar, "s")
	if timeVar == transformVar {
		return "", fmt.Errorf("laplace_periodic: the time variable and the transform variable are both %s", timeVar)
	}

	periodAST, err := parseStandaloneExpr(periodExpr)
	if err != nil {
		return "", err
	}
	periodAST = normalizeStandaloneExpr(periodAST, timeVar)
	if containsVariable(periodAST, timeVar) {
		return "", fmt.Errorf("laplace_periodic period must be constant with respect to %s", timeVar)
	}
	if containsVariable(periodAST, transformVar) {
		return "", fmt.Errorf("laplace_periodic period must be independent of %s", transformVar)
	}
	periodText := simplifyStandaloneFormattedExpr(periodAST, timeVar)

	parsedExpr, err := parseStandaloneExpr(expr)
	if err != nil {
		return "", err
	}
	parsedExpr = normalizeStandaloneExpr(parsedExpr, timeVar)
	if containsVariable(parsedExpr, transformVar) {
		return "", fmt.Errorf("laplace_periodic expr must be independent of %s", transformVar)
	}
	if !containsVariable(parsedExpr, timeVar) {
		constText := simplifyStandaloneFormattedExpr(parsedExpr, timeVar)
		if constText == "1" {
			return "1/" + transformVar, nil
		}
		return normalizeSeriesSigns("((" + constText + "))/(" + transformVar + ")"), nil
	}
	if laplacePeriodicDirectSupported(parsedExpr, timeVar, periodAST) {
		out, derr := laplaceExprString(parsedExpr, timeVar, transformVar)
		if derr == nil {
			parsedOut, perr := parseStandaloneExpr(out)
			if perr == nil {
				return simplifyStandaloneFormattedExpr(parsedOut, transformVar), nil
			}
			return out, nil
		}
	}

	if holdsCases(parsedExpr) {
		return laplacePeriodicByIntegral(expr, timeVar, transformVar, periodAST)
	}

	integrand := "exp(-(" + transformVar + ")*" + timeVar + ")*(" + expr + ")"
	intText := ""
	primitive, intErr := integrateStringSentinel(integrand, timeVar)
	if intErr == nil && strings.TrimSpace(primitive) != "" && primitive != "Non-elementary integral" {
		upperText, uerr := substituteSingleVarIntoString(primitive, timeVar, cloneExprAST(periodAST))
		lowerText, lerr := substituteSingleVarIntoString(primitive, timeVar, zeroExprAST())
		if uerr == nil && lerr == nil {
			intText = normalizeSeriesSigns("((" + upperText + ")-(" + lowerText + "))")
		}
	}
	if strings.TrimSpace(intText) == "" {
		if out, err := laplacePeriodicByIntegral(expr, timeVar, transformVar, periodAST); err == nil {
			return out, nil
		}
		intText = "int(" + integrand + ", " + timeVar + ", 0, " + periodText + ")"
	}
	return normalizeSeriesSigns("((" + intText + "))/((1 - exp(-(" + periodText + ")*" + transformVar + ")))"), nil
}

func laplacePeriodicDirectSupported(expr ast.Expr, timeVar string, periodAST ast.Expr) bool {
	if expr == nil || expr.IsZero() {
		return true
	}
	if !containsVariable(expr, timeVar) {
		return true
	}
	switch n := expr.(type) {
	case *ast.UnaryExpr:
		if n == nil {
			return false
		}
		switch n.Op {
		case ast.UnaryPlus, ast.UnaryMinus:
			return laplacePeriodicDirectSupported(n.Expr, timeVar, periodAST)
		default:
			return false
		}
	case *ast.BinaryExpr:
		if n == nil {
			return false
		}
		switch n.Op {
		case ast.BinaryAdd, ast.BinarySub:
			return laplacePeriodicDirectSupported(n.Left, timeVar, periodAST) &&
				laplacePeriodicDirectSupported(n.Right, timeVar, periodAST)
		case ast.BinaryMul:
			factors := flattenMul(n)
			constFactors := make([]ast.Expr, 0, len(factors))
			depFactors := make([]ast.Expr, 0, len(factors))
			for _, factor := range factors {
				if containsVariable(factor, timeVar) {
					depFactors = append(depFactors, factor)
				} else {
					constFactors = append(constFactors, factor)
				}
			}
			return len(depFactors) > 0 && len(constFactors) > 0 &&
				laplacePeriodicDirectSupported(rebuildMul(depFactors), timeVar, periodAST)
		}
	}
	arg, kind, ok := matchTrigHyperbolicCall(expr, timeVar)
	if !ok || (kind != "sin" && kind != "cos") {
		return false
	}
	a, b, ok := affineCoeff(arg, timeVar)
	if !ok || a == nil || a.Sign() == 0 || b == nil || b.Sign() != 0 {
		return false
	}
	return laplacePeriodicMatchesTrigPeriod(periodAST, a)
}

func laplacePeriodicMatchesTrigPeriod(periodAST ast.Expr, freq *big.Rat) bool {
	if freq == nil || freq.Sign() == 0 {
		return false
	}
	periodPiCoeff, ok := laplacePeriodicPiMultiple(periodAST)
	if !ok || periodPiCoeff.Sign() <= 0 {
		return false
	}
	fundamentalPiCoeff := new(big.Rat).Quo(big.NewRat(2, 1), new(big.Rat).Abs(new(big.Rat).Set(freq)))
	ratio := new(big.Rat).Quo(new(big.Rat).Set(periodPiCoeff), fundamentalPiCoeff)
	return ratio.IsInt() && ratio.Sign() > 0
}

func laplacePeriodicPiMultiple(expr ast.Expr) (*big.Rat, bool) {
	a, b, ok := affineCoeff(expr, "pi")
	if !ok || a == nil || b == nil || b.Sign() != 0 {
		return nil, false
	}
	return a, true
}

// LaplaceTransformDerivativeOperatorString applies
// L^{-1}{d^n/ds^n F(s)} = (-t)^n f(t).
//
// timeVar is the variable of the answer, named as in InverseLaplaceMethodString.
func LaplaceTransformDerivativeOperatorString(expr, transformVar, timeVar, orderExpr string) (string, error) {
	transformVar = normalizeStandaloneVariable(transformVar, "s")
	timeVar, err := transformOutputVariable("laplace_transform_derivative", "time variable", timeVar, "t", transformVar, expr)
	if err != nil {
		return "", err
	}

	order := 1
	if strings.TrimSpace(orderExpr) != "" {
		parsedOrder, err := parseNonNegativeIntExpr(orderExpr, "transform derivative order")
		if err != nil {
			return "", err
		}
		order = parsedOrder
	}
	parsed, err := parseStandaloneExpr(expr)
	if err != nil {
		return "", err
	}
	parsed = normalizeStandaloneExpr(parsed, transformVar)
	return inverseLaplaceTransformDerivativeFromBase(parsed, transformVar, timeVar, order)
}

// LaplaceTransformIntegralOperatorString applies
// L^{-1}{integral_s^inf F(sigma) d sigma} = f(t)/t.
//
// timeVar is the variable of the answer, named as in InverseLaplaceMethodString.
func LaplaceTransformIntegralOperatorString(expr, transformVar, timeVar string) (string, error) {
	transformVar = normalizeStandaloneVariable(transformVar, "s")
	timeVar, err := transformOutputVariable("laplace_transform_integral", "time variable", timeVar, "t", transformVar, expr)
	if err != nil {
		return "", err
	}

	parsed, err := parseStandaloneExpr(expr)
	if err != nil {
		return "", err
	}
	parsed = normalizeStandaloneExpr(parsed, transformVar)
	return inverseLaplaceTransformIntegralFromBase(parsed, transformVar, timeVar)
}

func laplaceDeltaRule(expr ast.Expr, timeVar, transformVar string) (string, bool) {
	// Ferratica-xxn1u: an impulse left of the origin is outside [0, oo), and a scaled
	// argument carries 1/|a| (laplace_step_xxn1u.go).
	return laplaceImpulseTransform(expr, timeVar, transformVar)
}

func inverseLaplaceDistributionShift(expr ast.Expr, transformVar, timeVar string) (string, bool, error) {
	shift, remaining, ok := peelNegativeExponentialFactorExtended(expr, transformVar)
	if !ok {
		return "", false, nil
	}
	// Only a rational function has a polynomial part in the transform variable; see
	// inverseLaplaceRational for what happens to a transcendental otherwise.
	if !exprRationalInVariable(remaining, transformVar) {
		return "", false, nil
	}
	rf, _, err := parseStandaloneRational(ast.Format(remaining), transformVar)
	if err != nil {
		return "", false, nil
	}
	pf, err := FullPartialFraction(rf, transformVar)
	if err != nil || pf == nil || pf.PolynomialPart == nil || normalizePolyOverFieldInput(pf.PolynomialPart).IsZero() {
		return "", false, err
	}

	distOut, err := polynomialPartToDistributionString(pf.PolynomialPart, transformVar, timeVar, shift)
	if err != nil {
		return "", true, err
	}
	properExpr := partialFractionProperExprString(pf)
	if strings.TrimSpace(properExpr) == "" {
		return distOut, true, nil
	}
	properAST, err := parseStandaloneExpr(properExpr)
	if err != nil {
		return "", true, err
	}
	properAST = normalizeStandaloneExpr(properAST, transformVar)
	base, err := inverseLaplaceExprString(properAST, transformVar, timeVar)
	if err != nil {
		return "", true, err
	}
	shiftedTime, err := substituteVarRawString(base, timeVar, ast.NewSub(ast.NewVariable(timeVar), cloneExprAST(shift)), timeVar)
	if err != nil {
		return "", true, err
	}
	shiftText := simplifyStandaloneFormattedExpr(shift, transformVar)
	step := "heaviside(" + timeVar + " - " + shiftText + ")"
	shiftedOut := step + "*(" + shiftedTime + ")"
	return addOutputTermsRaw(distOut, shiftedOut), true, nil
}

func inverseLaplaceTransformDerivativeRule(expr ast.Expr, transformVar, timeVar string) (string, bool, error) {
	call, ok := expr.(*ast.CallExpr)
	if !ok || call == nil || call.Callee == nil {
		return "", false, nil
	}
	if strings.ToLower(strings.TrimSpace(call.Callee.Name)) != "diff" {
		return "", false, nil
	}
	if len(call.Args) != 2 && len(call.Args) != 3 {
		return "", false, nil
	}
	sym, ok := call.Args[1].(*ast.Symbol)
	if !ok || sym == nil || sym.Name != transformVar {
		return "", false, nil
	}
	order := 1
	if len(call.Args) == 3 {
		r, ok := evalNumericRat(call.Args[2])
		if !ok || !rationalIsPositiveInt(r) {
			return "", false, nil
		}
		order = int(r.Num().Int64())
	}
	out, err := inverseLaplaceTransformDerivativeFromBase(call.Args[0], transformVar, timeVar, order)
	return out, true, err
}

func inverseLaplaceTransformDerivativeFromBase(base ast.Expr, transformVar, timeVar string, order int) (string, error) {
	if order < 0 {
		return "", fmt.Errorf("transform derivative order must be nonnegative")
	}
	baseOut, err := inverseLaplaceExprString(base, transformVar, timeVar)
	if err != nil {
		return "", err
	}
	if order == 0 {
		return baseOut, nil
	}
	factor := powerExpr(timeVar, order)
	out := factor + "*(" + baseOut + ")"
	if factor == "1" {
		out = baseOut
	}
	if order%2 == 1 {
		return "-(" + out + ")", nil
	}
	return out, nil
}

func inverseLaplaceTransformIntegralRule(expr ast.Expr, transformVar, timeVar string) (string, bool, error) {
	call, ok := expr.(*ast.CallExpr)
	if !ok || call == nil || call.Callee == nil || len(call.Args) != 1 {
		return "", false, nil
	}
	name := strings.ToLower(strings.TrimSpace(call.Callee.Name))
	if name != "laplace_transform_integral" && name != "laplace_integral_transform" {
		return "", false, nil
	}
	out, err := inverseLaplaceTransformIntegralFromBase(call.Args[0], transformVar, timeVar)
	return out, true, err
}

func inverseLaplaceTransformIntegralFromBase(base ast.Expr, transformVar, timeVar string) (string, error) {
	baseOut, err := inverseLaplaceExprString(base, transformVar, timeVar)
	if err != nil {
		return "", err
	}
	return "((" + baseOut + "))/(" + timeVar + ")", nil
}

func polynomialPartToDistributionString(poly *PolyOverField, _ string, timeVar string, shift ast.Expr) (string, error) {
	poly = normalizePolyOverFieldInput(poly)
	if poly.IsZero() {
		return "0", nil
	}
	terms := make([]string, 0, 4)
	for term := poly.Head; term != nil; term = term.Next {
		piece, err := distributionTermString(term.Coeff, term.Exp, timeVar, shift)
		if err != nil {
			return "", err
		}
		terms = append(terms, piece)
	}
	if poly.Const != nil && !poly.Const.IsZero() {
		piece, err := distributionTermString(poly.Const, 0, timeVar, shift)
		if err != nil {
			return "", err
		}
		terms = append(terms, piece)
	}
	if len(terms) == 0 {
		return "0", nil
	}
	out := terms[0]
	for i := 1; i < len(terms); i++ {
		var err error
		out, err = addStandaloneStrings(out, terms[i], timeVar)
		if err != nil {
			return "", err
		}
	}
	return out, nil
}

func distributionTermString(coeff *RationalFunc, order int, timeVar string, shift ast.Expr) (string, error) {
	baseArg := timeVar
	if shift != nil && !isZeroStandaloneExpr(shift) {
		shiftText := simplifyStandaloneFormattedExpr(shift, timeVar)
		baseArg = timeVar + " - " + shiftText
	}
	base := impulseHead + "(" + baseArg + ")"
	if order > 0 {
		base = "diff(" + base + ", " + timeVar + ", " + fmt.Sprintf("%d", order) + ")"
	}
	if coeff == nil || coeff.IsZero() {
		return "0", nil
	}
	coeffText := coeff.String()
	switch coeffText {
	case "1":
		return base, nil
	case "-1":
		return "-(" + base + ")", nil
	default:
		return "(" + coeffText + ")*(" + base + ")", nil
	}
}

func partialFractionProperExprString(pf *PartialFractionResult) string {
	if pf == nil {
		return ""
	}
	parts := make([]string, 0, len(pf.Terms))
	for _, term := range pf.Terms {
		for idx, num := range term.Numerators {
			if num == nil || normalizePolyOverFieldInput(num).IsZero() {
				continue
			}
			denText := term.Denominator.String()
			if idx+1 > 1 {
				denText = addPowerStandalone("("+denText+")", idx+1)
			}
			parts = append(parts, "("+num.String()+")/("+denText+")")
		}
	}
	return strings.Join(parts, " + ")
}

func addOutputTermsRaw(left, right string) string {
	left = strings.TrimSpace(left)
	right = strings.TrimSpace(right)
	switch {
	case left == "":
		return right
	case right == "":
		return left
	case strings.HasPrefix(right, "-"):
		return left + " - " + strings.TrimPrefix(right, "-")
	default:
		return left + " + " + right
	}
}

func isZeroStandaloneExpr(expr ast.Expr) bool {
	if expr == nil {
		return true
	}
	r, ok := evalNumericRat(expr)
	return ok && r != nil && r.Sign() == 0
}
