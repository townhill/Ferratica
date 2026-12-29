package polynomial

import (
	"ferratica/ast"
	"fmt"
	"math/big"
	"strings"
)

// LaplaceString computes a supported symbolic one-sided Laplace transform.
//
// expr is a function of timeVar ("" means t). transformVar is the variable of the answer: ""
// means s, or the first of s1, s2, ... when expr contains s as a parameter, and a name that is
// given must not occur in expr (transformOutputVariable).
//
// An answer that the rules of laplace_rules.go find is returned when it needs nothing of the parameters;
// LaplaceWithConditions gives the others too, and the region of every new answer.
func LaplaceString(expr, timeVar, transformVar string) (string, error) {
	out, err := laplaceTables(expr, timeVar, transformVar)
	if err == nil {
		return out, nil
	}
	res, rulesErr := LaplaceWithConditions(expr, timeVar, transformVar)
	if rulesErr != nil {
		return "", rulesErr
	}
	parsed, err := parseStandaloneExpr(expr)
	if err != nil {
		return "", err
	}
	for _, c := range res.Conditions {
		if symbols, _, symErr := ExprSymbolsString(strings.NewReplacer("<", "+", ">", "+", "=", "+", "!", "+").Replace(c)); symErr != nil || len(symbols) != 1 || containsVariable(parsed, symbols[0]) {
			return "", declineCommand("the transform is known for %s only", strings.Join(res.Conditions, " and "))
		}
	}
	return res.Result, nil
}

// laplaceTables is the transform by the tables and rules of this file.
func laplaceTables(expr, timeVar, transformVar string) (string, error) {
	timeVar = normalizeStandaloneVariable(timeVar, "t")
	transformVar, err := transformOutputVariable("laplace", "transform variable", transformVar, "s", timeVar, expr)
	if err != nil {
		return "", err
	}

	parsed, err := parseStandaloneExpr(expr)
	if err != nil {
		return "", err
	}
	if holdsCases(parsed) {
		return laplaceByCases(parsed, timeVar, transformVar)
	}
	raw := parsed
	parsed = normalizeStandaloneExpr(parsed, timeVar)
	out, err := laplaceExprString(parsed, timeVar, transformVar)
	if err != nil {
		if sum, ok := laplaceTermByTerm(raw, timeVar, transformVar); ok {
			return sum, nil
		}
		if e, ok := stepsAsCases(raw, "abs", "sign", "max", "min", "heaviside"); ok {
			if byCases, casesErr := laplaceByCases(e, timeVar, transformVar); casesErr == nil {
				return byCases, nil
			}
		}
		return "", err
	}
	out = normalizeLaplaceRepeatedDenominatorDisplay(out, transformVar)
	// Ferratica-xxn1u: a generated name (t1, cexp2) must never reach the caller.
	if err := laplaceCheckAnswerSymbols(out, []ast.Expr{raw, parsed}, transformVar); err != nil {
		return "", err
	}
	return out, nil
}

// laplaceTermByTerm adds the transforms of the terms of a sum, each with every route: an impulse has no
// transform by cases, and a step at 2*pi no other.
func laplaceTermByTerm(e ast.Expr, timeVar, transformVar string) (string, bool) {
	terms := dsolveAdditiveTermsAST(e)
	if len(terms) < 2 {
		return "", false
	}
	signed := make([]dsSigned, len(terms))
	for i, term := range terms {
		if minus, ok := term.(*ast.UnaryExpr); ok && minus.Op == ast.UnaryMinus {
			signed[i].negative, term = true, minus.Expr
		}
		text, err := laplaceTables(ast.Format(term), timeVar, transformVar)
		if err != nil {
			return "", false
		}
		if e, err := parseStandaloneExpr(text); err != nil {
			return "", false
		} else if len(dsolveAdditiveTermsAST(e)) > 1 && signed[i].negative || strings.HasPrefix(text, "-") {
			text = "(" + text + ")"
		}
		signed[i].body = text
	}
	return dsSignedSum(signed), true
}

// InverseLaplaceString computes a supported symbolic inverse one-sided Laplace transform.
func InverseLaplaceString(expr, transformVar, timeVar string) (string, error) {
	return InverseLaplaceMethodString(expr, transformVar, timeVar, "auto")
}

// InverseLaplaceMethodString computes a supported symbolic inverse one-sided
// Laplace transform and allows explicit routing hints such as "auto" or "residue".
//
// expr is a function of transformVar ("" means s). timeVar is the variable of the answer: ""
// means t, or the first of t1, t2, ... when expr contains t as a parameter, and a name that is
// given must not occur in expr (transformOutputVariable).
//
// An answer that the rules of laplace_inverse_rules.go find is returned when it needs no condition.
func InverseLaplaceMethodString(expr, transformVar, timeVar, method string) (string, error) {
	out, err := inverseLaplaceTables(expr, transformVar, timeVar, method)
	if m := strings.ToLower(strings.TrimSpace(method)); err == nil || m != "" && m != "auto" {
		return out, err
	}
	transformVar = normalizeStandaloneVariable(transformVar, "s")
	timeVar, nameErr := transformOutputVariable("inverse_laplace", "time variable", timeVar, "t", transformVar, expr)
	parsed, parseErr := parseStandaloneExpr(expr)
	if nameErr != nil || parseErr != nil {
		return "", err
	}
	if !exprRationalInVariable(parsed, transformVar) {
		if res, ok := inverseLaplaceByRules(parsed, transformVar, timeVar); ok && len(res.Conditions) == 0 {
			return res.Result, nil
		}
	}
	return "", declineCommand("%s", err.Error())
}

// inverseLaplaceTables is the inverse by the tables and rules of this file.
func inverseLaplaceTables(expr, transformVar, timeVar, method string) (string, error) {
	transformVar = normalizeStandaloneVariable(transformVar, "s")
	timeVar, err := transformOutputVariable("inverse_laplace", "time variable", timeVar, "t", transformVar, expr)
	if err != nil {
		return "", err
	}

	parsed, err := parseStandaloneExpr(expr)
	if err != nil {
		return "", err
	}
	parsed = normalizeStandaloneExpr(parsed, transformVar)
	switch strings.ToLower(strings.TrimSpace(method)) {
	case "", "auto":
		return inverseLaplaceExprString(parsed, transformVar, timeVar)
	case "residue":
		return inverseLaplaceResidueExprString(parsed, transformVar, timeVar)
	default:
		return "", fmt.Errorf("unsupported inverse_laplace method %q", method)
	}
}

func laplaceExprString(expr ast.Expr, timeVar, transformVar string) (string, error) {
	if expr == nil || expr.IsZero() {
		return "0", nil
	}
	if !containsVariable(expr, timeVar) {
		return normalizeSeriesSigns("(" + simplifyStandaloneFormattedExpr(expr, timeVar) + ")/(" + transformVar + ")"), nil
	}

	if out, ok, err := laplaceAdditive(expr, timeVar, transformVar); ok {
		return out, err
	}
	// Ferratica-xxn1u: steps and absolute values are first reduced to their values on
	// t > 0; the shift theorem below then sees only H(t-c) with c > 0.
	if out, ok, err := laplaceStepSupportRule(expr, timeVar, transformVar); ok {
		return out, err
	}
	if out, ok, err := laplaceAbsRule(expr, timeVar, transformVar); ok {
		return out, err
	}
	if out, ok := laplaceDeltaRule(expr, timeVar, transformVar); ok {
		return out, nil
	}
	if out, ok := laplaceImpulseProduct(expr, timeVar, transformVar); ok {
		return out, nil
	}
	if out, ok, err := laplaceTimeShift(expr, timeVar, transformVar); ok {
		return out, err
	}
	if out, ok, err := laplaceDerivativeRule(expr, timeVar, transformVar); ok {
		return out, err
	}
	if out, ok, err := laplaceIntegralRule(expr, timeVar, transformVar); ok {
		return out, err
	}
	if out, ok, err := laplaceConvolutionRule(expr, timeVar, transformVar); ok {
		return out, err
	}
	if out, ok, err := laplaceConstantFactor(expr, timeVar, transformVar); ok {
		return out, err
	}
	if out, ok, err := laplaceExponentialShift(expr, timeVar, transformVar); ok {
		return out, err
	}
	if out, ok, err := laplaceTimeMultiplication(expr, timeVar, transformVar); ok {
		return out, err
	}
	if out, ok := laplaceTable(expr, timeVar, transformVar); ok {
		return out, nil
	}
	if out, ok := laplaceSpecialTable(expr, timeVar, transformVar); ok {
		return out, nil
	}
	if out, ok := laplaceAbstractFunction(expr, timeVar, transformVar); ok {
		return out, nil
	}
	if out, ok, err := laplaceCanonicalRationalRule(expr, timeVar, transformVar); ok {
		return out, err
	}
	if minus, ok := expr.(*ast.UnaryExpr); ok && minus.Op == ast.UnaryMinus {
		out, err := laplaceExprString(minus.Expr, timeVar, transformVar)
		if err != nil {
			return "", err
		}
		return "-(" + out + ")", nil
	}
	return "", fmt.Errorf("laplace currently supports linear combinations of tables, shifts, t-multiplication, supported derivative/integral/convolution forms, and simple abstract calls")
}

func inverseLaplaceExprString(expr ast.Expr, transformVar, timeVar string) (string, error) {
	if expr == nil || expr.IsZero() {
		return "0", nil
	}

	if out, ok, err := inverseLaplaceAdditive(expr, transformVar, timeVar); ok {
		return out, err
	}
	if out, ok, err := inverseLaplaceDistributionShift(expr, transformVar, timeVar); ok {
		return out, err
	}
	if out, ok, err := inverseLaplaceTransformDerivativeRule(expr, transformVar, timeVar); ok {
		return out, err
	}
	if out, ok, err := inverseLaplaceTransformIntegralRule(expr, transformVar, timeVar); ok {
		return out, err
	}
	if out, ok := inverseLaplaceAbstractTransform(expr, transformVar, timeVar); ok {
		return out, nil
	}
	if out, ok, err := inverseLaplaceTimeShift(expr, transformVar, timeVar); ok {
		return out, err
	}
	if out, ok, err := inverseLaplaceConstantFactor(expr, transformVar, timeVar); ok {
		return out, err
	}
	if out, ok, err := inverseLaplaceGammaPower(expr, transformVar, timeVar); ok {
		return out, err
	}
	if out, ok := inverseLaplaceLinearPower(expr, transformVar, timeVar); ok {
		return out, nil
	}
	if out, ok, err := inverseLaplaceRational(expr, transformVar, timeVar); ok {
		return out, err
	}
	if out, ok, err := inverseLaplaceQuadratic(expr, transformVar, timeVar); ok {
		return out, err
	}
	return "", fmt.Errorf("inverse_laplace currently supports supported tables, rational functions, Gamma/s^a power laws, abstract transform symbols, and exp(-a*s) shifts")
}

func laplaceAdditive(expr ast.Expr, timeVar, transformVar string) (string, bool, error) {
	bin, ok := expr.(*ast.BinaryExpr)
	if !ok || bin == nil {
		return "", false, nil
	}
	if bin.Op != ast.BinaryAdd && bin.Op != ast.BinarySub {
		return "", false, nil
	}
	left, err := laplaceExprString(bin.Left, timeVar, transformVar)
	if err != nil {
		return "", true, err
	}
	right, err := laplaceExprString(bin.Right, timeVar, transformVar)
	if err != nil {
		return "", true, err
	}
	if bin.Op == ast.BinaryAdd {
		out, err := addStandaloneStrings(left, right, transformVar)
		return out, true, err
	}
	out, err := subtractStandaloneStrings(left, right, transformVar)
	return out, true, err
}

func inverseLaplaceAdditive(expr ast.Expr, transformVar, timeVar string) (string, bool, error) {
	bin, ok := expr.(*ast.BinaryExpr)
	if !ok || bin == nil {
		return "", false, nil
	}
	if bin.Op != ast.BinaryAdd && bin.Op != ast.BinarySub {
		return "", false, nil
	}
	left, err := inverseLaplaceExprString(bin.Left, transformVar, timeVar)
	if err != nil {
		return "", true, err
	}
	right, err := inverseLaplaceExprString(bin.Right, transformVar, timeVar)
	if err != nil {
		return "", true, err
	}
	if bin.Op == ast.BinaryAdd {
		out, err := addTimeDomainOutputStrings(left, right, timeVar)
		return out, true, err
	}
	out, err := subtractTimeDomainOutputStrings(left, right, timeVar)
	return out, true, err
}

func laplaceConstantFactor(expr ast.Expr, timeVar, transformVar string) (string, bool, error) {
	factors := flattenMul(expr)
	if len(factors) <= 1 {
		return "", false, nil
	}
	constFactors := make([]ast.Expr, 0, len(factors))
	depFactors := make([]ast.Expr, 0, len(factors))
	for _, factor := range factors {
		if containsVariable(factor, timeVar) {
			depFactors = append(depFactors, factor)
		} else {
			constFactors = append(constFactors, factor)
		}
	}
	if len(constFactors) == 0 || len(depFactors) == 0 {
		return "", false, nil
	}
	constExpr := rebuildMul(constFactors)
	depExpr := rebuildMul(depFactors)
	base, err := laplaceExprString(depExpr, timeVar, transformVar)
	if err != nil {
		return "", true, err
	}
	constText := simplifyStandaloneFormattedExpr(constExpr, timeVar)
	out, err := multiplyStandaloneStrings(constText, base, transformVar)
	return out, true, err
}

func inverseLaplaceConstantFactor(expr ast.Expr, transformVar, timeVar string) (string, bool, error) {
	factors := flattenMul(expr)
	if len(factors) <= 1 {
		return "", false, nil
	}
	constFactors := make([]ast.Expr, 0, len(factors))
	depFactors := make([]ast.Expr, 0, len(factors))
	for _, factor := range factors {
		if containsVariable(factor, transformVar) {
			depFactors = append(depFactors, factor)
		} else {
			constFactors = append(constFactors, factor)
		}
	}
	if len(constFactors) == 0 || len(depFactors) == 0 {
		return "", false, nil
	}
	constExpr := rebuildMul(constFactors)
	depExpr := rebuildMul(depFactors)
	base, err := inverseLaplaceExprString(depExpr, transformVar, timeVar)
	if err != nil {
		return "", true, err
	}
	constText := simplifyStandaloneFormattedExpr(constExpr, transformVar)
	out, err := multiplyTimeDomainOutputStrings(constText, base, timeVar)
	return out, true, err
}

func laplaceExponentialShift(expr ast.Expr, timeVar, transformVar string) (string, bool, error) {
	shift, remaining, ok := peelExponentialFactor(expr, timeVar)
	if !ok || remaining == nil {
		return "", false, nil
	}
	base, err := laplaceExprString(remaining, timeVar, transformVar)
	if err != nil {
		return "", true, err
	}
	out, err := substituteVarString(base, transformVar, ast.NewSub(ast.NewVariable(transformVar), cloneExprAST(shift)), transformVar)
	return out, true, err
}

func laplaceTimeMultiplication(expr ast.Expr, timeVar, transformVar string) (string, bool, error) {
	power, remaining, ok := peelTimePowerFactor(expr, timeVar)
	if !ok {
		return "", false, nil
	}
	base, err := laplaceExprString(remaining, timeVar, transformVar)
	if err != nil {
		return "", true, err
	}
	out, err := differentiateTransformString(base, transformVar, power)
	if err != nil {
		return "", true, err
	}
	if power%2 == 1 {
		out, err = scaleStandaloneString(out, big.NewRat(-1, 1), transformVar)
		if err != nil {
			return "", true, err
		}
	}
	return out, true, nil
}

func laplaceTimeShift(expr ast.Expr, timeVar, transformVar string) (string, bool, error) {
	shift, shiftedExpr, ok := matchUnitStepShiftedExpression(expr, timeVar)
	if !ok {
		return "", false, nil
	}
	base, err := laplaceExprString(shiftedExpr, timeVar, transformVar)
	if err != nil {
		return "", true, err
	}
	shiftText := simplifyStandaloneFormattedExpr(shift, timeVar)
	expFactor := "exp((-" + shiftText + ")*" + transformVar + ")"
	// Keep the first-shifting theorem visible as exp(-a*s) F(s).  Passing this
	// through the generic standalone multiplier can algebraically bury the
	// exponential in the denominator, which is correct but loses transform
	// structure needed by downstream display and tests.
	return expFactor + "*(" + base + ")", true, nil
}

func inverseLaplaceTimeShift(expr ast.Expr, transformVar, timeVar string) (string, bool, error) {
	shift, remaining, ok := peelNegativeExponentialFactorExtended(expr, transformVar)
	if !ok {
		return "", false, nil
	}
	base, err := inverseLaplaceExprString(remaining, transformVar, timeVar)
	if err != nil {
		return "", true, err
	}
	shiftText := simplifyStandaloneFormattedExpr(shift, transformVar)
	shiftedTime, err := substituteVarRawString(base, timeVar, ast.NewSub(ast.NewVariable(timeVar), cloneExprAST(shift)), timeVar)
	if err != nil {
		return "", true, err
	}
	step := "heaviside(" + timeVar + " - " + shiftText + ")"
	out, err := multiplyTimeDomainOutputStrings(step, shiftedTime, timeVar)
	return out, true, err
}

func laplaceDerivativeRule(expr ast.Expr, timeVar, transformVar string) (string, bool, error) {
	base, order, ok := matchDiffCall(expr, timeVar)
	if !ok {
		return "", false, nil
	}
	baseTransform, err := laplaceExprString(base, timeVar, transformVar)
	if err != nil {
		return "", true, err
	}
	main := baseTransform
	if order > 0 {
		pow := transformVar
		if order > 1 {
			pow = addPowerStandalone(transformVar, order)
		}
		main, err = multiplyStandaloneStrings(pow, baseTransform, transformVar)
		if err != nil {
			return "", true, err
		}
	}
	result := main
	for k := 0; k < order; k++ {
		initValue, ierr := laplaceInitialValue(base, timeVar, k)
		if ierr != nil {
			return "", true, ierr
		}
		term := initValue
		power := order - 1 - k
		if power > 0 {
			pow := transformVar
			if power > 1 {
				pow = addPowerStandalone(transformVar, power)
			}
			term, ierr = multiplyStandaloneStrings(pow, initValue, transformVar)
			if ierr != nil {
				return "", true, ierr
			}
		}
		result, err = subtractStandaloneStrings(result, term, transformVar)
		if err != nil {
			return "", true, err
		}
	}
	return result, true, nil
}

func laplaceIntegralRule(expr ast.Expr, timeVar, transformVar string) (string, bool, error) {
	integrand, localVar, ok := matchIntegralZeroToVar(expr, timeVar)
	if !ok {
		return "", false, nil
	}
	base, err := laplaceExprString(integrand, localVar, transformVar)
	if err != nil {
		return "", true, err
	}
	return normalizeSeriesSigns("(" + base + ")/(" + transformVar + ")"), true, nil
}

func laplaceConvolutionRule(expr ast.Expr, timeVar, transformVar string) (string, bool, error) {
	left, right, localVar, ok := matchConvolutionCall(expr, timeVar)
	if !ok {
		return "", false, nil
	}
	leftLaplace, err := laplaceExprString(left, localVar, transformVar)
	if err != nil {
		return "", true, err
	}
	rightLaplace, err := laplaceExprString(right, timeVar, transformVar)
	if err != nil {
		return "", true, err
	}
	out, err := multiplyStandaloneStrings(leftLaplace, rightLaplace, transformVar)
	return out, true, err
}

func laplaceTable(expr ast.Expr, timeVar, transformVar string) (string, bool) {
	if power, ok := matchPowerOfVariable(expr, timeVar); ok {
		if power.Sign() == 0 {
			return "1/" + transformVar, true
		}
		if rationalIsNonNegativeInteger(power) {
			n := int(power.Num().Int64())
			num := factorialBig(n)
			denPower := n + 1
			if denPower == 1 {
				return num.String() + "/" + transformVar, true
			}
			return "(" + num.String() + ")/(" + addPowerStandalone(transformVar, denPower) + ")", true
		}
		if power.Cmp(big.NewRat(-1, 1)) > 0 {
			return "Gamma((" + power.RatString() + ")+1)/(" + rationalPowerText(transformVar, new(big.Rat).Add(new(big.Rat).Set(power), big.NewRat(1, 1))) + ")", false
		}
	}

	if shift, constant, ok := matchExpLinearExpr(expr, timeVar); ok {
		kernel := ast.NewDiv(oneExprAST(), ast.NewSub(ast.NewVariable(transformVar), cloneExprAST(shift)))
		if affineExprIsZero(constant, timeVar) {
			return simplifyStandaloneFormattedExpr(kernel, transformVar), true
		}
		return simplifyStandaloneFormattedExpr(
			ast.NewMul(ast.NewCall("exp", cloneExprAST(constant)), kernel),
			transformVar,
		), true
	}

	if arg, kind, ok := matchTrigHyperbolicCall(expr, timeVar); ok {
		a, b, okAffine := affineExpr(arg, timeVar)
		if !okAffine || affineExprIsZero(a, timeVar) || !affineExprIsZero(b, timeVar) {
			return "", false
		}
		two := ast.NewNumberLiteral(big.NewRat(2, 1))
		sSquared := ast.NewPower(ast.NewVariable(transformVar), cloneExprAST(two))
		aSquared := ast.NewPower(cloneExprAST(a), cloneExprAST(two))
		var numer ast.Expr
		var denom ast.Expr
		switch kind {
		case "sin":
			numer = cloneExprAST(a)
			denom = ast.NewAdd(sSquared, aSquared)
		case "cos":
			numer = ast.NewVariable(transformVar)
			denom = ast.NewAdd(sSquared, aSquared)
		case "sinh":
			numer = cloneExprAST(a)
			denom = ast.NewSub(sSquared, aSquared)
		case "cosh":
			numer = ast.NewVariable(transformVar)
			denom = ast.NewSub(sSquared, aSquared)
		}
		return simplifyStandaloneFormattedExpr(ast.NewDiv(numer, denom), transformVar), true
	}

	if shift, ok := matchUnitStep(expr, timeVar); ok {
		shiftText := simplifyStandaloneFormattedExpr(shift, timeVar)
		return "exp(-(" + shiftText + ")*" + transformVar + ")/(" + transformVar + ")", true
	}
	return "", false
}

func laplaceAbstractFunction(expr ast.Expr, timeVar, transformVar string) (string, bool) {
	call, ok := expr.(*ast.CallExpr)
	if !ok || call == nil || call.Callee == nil || len(call.Args) != 1 {
		return "", false
	}
	name := strings.ToLower(strings.TrimSpace(call.Callee.Name))
	switch name {
	case "u", "step", "heaviside", "sin", "cos", "sinh", "cosh", "exp", "sqrt", "log", "ln", "diff", "int", "integral", "conv", "convolution":
		return "", false
	}
	arg, ok := call.Args[0].(*ast.Symbol)
	if !ok || arg == nil || arg.Name != timeVar {
		return "", false
	}
	// Ferratica-xxn1u: L_f(s) names the transform of an unknown f only.
	if transformKnowsFunction(call.Callee.Name) {
		return "", false
	}
	return "L_" + call.Callee.Name + "(" + transformVar + ")", true
}

func inverseLaplaceAbstractTransform(expr ast.Expr, transformVar, timeVar string) (string, bool) {
	call, ok := expr.(*ast.CallExpr)
	if !ok || call == nil || call.Callee == nil || len(call.Args) != 1 {
		return "", false
	}
	arg, ok := call.Args[0].(*ast.Symbol)
	if !ok || arg == nil || arg.Name != transformVar {
		return "", false
	}
	name := call.Callee.Name
	if !strings.HasPrefix(name, "L_") || len(name) <= 2 {
		return "", false
	}
	return name[2:] + "(" + timeVar + ")", true
}

func inverseLaplaceGammaPower(expr ast.Expr, transformVar, timeVar string) (string, bool, error) {
	num, den, ok := asNumeratorDenominator(expr)
	if !ok {
		return "", false, nil
	}
	call, ok := num.(*ast.CallExpr)
	if !ok || call == nil || call.Callee == nil || len(call.Args) != 1 {
		return "", false, nil
	}
	if strings.ToLower(strings.TrimSpace(call.Callee.Name)) != "gamma" {
		return "", false, nil
	}
	powBase, powExp, ok := matchPowerBase(den)
	if !ok {
		return "", false, nil
	}
	sym, ok := powBase.(*ast.Symbol)
	if !ok || sym == nil || sym.Name != transformVar {
		return "", false, nil
	}
	expPlusOne, okRat := evalNumericRat(call.Args[0])
	powerRat, okPow := evalNumericRat(powExp)
	if !okRat || !okPow || expPlusOne == nil || powerRat == nil || expPlusOne.Cmp(powerRat) != 0 {
		return "", false, nil
	}
	exponent := new(big.Rat).Sub(new(big.Rat).Set(powerRat), big.NewRat(1, 1))
	if exponent.Cmp(big.NewRat(-1, 1)) <= 0 {
		return "", true, fmt.Errorf("inverse_laplace Gamma power law requires exponent > -1")
	}
	if exponent.Cmp(big.NewRat(1, 1)) == 0 {
		return timeVar, true, nil
	}
	if exponent.Cmp(big.NewRat(1, 2)) == 0 {
		return "sqrt(" + timeVar + ")", true, nil
	}
	return rationalPowerText(timeVar, exponent), true, nil
}

// exprRationalInVariable reports whether expr is a rational function of the variable: the
// variable occurs only under +, -, *, / and integer powers, never inside a function call, under
// a non-integer power or in an exponent.
func exprRationalInVariable(expr ast.Expr, variable string) bool {
	if expr == nil || !containsVariable(expr, variable) {
		return true
	}
	switch e := expr.(type) {
	case *ast.Symbol:
		return true
	case *ast.UnaryExpr:
		return exprRationalInVariable(e.Expr, variable)
	case *ast.BinaryExpr:
		if e.Op == ast.BinaryPow {
			if _, integer := spSmallInteger(e.Right); !integer {
				return false
			}
			return exprRationalInVariable(e.Left, variable)
		}
		return exprRationalInVariable(e.Left, variable) && exprRationalInVariable(e.Right, variable)
	}
	return false
}

func inverseLaplaceRational(expr ast.Expr, transformVar, timeVar string) (string, bool, error) {
	// parseStandaloneRational builds a differential field: a transcendental such as exp(-s^2)
	// becomes a tower variable, and the partial fractions below would then treat it as a
	// constant coefficient (exp(-s^2) came out as t1*delta(t)). Only a genuine rational function
	// of the transform variable belongs to this route; anything else is not handled here.
	if !exprRationalInVariable(expr, transformVar) {
		return "", false, nil
	}
	rf, _, err := parseStandaloneRational(ast.Format(expr), transformVar)
	if err != nil {
		return "", false, nil
	}
	pf, err := FullPartialFraction(rf, transformVar)
	if err != nil {
		return "", true, err
	}
	if pf == nil {
		return "", true, fmt.Errorf("inverse_laplace failed to decompose rational transform")
	}
	var out string
	if pf.PolynomialPart != nil && !normalizePolyOverFieldInput(pf.PolynomialPart).IsZero() {
		distOut, derr := polynomialPartToDistributionString(pf.PolynomialPart, transformVar, timeVar, nil)
		if derr != nil {
			return "", true, derr
		}
		out = distOut
	}
	for _, term := range pf.Terms {
		for idx, num := range term.Numerators {
			if num == nil || normalizePolyOverFieldInput(num).IsZero() {
				continue
			}
			denText := term.Denominator.String()
			if idx+1 > 1 {
				denText = addPowerStandalone("("+denText+")", idx+1)
			}
			termExpr := "(" + num.String() + ")/(" + denText + ")"
			termOut, err := inverseLaplaceSimpleTerm(termExpr, transformVar, timeVar)
			if err != nil {
				return "", true, err
			}
			if out == "" {
				out = termOut
				continue
			}
			out = addOutputTermsRaw(out, termOut)
		}
	}
	if strings.TrimSpace(out) == "" {
		return "0", true, nil
	}
	return out, true, nil
}

func inverseLaplaceSimpleTerm(expr, transformVar, timeVar string) (string, error) {
	parsed, err := parseStandaloneExpr(expr)
	if err != nil {
		return "", err
	}
	parsed = normalizeStandaloneExpr(parsed, transformVar)
	if out, ok := inverseLaplaceLinearPower(parsed, transformVar, timeVar); ok {
		return out, nil
	}
	if out, ok, err := inverseLaplaceQuadratic(parsed, transformVar, timeVar); ok {
		return out, err
	}
	return "", fmt.Errorf("inverse_laplace term %q is outside the currently supported simple table", expr)
}

func inverseLaplaceLinearPower(expr ast.Expr, transformVar, timeVar string) (string, bool) {
	num, den, ok := asNumeratorDenominator(expr)
	if !ok {
		return "", false
	}
	numRat, ok := evalNumericRat(num)
	if !ok || numRat == nil {
		return "", false
	}
	power := 1
	base := den
	if powBase, powExp, ok := matchPowerBase(den); ok {
		expRat, okExp := evalNumericRat(powExp)
		if !okExp || !rationalIsPositiveInt(expRat) {
			return "", false
		}
		power = int(expRat.Num().Int64())
		base = powBase
	}
	a, b, ok := affineCoeff(base, transformVar)
	if !ok || a.Sign() == 0 {
		return "", false
	}
	scaled := new(big.Rat).Quo(new(big.Rat).Set(numRat), ratPow(a, power))
	root := new(big.Rat).Neg(new(big.Rat).Quo(new(big.Rat).Set(b), a))
	term := "1"
	if power > 1 {
		coeff := new(big.Rat).Quo(big.NewRat(1, 1), new(big.Rat).SetInt(factorialBig(power-1)))
		term = scaleStandaloneFactor(powerExpr(timeVar, power-1), coeff)
	}
	if root.Sign() != 0 {
		expText := "exp((" + root.RatString() + ")*" + timeVar + ")"
		term = multiplyText(term, expText)
	}
	return scaleStandaloneFactor(term, scaled), true
}

func inverseLaplaceQuadratic(expr ast.Expr, transformVar, timeVar string) (string, bool, error) {
	num, den, ok := asNumeratorDenominator(expr)
	if !ok {
		return "", false, nil
	}
	coeffs, ok := quadraticCoeffs(den, transformVar)
	if !ok || coeffs[2] == nil || coeffs[2].Sign() == 0 {
		return "", false, nil
	}
	if coeffs[0] == nil {
		coeffs[0] = big.NewRat(0, 1)
	}
	if coeffs[1] == nil {
		coeffs[1] = big.NewRat(0, 1)
	}
	numCoeffs, ok := linearCoeffs(num, transformVar)
	if !ok {
		return "", false, nil
	}
	c2 := coeffs[2]
	shift := new(big.Rat).Neg(new(big.Rat).Quo(new(big.Rat).Set(coeffs[1]), new(big.Rat).Mul(big.NewRat(2, 1), c2)))
	normalizedConst := new(big.Rat).Quo(new(big.Rat).Set(coeffs[0]), c2)
	shiftSq := new(big.Rat).Mul(shift, shift)
	delta := new(big.Rat).Sub(normalizedConst, shiftSq)

	m := new(big.Rat).Quo(new(big.Rat).Set(numCoeffs[1]), c2)
	n := new(big.Rat).Quo(new(big.Rat).Set(numCoeffs[0]), c2)
	bTerm := new(big.Rat).Add(new(big.Rat).Set(n), new(big.Rat).Mul(new(big.Rat).Set(m), shift))

	var pieces []string
	if m.Sign() != 0 {
		base := trigOrHyperbolicCarrier(delta, shift, timeVar, true)
		pieces = append(pieces, scaleStandaloneFactor(base, m))
	}
	if bTerm.Sign() != 0 {
		carrier, scale, ok := trigOrHyperbolicSineCarrier(delta, shift, timeVar)
		if !ok {
			return "", true, fmt.Errorf("inverse_laplace quadratic term needs a nonzero frequency")
		}
		coeff := new(big.Rat).Quo(new(big.Rat).Set(bTerm), scale)
		pieces = append(pieces, scaleStandaloneFactor(carrier, coeff))
	}
	if len(pieces) == 0 {
		return "0", true, nil
	}
	if len(pieces) == 1 {
		return pieces[0], true, nil
	}
	out, err := addStandaloneStrings(pieces[0], pieces[1], timeVar)
	if root, square := exactSqrtRat(delta); err == nil && square && root.Sign() > 0 && definiteHalfAngle(out, pieces[0]) {
		out = dampedOscillationText(m, new(big.Rat).Quo(bTerm, root), root, shift, timeVar)
	}
	return out, true, err
}

// dampedOscillationText is exp(shift*t)*(c*cos(w*t) + s*sin(w*t)), written so. Adding the
// two parts in the field of tan(w*t/2) would give a quotient of half angles.
func dampedOscillationText(c, s, w, shift *big.Rat, timeVar string) string {
	term := func(coefficient *big.Rat, name string) dsSigned {
		body := name + "(" + dsolveProductText(w.RatString(), timeVar) + ")"
		size := new(big.Rat).Abs(coefficient)
		if size.Cmp(big.NewRat(1, 1)) != 0 {
			body = size.RatString() + "*" + body
		}
		return dsSigned{negative: coefficient.Sign() < 0, body: body}
	}
	sum := dsSignedSum([]dsSigned{term(c, "cos"), term(s, "sin")})
	if shift.Sign() == 0 {
		return sum
	}
	rate := shift.RatString() + "*" + timeVar
	switch shift.RatString() {
	case "1":
		rate = timeVar
	case "-1":
		rate = "-" + timeVar
	}
	return "exp(" + rate + ")*(" + sum + ")"
}

func trigOrHyperbolicCarrier(delta, shift *big.Rat, timeVar string, cosine bool) string {
	freq := radicalFrequency(delta)
	var base string
	if delta.Sign() > 0 {
		if cosine {
			base = "cos(" + freq + "*" + timeVar + ")"
		} else {
			base = "sin(" + freq + "*" + timeVar + ")"
		}
	} else {
		if cosine {
			base = "cosh(" + freq + "*" + timeVar + ")"
		} else {
			base = "sinh(" + freq + "*" + timeVar + ")"
		}
	}
	if shift.Sign() != 0 {
		return "exp((" + shift.RatString() + ")*" + timeVar + ")*" + base
	}
	return base
}

func trigOrHyperbolicSineCarrier(delta, shift *big.Rat, timeVar string) (string, *big.Rat, bool) {
	if delta.Sign() == 0 {
		return "", nil, false
	}
	freqRat := new(big.Rat).Abs(delta)
	carrier := trigOrHyperbolicCarrier(delta, shift, timeVar, false)
	if sqrtRat, ok := exactSqrtRat(freqRat); ok {
		return carrier, sqrtRat, true
	}
	return carrier, nil, false
}

func laplaceInitialValue(base ast.Expr, timeVar string, order int) (string, error) {
	if call, ok := base.(*ast.CallExpr); ok && call != nil && call.Callee != nil && len(call.Args) == 1 {
		if sym, ok := call.Args[0].(*ast.Symbol); ok && sym != nil && sym.Name == timeVar {
			if order == 0 {
				return call.Callee.Name + "_0", nil
			}
			return fmt.Sprintf("%s_%d", call.Callee.Name, order), nil
		}
	}
	current := cloneExprAST(base)
	for i := 0; i < order; i++ {
		next, err := differentiateStandaloneRealAST(current, timeVar)
		if err != nil {
			return "", fmt.Errorf("laplace derivative initial value %d failed: %w", order, err)
		}
		current = next
	}
	value, err := substituteSingleVarIntoString(ast.Format(current), timeVar, zeroExprAST())
	if err != nil {
		return "", err
	}
	return value, nil
}

func differentiateTransformString(expr, variable string, order int) (string, error) {
	if order <= 0 {
		return expr, nil
	}
	currentAST, err := parseStandaloneExpr(expr)
	if err != nil {
		return "", err
	}
	currentAST = normalizeStandaloneExpr(currentAST, variable)
	currentText := expr
	for i := 0; i < order; i++ {
		nextAST, derr := differentiateStandaloneRealAST(currentAST, variable)
		if derr != nil {
			currentText = nestedDiffString(currentText, variable, order-i)
			break
		}
		currentAST = normalizeStandaloneExpr(rewriteNeutralElements(nextAST), variable)
		currentText = simplifyStandaloneFormattedExpr(currentAST, variable)
	}
	return currentText, nil
}

func normalizeLaplaceRepeatedDenominatorDisplay(expr, variable string) string {
	rf, builder, err := parseStandaloneRational(expr, variable)
	if err != nil || rf == nil || rf.Den == nil || rf.Num == nil {
		return expr
	}
	// Ferratica-xxn1u: with a tower variable or a named constant in the field (exp(-s) as
	// t1, exp(-1) as cexp2, pi as c1) the polynomials below print those generated names, so the
	// regrouping applies only to a rational function of the symbols as typed.
	if builder == nil || len(builder.VarToExpr) > 0 {
		return expr
	}
	denPoly, err := polyMVToPolyOverFieldByVar(rf.Den, variable)
	if err != nil || denPoly == nil {
		return expr
	}
	numPoly, err := polyMVToPolyOverFieldByVar(rf.Num, variable)
	if err != nil || numPoly == nil {
		return expr
	}
	numText := normalizePolyOverFieldInput(numPoly).String()
	denPoly = normalizePolyOverFieldInput(denPoly)
	for power := denPoly.Degree(); power >= 2; power-- {
		root, ok, rootErr := nthRootPolyOverFieldIfPerfectPower(denPoly, power)
		if rootErr != nil || !ok || root == nil {
			continue
		}
		rootText := addPowerStandalone(normalizePolyOverFieldInput(root).String(), power)
		return formatStandaloneQuotient(numText, rootText)
	}
	factors, err := FactorUnivariateQ(denPoly)
	if err != nil || len(factors) == 0 || !hasRepeatedStandaloneFactors(factors) {
		return expr
	}
	denText := formatFactorListStandalone(factors)
	return formatStandaloneQuotient(numText, denText)
}

func hasRepeatedStandaloneFactors(factors []*PolyOverField) bool {
	seen := make(map[string]int, len(factors))
	for _, f := range factors {
		f = normalizePolyOverFieldInput(f)
		if f == nil || f.IsOne() || f.Degree() == 0 {
			continue
		}
		key, _ := normalizeStandaloneFactorDisplay(f)
		seen[key]++
		if seen[key] > 1 {
			return true
		}
	}
	return false
}

func nestedDiffString(expr, variable string, order int) string {
	out := expr
	for i := 0; i < order; i++ {
		out = "diff(" + out + ", " + variable + ")"
	}
	return out
}

func substituteVarString(expr, variable string, replacement ast.Expr, normalizeVar string) (string, error) {
	parsed, err := parseStandaloneExpr(expr)
	if err != nil {
		return "", err
	}
	parsed = normalizeStandaloneExpr(parsed, normalizeVar)
	substituted, changed := substituteSymbolInExpr(parsed, variable, replacement)
	if !changed {
		return simplifyStandaloneFormattedExpr(parsed, normalizeVar), nil
	}
	return simplifyStandaloneFormattedExpr(substituted, normalizeVar), nil
}

func substituteVarRawString(expr, variable string, replacement ast.Expr, normalizeVar string) (string, error) {
	parsed, err := parseStandaloneExpr(expr)
	if err != nil {
		return "", err
	}
	parsed = normalizeStandaloneExpr(parsed, normalizeVar)
	substituted, changed := substituteSymbolInExpr(parsed, variable, replacement)
	if !changed {
		return ast.Format(normalizeStandaloneExpr(rewriteNeutralElements(parsed), normalizeVar)), nil
	}
	return ast.Format(normalizeStandaloneExpr(rewriteNeutralElements(substituted), normalizeVar)), nil
}

func flattenMul(expr ast.Expr) []ast.Expr {
	bin, ok := expr.(*ast.BinaryExpr)
	if !ok || bin == nil || bin.Op != ast.BinaryMul {
		return []ast.Expr{expr}
	}
	left := flattenMul(bin.Left)
	right := flattenMul(bin.Right)
	out := make([]ast.Expr, 0, len(left)+len(right))
	out = append(out, left...)
	out = append(out, right...)
	return out
}

func rebuildMul(factors []ast.Expr) ast.Expr {
	if len(factors) == 0 {
		return oneExprAST()
	}
	out := cloneExprAST(factors[0])
	for i := 1; i < len(factors); i++ {
		out = ast.NewMul(out, cloneExprAST(factors[i]))
	}
	return out
}

func matchUnitStep(expr ast.Expr, timeVar string) (ast.Expr, bool) {
	call, ok := expr.(*ast.CallExpr)
	if !ok || call == nil || call.Callee == nil || len(call.Args) != 1 {
		return nil, false
	}
	name := strings.ToLower(strings.TrimSpace(call.Callee.Name))
	if name != "u" && name != "step" && name != "heaviside" {
		return nil, false
	}
	a, b, ok := affineCoeff(call.Args[0], timeVar)
	if !ok || a.Cmp(big.NewRat(1, 1)) != 0 {
		return nil, false
	}
	return ast.NewNumberLiteral(new(big.Rat).Neg(b)), true
}

func matchUnitStepShiftedExpression(expr ast.Expr, timeVar string) (ast.Expr, ast.Expr, bool) {
	factors := flattenMul(expr)
	if len(factors) < 2 {
		return nil, nil, false
	}
	for i, factor := range factors {
		shift, ok := matchUnitStep(factor, timeVar)
		if !ok {
			continue
		}
		rest := make([]ast.Expr, 0, len(factors)-1)
		rest = append(rest, factors[:i]...)
		rest = append(rest, factors[i+1:]...)
		remaining := rebuildMul(rest)
		inverseShift := ast.NewAdd(ast.NewVariable(timeVar), cloneExprAST(shift))
		shiftedExpr, _ := substituteSymbolInExpr(remaining, timeVar, inverseShift)
		return shift, shiftedExpr, true
	}
	return nil, nil, false
}

func peelExponentialFactor(expr ast.Expr, timeVar string) (ast.Expr, ast.Expr, bool) {
	factors := flattenMul(expr)
	if len(factors) < 2 {
		return nil, nil, false
	}
	for i, factor := range factors {
		shift, constant, ok := matchExpLinearExpr(factor, timeVar)
		if !ok || affineExprIsZero(shift, timeVar) {
			continue
		}
		rest := make([]ast.Expr, 0, len(factors)-1)
		rest = append(rest, factors[:i]...)
		rest = append(rest, factors[i+1:]...)
		if !affineExprIsZero(constant, timeVar) {
			rest = append([]ast.Expr{ast.NewCall("exp", cloneExprAST(constant))}, rest...)
		}
		return normalizeAffineExprPart(shift, timeVar), rebuildMul(rest), true
	}
	return nil, nil, false
}

func peelNegativeExponentialFactor(expr ast.Expr, transformVar string) (ast.Expr, ast.Expr, bool) {
	if shift, scale, ok := matchExpLinear(expr, transformVar); ok && scale.Sign() == 0 && shift.Sign() < 0 {
		return ast.NewNumberLiteral(new(big.Rat).Neg(shift)), ast.NewNumberLiteral(big.NewRat(1, 1)), true
	}
	factors := flattenMul(expr)
	if len(factors) < 2 {
		return nil, nil, false
	}
	for i, factor := range factors {
		shift, scale, ok := matchExpLinear(factor, transformVar)
		if !ok || scale.Sign() != 0 || shift.Sign() >= 0 {
			continue
		}
		rest := make([]ast.Expr, 0, len(factors)-1)
		rest = append(rest, factors[:i]...)
		rest = append(rest, factors[i+1:]...)
		return ast.NewNumberLiteral(new(big.Rat).Neg(shift)), rebuildMul(rest), true
	}
	return nil, nil, false
}

func peelNegativeExponentialFactorExtended(expr ast.Expr, transformVar string) (ast.Expr, ast.Expr, bool) {
	if shift, remaining, ok := peelNegativeExponentialFactor(expr, transformVar); ok {
		return shift, remaining, true
	}
	bin, ok := expr.(*ast.BinaryExpr)
	if !ok || bin == nil || bin.Op != ast.BinaryDiv {
		return nil, nil, false
	}
	shift, numerRest, ok := peelNegativeExponentialFactor(bin.Left, transformVar)
	if !ok {
		return nil, nil, false
	}
	if numerRest == nil {
		numerRest = ast.NewNumberLiteral(big.NewRat(1, 1))
	}
	return shift, ast.NewDiv(numerRest, cloneExprAST(bin.Right)), true
}

func peelTimePowerFactor(expr ast.Expr, timeVar string) (int, ast.Expr, bool) {
	factors := flattenMul(expr)
	if len(factors) < 2 {
		return 0, nil, false
	}
	total := 0
	rest := make([]ast.Expr, 0, len(factors))
	for _, factor := range factors {
		if p, ok := matchPowerOfVariable(factor, timeVar); ok && rationalIsNonNegativeInteger(p) {
			total += int(p.Num().Int64())
			continue
		}
		rest = append(rest, factor)
	}
	if total == 0 || len(rest) == 0 {
		return 0, nil, false
	}
	return total, rebuildMul(rest), true
}

func matchDiffCall(expr ast.Expr, timeVar string) (ast.Expr, int, bool) {
	call, ok := expr.(*ast.CallExpr)
	if !ok || call == nil || call.Callee == nil {
		return nil, 0, false
	}
	if strings.ToLower(strings.TrimSpace(call.Callee.Name)) != "diff" {
		return nil, 0, false
	}
	if len(call.Args) != 2 && len(call.Args) != 3 {
		return nil, 0, false
	}
	sym, ok := call.Args[1].(*ast.Symbol)
	if !ok || sym == nil || sym.Name != timeVar {
		return nil, 0, false
	}
	order := 1
	if len(call.Args) == 3 {
		r, ok := evalNumericRat(call.Args[2])
		if !ok || !rationalIsPositiveInt(r) {
			return nil, 0, false
		}
		order = int(r.Num().Int64())
	}
	return call.Args[0], order, true
}

func matchIntegralZeroToVar(expr ast.Expr, timeVar string) (ast.Expr, string, bool) {
	call, ok := expr.(*ast.CallExpr)
	if !ok || call == nil || call.Callee == nil || len(call.Args) != 4 {
		return nil, "", false
	}
	name := strings.ToLower(strings.TrimSpace(call.Callee.Name))
	if name != "int" && name != "integral" {
		return nil, "", false
	}
	localVar, ok := call.Args[1].(*ast.Symbol)
	if !ok || localVar == nil {
		return nil, "", false
	}
	lower, ok := evalNumericRat(call.Args[2])
	if !ok || lower.Sign() != 0 {
		return nil, "", false
	}
	upper, ok := call.Args[3].(*ast.Symbol)
	if !ok || upper == nil || upper.Name != timeVar {
		return nil, "", false
	}
	return call.Args[0], localVar.Name, true
}

func matchConvolutionCall(expr ast.Expr, timeVar string) (ast.Expr, ast.Expr, string, bool) {
	call, ok := expr.(*ast.CallExpr)
	if !ok || call == nil || call.Callee == nil || len(call.Args) != 4 {
		return nil, nil, "", false
	}
	name := strings.ToLower(strings.TrimSpace(call.Callee.Name))
	if name != "conv" && name != "convolution" {
		return nil, nil, "", false
	}
	localVar, ok := call.Args[2].(*ast.Symbol)
	if !ok || localVar == nil {
		return nil, nil, "", false
	}
	outer, ok := call.Args[3].(*ast.Symbol)
	if !ok || outer == nil || outer.Name != timeVar {
		return nil, nil, "", false
	}
	return call.Args[0], call.Args[1], localVar.Name, true
}

func matchPowerOfVariable(expr ast.Expr, variable string) (*big.Rat, bool) {
	switch n := expr.(type) {
	case *ast.Symbol:
		if n != nil && n.Name == variable {
			return big.NewRat(1, 1), true
		}
	case *ast.BinaryExpr:
		if n != nil && n.Op == ast.BinaryPow {
			sym, ok := n.Left.(*ast.Symbol)
			if !ok || sym == nil || sym.Name != variable {
				return nil, false
			}
			exp, ok := evalNumericRat(n.Right)
			if !ok || exp == nil {
				return nil, false
			}
			return exp, true
		}
	}
	return nil, false
}

func matchExpLinear(expr ast.Expr, variable string) (*big.Rat, *big.Rat, bool) {
	call, ok := expr.(*ast.CallExpr)
	if !ok || call == nil || call.Callee == nil || len(call.Args) != 1 {
		return nil, nil, false
	}
	name := strings.ToLower(strings.TrimSpace(call.Callee.Name))
	if name != "exp" {
		return nil, nil, false
	}
	a, b, ok := affineCoeff(call.Args[0], variable)
	return a, b, ok
}

func matchExpLinearExpr(expr ast.Expr, variable string) (ast.Expr, ast.Expr, bool) {
	call, ok := expr.(*ast.CallExpr)
	if !ok || call == nil || call.Callee == nil || len(call.Args) != 1 {
		return nil, nil, false
	}
	name := strings.ToLower(strings.TrimSpace(call.Callee.Name))
	if name != "exp" {
		return nil, nil, false
	}
	return affineExpr(call.Args[0], variable)
}

func matchTrigHyperbolicCall(expr ast.Expr, variable string) (ast.Expr, string, bool) {
	call, ok := expr.(*ast.CallExpr)
	if !ok || call == nil || call.Callee == nil || len(call.Args) != 1 {
		return nil, "", false
	}
	name := strings.ToLower(strings.TrimSpace(call.Callee.Name))
	switch name {
	case "sin", "cos", "sinh", "cosh":
		if !containsVariable(call.Args[0], variable) {
			return nil, "", false
		}
		return call.Args[0], name, true
	default:
		return nil, "", false
	}
}

func affineExpr(expr ast.Expr, variable string) (ast.Expr, ast.Expr, bool) {
	if expr == nil {
		return nil, nil, false
	}
	if !containsVariable(expr, variable) {
		return zeroExprAST(), cloneExprAST(expr), true
	}
	switch n := expr.(type) {
	case *ast.NumberLiteral:
		if n == nil || n.Value == nil {
			return nil, nil, false
		}
		return zeroExprAST(), ast.NewNumberLiteral(new(big.Rat).Set(n.Value)), true
	case *ast.Symbol:
		if n == nil {
			return nil, nil, false
		}
		if n.Name == variable {
			return oneExprAST(), zeroExprAST(), true
		}
		return zeroExprAST(), ast.NewVariable(n.Name), true
	case *ast.UnaryExpr:
		if n == nil {
			return nil, nil, false
		}
		a, b, ok := affineExpr(n.Expr, variable)
		if !ok {
			return nil, nil, false
		}
		switch n.Op {
		case ast.UnaryPlus:
			return a, b, true
		case ast.UnaryMinus:
			return normalizeAffineExprPart(&ast.UnaryExpr{Op: ast.UnaryMinus, Expr: cloneExprAST(a)}, variable),
				normalizeAffineExprPart(&ast.UnaryExpr{Op: ast.UnaryMinus, Expr: cloneExprAST(b)}, variable), true
		default:
			return nil, nil, false
		}
	case *ast.BinaryExpr:
		if n == nil {
			return nil, nil, false
		}
		switch n.Op {
		case ast.BinaryAdd, ast.BinarySub:
			la, lb, okL := affineExpr(n.Left, variable)
			ra, rb, okR := affineExpr(n.Right, variable)
			if !okL || !okR {
				return nil, nil, false
			}
			if n.Op == ast.BinaryAdd {
				return normalizeAffineExprPart(ast.NewAdd(cloneExprAST(la), cloneExprAST(ra)), variable),
					normalizeAffineExprPart(ast.NewAdd(cloneExprAST(lb), cloneExprAST(rb)), variable), true
			}
			return normalizeAffineExprPart(ast.NewSub(cloneExprAST(la), cloneExprAST(ra)), variable),
				normalizeAffineExprPart(ast.NewSub(cloneExprAST(lb), cloneExprAST(rb)), variable), true
		case ast.BinaryMul:
			if !containsVariable(n.Left, variable) {
				a, b, ok := affineExpr(n.Right, variable)
				if !ok {
					return nil, nil, false
				}
				return normalizeAffineExprPart(ast.NewMul(cloneExprAST(n.Left), cloneExprAST(a)), variable),
					normalizeAffineExprPart(ast.NewMul(cloneExprAST(n.Left), cloneExprAST(b)), variable), true
			}
			if !containsVariable(n.Right, variable) {
				a, b, ok := affineExpr(n.Left, variable)
				if !ok {
					return nil, nil, false
				}
				return normalizeAffineExprPart(ast.NewMul(cloneExprAST(a), cloneExprAST(n.Right)), variable),
					normalizeAffineExprPart(ast.NewMul(cloneExprAST(b), cloneExprAST(n.Right)), variable), true
			}
			return nil, nil, false
		case ast.BinaryDiv:
			if containsVariable(n.Right, variable) {
				return nil, nil, false
			}
			a, b, ok := affineExpr(n.Left, variable)
			if !ok {
				return nil, nil, false
			}
			return normalizeAffineExprPart(ast.NewDiv(cloneExprAST(a), cloneExprAST(n.Right)), variable),
				normalizeAffineExprPart(ast.NewDiv(cloneExprAST(b), cloneExprAST(n.Right)), variable), true
		}
	}
	return nil, nil, false
}

func normalizeAffineExprPart(expr ast.Expr, variable string) ast.Expr {
	if expr == nil {
		return zeroExprAST()
	}
	cleaned := normalizeStandaloneExpr(rewriteNeutralElements(cloneExprAST(expr)), variable)
	raw := ast.Format(cleaned)
	simplified, err := SimplifyString(raw, variable)
	if err == nil && strings.TrimSpace(simplified) != "" {
		if reparsed, perr := parseStandaloneExpr(simplified); perr == nil {
			return normalizeStandaloneExpr(rewriteNeutralElements(reparsed), variable)
		}
	}
	return cleaned
}

func affineExprIsZero(expr ast.Expr, variable string) bool {
	return normalizeAffineExprPart(expr, variable).IsZero()
}

func affineCoeff(expr ast.Expr, variable string) (*big.Rat, *big.Rat, bool) {
	switch n := expr.(type) {
	case *ast.NumberLiteral:
		if n == nil || n.Value == nil {
			return nil, nil, false
		}
		return big.NewRat(0, 1), new(big.Rat).Set(n.Value), true
	case *ast.Symbol:
		if n == nil {
			return nil, nil, false
		}
		if n.Name == variable {
			return big.NewRat(1, 1), big.NewRat(0, 1), true
		}
		return nil, nil, false
	case *ast.UnaryExpr:
		if n == nil {
			return nil, nil, false
		}
		a, b, ok := affineCoeff(n.Expr, variable)
		if !ok {
			return nil, nil, false
		}
		switch n.Op {
		case ast.UnaryPlus:
			return a, b, true
		case ast.UnaryMinus:
			return new(big.Rat).Neg(a), new(big.Rat).Neg(b), true
		default:
			return nil, nil, false
		}
	case *ast.BinaryExpr:
		if n == nil {
			return nil, nil, false
		}
		switch n.Op {
		case ast.BinaryAdd, ast.BinarySub:
			la, lb, okL := affineCoeff(n.Left, variable)
			ra, rb, okR := affineCoeff(n.Right, variable)
			if !okL || !okR {
				return nil, nil, false
			}
			if n.Op == ast.BinaryAdd {
				return new(big.Rat).Add(la, ra), new(big.Rat).Add(lb, rb), true
			}
			return new(big.Rat).Sub(la, ra), new(big.Rat).Sub(lb, rb), true
		case ast.BinaryMul:
			if c, ok := evalNumericRat(n.Left); ok {
				a, b, okA := affineCoeff(n.Right, variable)
				if !okA {
					return nil, nil, false
				}
				return new(big.Rat).Mul(c, a), new(big.Rat).Mul(c, b), true
			}
			if c, ok := evalNumericRat(n.Right); ok {
				a, b, okA := affineCoeff(n.Left, variable)
				if !okA {
					return nil, nil, false
				}
				return new(big.Rat).Mul(c, a), new(big.Rat).Mul(c, b), true
			}
		case ast.BinaryDiv:
			c, ok := evalNumericRat(n.Right)
			if !ok || c == nil || c.Sign() == 0 {
				return nil, nil, false
			}
			a, b, okA := affineCoeff(n.Left, variable)
			if !okA {
				return nil, nil, false
			}
			return new(big.Rat).Quo(a, c), new(big.Rat).Quo(b, c), true
		}
	}
	return nil, nil, false
}

func asNumeratorDenominator(expr ast.Expr) (ast.Expr, ast.Expr, bool) {
	bin, ok := expr.(*ast.BinaryExpr)
	if !ok || bin == nil || bin.Op != ast.BinaryDiv {
		return nil, nil, false
	}
	return bin.Left, bin.Right, true
}

func matchPowerBase(expr ast.Expr) (ast.Expr, ast.Expr, bool) {
	bin, ok := expr.(*ast.BinaryExpr)
	if !ok || bin == nil || bin.Op != ast.BinaryPow {
		return nil, nil, false
	}
	return bin.Left, bin.Right, true
}

func rationalIsNonNegativeInteger(r *big.Rat) bool {
	return r != nil && r.IsInt() && r.Sign() >= 0
}

func rationalIsPositiveInt(r *big.Rat) bool {
	return r != nil && r.IsInt() && r.Sign() > 0
}

func exponentToStandalonePower(r *big.Rat) string {
	if r == nil {
		return "1"
	}
	if r.IsInt() {
		return r.Num().String()
	}
	return "(" + r.RatString() + ")"
}

func rationalPowerText(base string, exponent *big.Rat) string {
	base = strings.TrimSpace(base)
	if exponent == nil {
		return base
	}
	if exponent.IsInt() {
		n := int(exponent.Num().Int64())
		switch {
		case n == 0:
			return "1"
		case n == 1:
			return base
		case n > 1:
			return addPowerStandalone(base, n)
		default:
			return "1/(" + addPowerStandalone(base, -n) + ")"
		}
	}
	neg := exponent.Sign() < 0
	absExp := new(big.Rat).Abs(exponent)
	if needsParensForPowerStandalone(base) {
		base = "(" + base + ")"
	}
	pow := base + "^" + exponentToStandalonePower(absExp)
	if neg {
		return "1/(" + pow + ")"
	}
	return pow
}

func scaleStandaloneFactor(expr string, coeff *big.Rat) string {
	if coeff == nil || coeff.Sign() == 0 {
		return "0"
	}
	if coeff.Cmp(big.NewRat(1, 1)) == 0 {
		return expr
	}
	if coeff.Cmp(big.NewRat(-1, 1)) == 0 {
		return "-(" + expr + ")"
	}
	return "(" + coeff.RatString() + ")*(" + expr + ")"
}

func powerExpr(variable string, power int) string {
	if power <= 0 {
		return "1"
	}
	if power == 1 {
		return variable
	}
	return addPowerStandalone(variable, power)
}

func multiplyText(left, right string) string {
	if strings.TrimSpace(left) == "1" {
		return right
	}
	if strings.TrimSpace(right) == "1" {
		return left
	}
	return "(" + left + ")*(" + right + ")"
}

func linearCoeffs(expr ast.Expr, variable string) ([2]*big.Rat, bool) {
	a, b, ok := affineCoeff(expr, variable)
	if !ok {
		return [2]*big.Rat{}, false
	}
	return [2]*big.Rat{b, a}, true
}

func quadraticCoeffs(expr ast.Expr, variable string) ([3]*big.Rat, bool) {
	type poly map[int]*big.Rat
	var walk func(ast.Expr) (poly, bool)
	walk = func(e ast.Expr) (poly, bool) {
		switch n := e.(type) {
		case *ast.NumberLiteral:
			if n == nil || n.Value == nil {
				return nil, false
			}
			return poly{0: new(big.Rat).Set(n.Value)}, true
		case *ast.Symbol:
			if n == nil {
				return nil, false
			}
			if n.Name != variable {
				return nil, false
			}
			return poly{1: big.NewRat(1, 1)}, true
		case *ast.UnaryExpr:
			p, ok := walk(n.Expr)
			if !ok {
				return nil, false
			}
			if n.Op == ast.UnaryPlus {
				return p, true
			}
			if n.Op == ast.UnaryMinus {
				out := make(poly, len(p))
				for k, v := range p {
					out[k] = new(big.Rat).Neg(v)
				}
				return out, true
			}
			return nil, false
		case *ast.BinaryExpr:
			switch n.Op {
			case ast.BinaryAdd, ast.BinarySub:
				left, okL := walk(n.Left)
				right, okR := walk(n.Right)
				if !okL || !okR {
					return nil, false
				}
				out := make(poly)
				for k, v := range left {
					out[k] = new(big.Rat).Set(v)
				}
				for k, v := range right {
					if _, exists := out[k]; !exists {
						out[k] = big.NewRat(0, 1)
					}
					if n.Op == ast.BinaryAdd {
						out[k].Add(out[k], v)
					} else {
						out[k].Sub(out[k], v)
					}
				}
				return out, true
			case ast.BinaryMul:
				left, okL := walk(n.Left)
				right, okR := walk(n.Right)
				if !okL || !okR {
					return nil, false
				}
				out := make(poly)
				for i, a := range left {
					for j, b := range right {
						if i+j > 2 {
							return nil, false
						}
						if _, exists := out[i+j]; !exists {
							out[i+j] = big.NewRat(0, 1)
						}
						out[i+j].Add(out[i+j], new(big.Rat).Mul(a, b))
					}
				}
				return out, true
			case ast.BinaryDiv:
				rightRat, ok := evalNumericRat(n.Right)
				if !ok || rightRat == nil || rightRat.Sign() == 0 {
					return nil, false
				}
				left, ok := walk(n.Left)
				if !ok {
					return nil, false
				}
				out := make(poly, len(left))
				for k, v := range left {
					out[k] = new(big.Rat).Quo(v, rightRat)
				}
				return out, true
			case ast.BinaryPow:
				expRat, ok := evalNumericRat(n.Right)
				if !ok || !rationalIsNonNegativeInteger(expRat) {
					return nil, false
				}
				exp := int(expRat.Num().Int64())
				base, ok := walk(n.Left)
				if !ok {
					return nil, false
				}
				out := poly{0: big.NewRat(1, 1)}
				for i := 0; i < exp; i++ {
					next := make(poly)
					for d1, c1 := range out {
						for d2, c2 := range base {
							if d1+d2 > 2 {
								return nil, false
							}
							if _, exists := next[d1+d2]; !exists {
								next[d1+d2] = big.NewRat(0, 1)
							}
							next[d1+d2].Add(next[d1+d2], new(big.Rat).Mul(c1, c2))
						}
					}
					out = next
				}
				return out, true
			}
		}
		return nil, false
	}

	p, ok := walk(expr)
	if !ok {
		return [3]*big.Rat{}, false
	}
	var out [3]*big.Rat
	for i := 0; i <= 2; i++ {
		if v, ok := p[i]; ok {
			out[i] = v
		} else {
			out[i] = big.NewRat(0, 1)
		}
	}
	return out, true
}

func radicalFrequency(delta *big.Rat) string {
	abs := new(big.Rat).Abs(delta)
	if sqrtRat, ok := exactSqrtRat(abs); ok {
		return sqrtRat.RatString()
	}
	if abs.Cmp(big.NewRat(1, 1)) == 0 {
		return "1"
	}
	return "sqrt(" + abs.RatString() + ")"
}

func exactSqrtRat(r *big.Rat) (*big.Rat, bool) {
	if r == nil || r.Sign() < 0 {
		return nil, false
	}
	num := new(big.Int).Abs(r.Num())
	den := new(big.Int).Set(r.Denom())
	sqrtNum := new(big.Int).Sqrt(num)
	sqrtDen := new(big.Int).Sqrt(den)
	if new(big.Int).Mul(sqrtNum, sqrtNum).Cmp(num) != 0 {
		return nil, false
	}
	if new(big.Int).Mul(sqrtDen, sqrtDen).Cmp(den) != 0 {
		return nil, false
	}
	return new(big.Rat).SetFrac(sqrtNum, sqrtDen), true
}
