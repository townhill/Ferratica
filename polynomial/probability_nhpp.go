package polynomial

import (
	"ferratica/ast"
	"fmt"
	"math/big"
	"strings"
)

func NHPPIntensityString(rateExpr, variable, upperExpr string) (string, error) {
	variable = normalizeStandaloneVariable(variable, "t")
	if err := validateStandaloneExpression(rateExpr); err != nil {
		return "", err
	}
	if err := validateStandaloneExpression(upperExpr); err != nil {
		return "", err
	}
	return definiteIntegralOrFormula(rateExpr, variable, "0", upperExpr), nil
}

func NHPPIntervalIntensityString(rateExpr, variable, lowerExpr, upperExpr string) (string, error) {
	variable = normalizeStandaloneVariable(variable, "t")
	if err := validateStandaloneExpression(rateExpr); err != nil {
		return "", err
	}
	if err := validateStandaloneExpression(lowerExpr); err != nil {
		return "", err
	}
	if err := validateStandaloneExpression(upperExpr); err != nil {
		return "", err
	}
	return definiteIntegralOrFormula(rateExpr, variable, lowerExpr, upperExpr), nil
}

func NHPPCountDataString(rateExpr, variable, upperExpr string) (string, error) {
	mu, err := NHPPIntensityString(rateExpr, variable, upperExpr)
	if err != nil {
		return "", err
	}
	return formatNHPPCountData(rateExpr, variable, "(0,"+upperExpr+"]", mu, "source = M343 Book 2 lines 1108-1183"), nil
}

func NHPPIntervalCountDataString(rateExpr, variable, lowerExpr, upperExpr string) (string, error) {
	mu, err := NHPPIntervalIntensityString(rateExpr, variable, lowerExpr, upperExpr)
	if err != nil {
		return "", err
	}
	return formatNHPPCountData(rateExpr, variable, "("+lowerExpr+","+upperExpr+"]", mu, "source = M343 Book 2 lines 1139-1183"), nil
}

func NHPPCountPMFString(rateExpr, variable, upperExpr, nExpr string) (string, error) {
	mu, err := NHPPIntensityString(rateExpr, variable, upperExpr)
	if err != nil {
		return "", err
	}
	n, err := parseNonNegativeIntExprLocal(nExpr, "count n")
	if err != nil {
		return "", err
	}
	return poissonPMFWithParameter(mu, n), nil
}

func NHPPCountCDFString(rateExpr, variable, upperExpr, nExpr string) (string, error) {
	mu, err := NHPPIntensityString(rateExpr, variable, upperExpr)
	if err != nil {
		return "", err
	}
	n, err := parseNonNegativeIntExprLocal(nExpr, "count n")
	if err != nil {
		return "", err
	}
	return poissonCDFWithParameter(mu, n), nil
}

func NHPPFirstEventDataString(rateExpr, variable, timeExpr string) (string, error) {
	mu, err := NHPPIntensityString(rateExpr, variable, timeExpr)
	if err != nil {
		return "", err
	}
	return formatBlumFields(
		"rate = "+rateExpr,
		"mu("+timeExpr+") = "+mu,
		"survival = P(T1 > "+timeExpr+") = "+nhppExpNeg(mu),
		"cdf = P(T1 <= "+timeExpr+") = 1 - "+nhppExpNeg(mu),
		"source = M343 Book 2 lines 1243-1302",
	), nil
}

func NHPPNextEventDataString(rateExpr, variable, afterExpr, timeExpr string) (string, error) {
	mu, err := NHPPIntervalIntensityString(rateExpr, variable, afterExpr, timeExpr)
	if err != nil {
		return "", err
	}
	return formatBlumFields(
		"rate = "+rateExpr,
		"after_time = "+afterExpr,
		"test_time = "+timeExpr,
		"mu("+afterExpr+","+timeExpr+") = "+mu,
		"survival = P(T > "+timeExpr+") = "+nhppExpNeg(mu),
		"cdf = P(T <= "+timeExpr+") = 1 - "+nhppExpNeg(mu),
		"source = M343 Book 2 lines 1270-1302",
	), nil
}

func NHPPSimulationRecurrenceString(muExpr, variable, previousExpr, uExpr string) (string, error) {
	variable = normalizeStandaloneVariable(variable, "w")
	if err := validateStandaloneExpression(muExpr); err != nil {
		return "", err
	}
	if err := validateStandaloneExpression(previousExpr); err != nil {
		return "", err
	}
	uDisplay := strings.TrimSpace(uExpr)
	if u, ok := parseExactRatNoError(uDisplay); ok {
		if u.Sign() < 0 || u.Cmp(probOne) >= 0 {
			return "", fmt.Errorf("uniform u must satisfy 0 <= u < 1")
		}
		uDisplay = ratExpr(u)
	} else if err := validateStandaloneExpression(uDisplay); err != nil {
		return "", err
	}
	muPrev, err := evalStandaloneExprAt(muExpr, variable, previousExpr)
	if err != nil || strings.TrimSpace(muPrev) == "" {
		muPrev = substituteFormulaString(muExpr, variable, previousExpr)
	}
	increment := "-log(1 - " + uDisplay + ")"
	if uDisplay == "0" {
		increment = "0"
	}
	target := muPrev
	if increment != "0" {
		target = muPrev + " - log(1 - " + uDisplay + ")"
	}
	return formatBlumFields(
		"mu("+previousExpr+") = "+muPrev,
		"uniform_u = "+uDisplay,
		"increment = "+increment,
		"recurrence = mu(w_next) = mu("+previousExpr+") - log(1-u)",
		"equation = "+substituteFormulaString(muExpr, variable, "w_next")+" = "+target,
		"source = M343 Book 2 lines 1356-1466",
	), nil
}

func formatNHPPCountData(rateExpr, variable, interval, mu, source string) string {
	return formatBlumFields(
		"process = non_homogeneous_Poisson",
		"rate = "+rateExpr,
		"variable = "+normalizeStandaloneVariable(variable, "t"),
		"interval = "+interval,
		"parameter = "+mu,
		"distribution = Poisson("+mu+")",
		"mean = "+mu,
		"variance = "+mu,
		"pmf = P(X=n)="+nhppExpNeg(mu)+"*("+mu+")^n/n!",
		source,
	)
}

func definiteIntegralOrFormula(expr, variable, lower, upper string) string {
	if primitive, ok := exactNHPPPrimitiveString(expr, variable); ok {
		if upperValue, okU := evaluateNHPPPrimitiveAt(primitive, variable, upper); okU {
			if lowerValue, okL := evaluateNHPPPrimitiveAt(primitive, variable, lower); okL {
				return subtractNHPPPrimitiveValues(upperValue, lowerValue)
			}
		}
	}
	return "int(" + expr + ", " + variable + ", " + lower + ", " + upper + ")"
}

func exactNHPPPrimitiveString(expr, variable string) (string, bool) {
	parsed, err := parseStandaloneExpr(expr)
	if err != nil {
		return "", false
	}
	return integrateNHPPExpr(parsed, variable)
}

func integrateNHPPExpr(expr ast.Expr, variable string) (string, bool) {
	switch n := expr.(type) {
	case *ast.BinaryExpr:
		if n == nil {
			return "", false
		}
		switch n.Op {
		case ast.BinaryAdd, ast.BinarySub:
			left, okL := integrateNHPPExpr(n.Left, variable)
			right, okR := integrateNHPPExpr(n.Right, variable)
			if !okL || !okR {
				return "", false
			}
			if n.Op == ast.BinaryAdd {
				return left + " + " + right, true
			}
			return left + " - (" + right + ")", true
		}
	case *ast.UnaryExpr:
		if n == nil {
			return "", false
		}
		inner, ok := integrateNHPPExpr(n.Expr, variable)
		if !ok {
			return "", false
		}
		if n.Op == ast.UnaryMinus {
			return nhppScaleFormula(big.NewRat(-1, 1), inner), true
		}
		return inner, true
	}

	coeff, core := nhppSplitNumericCoeff(expr)
	if core == nil {
		return "", false
	}
	if core.IsOne() {
		return nhppScaleFormula(coeff, variable), true
	}
	if isNHPPSymbol(core, variable) {
		return nhppScaleFormula(probQuo(coeff, big.NewRat(2, 1)), variable+"^2"), true
	}
	if base, power, ok := nhppVariableIntegerPower(core, variable); ok && base == variable {
		if power == -1 {
			return nhppScaleFormula(coeff, "log("+variable+")"), true
		}
		denom := big.NewRat(int64(power+1), 1)
		return nhppScaleFormula(probQuo(coeff, denom), nhppVariablePowerString(variable, power+1)), true
	}
	if call, ok := core.(*ast.CallExpr); ok && call != nil && call.Callee != nil && strings.EqualFold(call.Callee.Name, "exp") && len(call.Args) == 1 {
		a, _, ok := affineCoeff(call.Args[0], variable)
		if ok && a != nil && a.Sign() != 0 {
			return nhppScaleFormula(probQuo(coeff, a), ast.Format(core)), true
		}
	}
	if div, ok := core.(*ast.BinaryExpr); ok && div != nil && div.Op == ast.BinaryDiv {
		if logCoeff, ok := nhppLogDerivativeQuotientCoeff(div.Left, div.Right, variable); ok {
			return nhppScaleFormula(probMul(coeff, logCoeff), "log("+ast.Format(div.Right)+")"), true
		}
	}
	return "", false
}

func nhppSplitNumericCoeff(expr ast.Expr) (*big.Rat, ast.Expr) {
	if expr == nil {
		return big.NewRat(1, 1), nil
	}
	if r, ok := evalNumericRat(expr); ok {
		return r, ast.NewNumberLiteral(big.NewRat(1, 1))
	}
	switch n := expr.(type) {
	case *ast.UnaryExpr:
		if n == nil {
			return big.NewRat(1, 1), expr
		}
		coeff, core := nhppSplitNumericCoeff(n.Expr)
		if n.Op == ast.UnaryMinus {
			coeff = new(big.Rat).Neg(coeff)
		}
		return coeff, core
	case *ast.BinaryExpr:
		if n == nil {
			return big.NewRat(1, 1), expr
		}
		switch n.Op {
		case ast.BinaryMul:
			leftCoeff, leftCore := nhppSplitNumericCoeff(n.Left)
			rightCoeff, rightCore := nhppSplitNumericCoeff(n.Right)
			coeff := probMul(leftCoeff, rightCoeff)
			return coeff, nhppMulCores(leftCore, rightCore)
		case ast.BinaryDiv:
			leftCoeff, leftCore := nhppSplitNumericCoeff(n.Left)
			rightCoeff, rightCore := nhppSplitNumericCoeff(n.Right)
			if rightCoeff.Sign() != 0 {
				return probQuo(leftCoeff, rightCoeff), ast.NewDiv(leftCore, rightCore)
			}
		}
	}
	return big.NewRat(1, 1), expr
}

func nhppMulCores(left, right ast.Expr) ast.Expr {
	if left == nil {
		return right
	}
	if right == nil {
		return left
	}
	if left.IsOne() {
		return right
	}
	if right.IsOne() {
		return left
	}
	return ast.NewMul(left, right)
}

func isNHPPSymbol(expr ast.Expr, variable string) bool {
	sym, ok := expr.(*ast.Symbol)
	return ok && sym != nil && sym.Name == variable
}

func nhppVariableIntegerPower(expr ast.Expr, variable string) (string, int, bool) {
	bin, ok := expr.(*ast.BinaryExpr)
	if !ok || bin == nil || bin.Op != ast.BinaryPow || !isNHPPSymbol(bin.Left, variable) {
		return "", 0, false
	}
	exp, ok := evalNumericRat(bin.Right)
	if !ok || exp == nil || !exp.IsInt() {
		return "", 0, false
	}
	return variable, int(exp.Num().Int64()), true
}

func nhppVariablePowerString(variable string, power int) string {
	switch power {
	case 0:
		return "1"
	case 1:
		return variable
	default:
		return variable + "^" + fmt.Sprint(power)
	}
}

func nhppLogDerivativeQuotientCoeff(num, den ast.Expr, variable string) (*big.Rat, bool) {
	derivative := nhppDerivativeAST(den, variable)
	if derivative == nil || derivative.IsZero() {
		return nil, false
	}
	numCoeff, numCore := nhppSplitNumericCoeff(num)
	derCoeff, derCore := nhppSplitNumericCoeff(derivative)
	if derCoeff.Sign() == 0 || numCore == nil || derCore == nil {
		return nil, false
	}
	if ast.Format(numCore) != ast.Format(derCore) {
		return nil, false
	}
	return probQuo(numCoeff, derCoeff), true
}

func nhppDerivativeAST(expr ast.Expr, variable string) ast.Expr {
	switch n := expr.(type) {
	case *ast.NumberLiteral:
		return ast.NewNumberLiteral(big.NewRat(0, 1))
	case *ast.Symbol:
		if n != nil && n.Name == variable {
			return ast.NewNumberLiteral(big.NewRat(1, 1))
		}
		return ast.NewNumberLiteral(big.NewRat(0, 1))
	case *ast.UnaryExpr:
		if n == nil {
			return nil
		}
		d := nhppDerivativeAST(n.Expr, variable)
		if d == nil {
			return nil
		}
		if n.Op == ast.UnaryMinus {
			return nhppMulAST(ast.NewNumberLiteral(big.NewRat(-1, 1)), d)
		}
		return d
	case *ast.BinaryExpr:
		if n == nil {
			return nil
		}
		switch n.Op {
		case ast.BinaryAdd:
			return nhppAddAST(nhppDerivativeAST(n.Left, variable), nhppDerivativeAST(n.Right, variable))
		case ast.BinarySub:
			return nhppSubAST(nhppDerivativeAST(n.Left, variable), nhppDerivativeAST(n.Right, variable))
		case ast.BinaryMul:
			return nhppAddAST(nhppMulAST(nhppDerivativeAST(n.Left, variable), n.Right), nhppMulAST(n.Left, nhppDerivativeAST(n.Right, variable)))
		case ast.BinaryPow:
			if isNHPPSymbol(n.Left, variable) {
				exp, ok := evalNumericRat(n.Right)
				if ok && exp != nil && exp.IsInt() {
					power := int(exp.Num().Int64())
					if power == 0 {
						return ast.NewNumberLiteral(big.NewRat(0, 1))
					}
					coeff := ast.NewNumberLiteral(big.NewRat(int64(power), 1))
					if power == 1 {
						return coeff
					}
					if power == 2 {
						return nhppMulAST(coeff, ast.NewVariable(variable))
					}
					return nhppMulAST(coeff, ast.NewPower(ast.NewVariable(variable), ast.NewNumberLiteral(big.NewRat(int64(power-1), 1))))
				}
			}
		}
	}
	return nil
}

func nhppAddAST(left, right ast.Expr) ast.Expr {
	if left == nil || right == nil {
		return nil
	}
	if left.IsZero() {
		return right
	}
	if right.IsZero() {
		return left
	}
	if leftRat, okL := evalNumericRatNHPP(left); okL {
		if rightRat, okR := evalNumericRatNHPP(right); okR {
			return ast.NewNumberLiteral(probAdd(leftRat, rightRat))
		}
	}
	return ast.NewAdd(left, right)
}

func nhppSubAST(left, right ast.Expr) ast.Expr {
	if left == nil || right == nil {
		return nil
	}
	if right.IsZero() {
		return left
	}
	if left.IsZero() {
		return nhppMulAST(ast.NewNumberLiteral(big.NewRat(-1, 1)), right)
	}
	if leftRat, okL := evalNumericRatNHPP(left); okL {
		if rightRat, okR := evalNumericRatNHPP(right); okR {
			return ast.NewNumberLiteral(probSub(leftRat, rightRat))
		}
	}
	return ast.NewSub(left, right)
}

func nhppMulAST(left, right ast.Expr) ast.Expr {
	if left == nil || right == nil {
		return nil
	}
	if left.IsZero() || right.IsZero() {
		return ast.NewNumberLiteral(big.NewRat(0, 1))
	}
	if left.IsOne() {
		return right
	}
	if right.IsOne() {
		return left
	}
	if leftRat, okL := evalNumericRatNHPP(left); okL {
		if rightRat, okR := evalNumericRatNHPP(right); okR {
			return ast.NewNumberLiteral(probMul(leftRat, rightRat))
		}
	}
	return ast.NewMul(left, right)
}

func evaluateNHPPPrimitiveAt(primitive, variable, point string) (string, bool) {
	parsed, err := parseStandaloneExpr(primitive)
	if err != nil {
		return "", false
	}
	value, err := parseStandaloneExpr(point)
	if err != nil {
		return "", false
	}
	subbed := substituteSymbolAST(parsed, variable, value)
	if rat, ok := evalNumericRatNHPP(subbed); ok {
		return ratExpr(rat), true
	}
	return ast.Format(subbed), true
}

func evalNumericRatNHPP(expr ast.Expr) (*big.Rat, bool) {
	if r, ok := evalNumericRat(expr); ok {
		return r, true
	}
	switch n := expr.(type) {
	case *ast.BinaryExpr:
		if n == nil {
			return nil, false
		}
		left, okL := evalNumericRatNHPP(n.Left)
		right, okR := evalNumericRatNHPP(n.Right)
		if !okL || !okR || left == nil || right == nil {
			return nil, false
		}
		out := new(big.Rat)
		switch n.Op {
		case ast.BinaryAdd:
			return out.Add(left, right), true
		case ast.BinarySub:
			return out.Sub(left, right), true
		case ast.BinaryMul:
			return out.Mul(left, right), true
		case ast.BinaryDiv:
			if right.Sign() == 0 {
				return nil, false
			}
			return out.Quo(left, right), true
		case ast.BinaryPow:
			if !right.IsInt() {
				return nil, false
			}
			power := int(right.Num().Int64())
			if power < 0 && left.Sign() == 0 {
				return nil, false
			}
			return ratPowIntegerNHPP(left, power), true
		}
	case *ast.CallExpr:
		if n == nil || n.Callee == nil || len(n.Args) != 1 {
			return nil, false
		}
		arg, ok := evalNumericRatNHPP(n.Args[0])
		if !ok || arg == nil {
			return nil, false
		}
		switch strings.ToLower(n.Callee.Name) {
		case "exp":
			if arg.Sign() == 0 {
				return big.NewRat(1, 1), true
			}
		case "log":
			if probEq(arg, probOne) {
				return big.NewRat(0, 1), true
			}
		}
	}
	return nil, false
}

func ratPowIntegerNHPP(base *big.Rat, power int) *big.Rat {
	if power == 0 {
		return big.NewRat(1, 1)
	}
	absPower := power
	if absPower < 0 {
		absPower = -absPower
	}
	out := big.NewRat(1, 1)
	for i := 0; i < absPower; i++ {
		out.Mul(out, base)
	}
	if power < 0 {
		out.Inv(out)
	}
	return out
}

func subtractNHPPPrimitiveValues(upper, lower string) string {
	upperRat, upperOK := parseExactRatNoError(upper)
	lowerRat, lowerOK := parseExactRatNoError(lower)
	if upperOK && lowerOK {
		return ratExpr(probSub(upperRat, lowerRat))
	}
	if lowerOK && lowerRat.Sign() == 0 {
		return upper
	}
	if lowerOK && lowerRat.Sign() < 0 {
		offset := ratExpr(new(big.Rat).Neg(lowerRat))
		if strings.HasPrefix(upper, "-") {
			return offset + " - " + strings.TrimPrefix(upper, "-")
		}
		return offset + " + " + upper
	}
	return upper + " - (" + lower + ")"
}

func nhppScaleFormula(coeff *big.Rat, formula string) string {
	formula = strings.TrimSpace(formula)
	if coeff == nil || coeff.Sign() == 0 {
		return "0"
	}
	if formula == "" || formula == "1" {
		return ratExpr(coeff)
	}
	if probEq(coeff, probOne) {
		return formula
	}
	if probEq(coeff, big.NewRat(-1, 1)) {
		if strings.HasPrefix(formula, "-") {
			return strings.TrimPrefix(formula, "-")
		}
		return "-" + wrapNHPPFormulaFactor(formula)
	}
	return ratExpr(coeff) + "*" + wrapNHPPFormulaFactor(formula)
}

func wrapNHPPFormulaFactor(formula string) string {
	if strings.Contains(formula, " + ") || strings.Contains(formula, " - ") {
		return "(" + formula + ")"
	}
	return formula
}

func poissonPMFWithParameter(mu string, n int) string {
	if muRat, ok := parseExactRatNoError(mu); ok {
		coeff := probQuo(ratPowNonNegative(muRat, n), new(big.Rat).SetInt(probabilityFactorialBig(n)))
		return spatialProductFormula(coeff, "exp(-"+ratExpr(muRat)+")", "")
	}
	if n == 0 {
		return nhppExpNeg(mu)
	}
	return nhppExpNeg(mu) + "*" + formatPowerExpr(mu, n) + "/" + probabilityFactorialBig(n).String()
}

func poissonCDFWithParameter(mu string, n int) string {
	if muRat, ok := parseExactRatNoError(mu); ok {
		sum := big.NewRat(0, 1)
		for i := 0; i <= n; i++ {
			term := probQuo(ratPowNonNegative(muRat, i), new(big.Rat).SetInt(probabilityFactorialBig(i)))
			sum = probAdd(sum, term)
		}
		return spatialProductFormula(sum, "exp(-"+ratExpr(muRat)+")", "")
	}
	terms := make([]string, 0, n+1)
	for i := 0; i <= n; i++ {
		if i == 0 {
			terms = append(terms, "1")
			continue
		}
		terms = append(terms, formatPowerExpr(mu, i)+"/"+probabilityFactorialBig(i).String())
	}
	return nhppExpNeg(mu) + "*(" + strings.Join(terms, " + ") + ")"
}

func nhppExpNeg(mu string) string {
	if strings.Contains(mu, " + ") || strings.Contains(mu, " - ") {
		return "exp(-(" + mu + "))"
	}
	return "exp(-" + mu + ")"
}

func parseExactRatNoError(raw string) (*big.Rat, bool) {
	value, err := parseExactRationalStandalone(raw, "value")
	if err != nil {
		return nil, false
	}
	return value, true
}

func validateStandaloneExpression(raw string) error {
	if strings.TrimSpace(raw) == "" {
		return fmt.Errorf("expression must be nonempty")
	}
	_, err := parseStandaloneExpr(raw)
	return err
}

func substituteFormulaString(expr, variable, value string) string {
	subbed, err := evalStandaloneExprAt(expr, variable, value)
	if err == nil && strings.TrimSpace(subbed) != "" {
		return subbed
	}
	if renamed, err := replaceStandaloneSymbolString(expr, variable, value); err == nil {
		return renamed
	}
	return expr + " at " + variable + "=" + value
}

func replaceStandaloneSymbolString(expr, from, to string) (string, error) {
	parsed, err := parseStandaloneExpr(expr)
	if err != nil {
		return "", err
	}
	replacement, err := parseStandaloneExpr(to)
	if err != nil {
		return "", err
	}
	return ast.Format(substituteSymbolAST(parsed, from, replacement)), nil
}
