package polynomial

import (
	"ferratica/ast"
	"fmt"
	"math/big"
	"strings"
)

// SupNormString returns the sup norm of a supported real expression on a closed interval.
func SupNormString(expr, lowerExpr, upperExpr string, optVar ...string) (string, error) {
	variable := "x"
	if len(optVar) > 1 {
		return "", fmt.Errorf("usage: sup_norm(expr, a, b[, x])")
	}
	if len(optVar) == 1 {
		variable = normalizeStandaloneVariable(optVar[0], "x")
	}
	interval, err := parseRealClosedInterval(lowerExpr, upperExpr, variable, "sup_norm")
	if err != nil {
		return "", err
	}
	parsed, err := parseStandaloneExpr(expr)
	if err != nil {
		return "", err
	}
	parsed = normalizeStandaloneExpr(parsed, variable)
	value, explanation, ok := supNormAST(parsed, variable, interval)
	if !ok {
		return "", fmt.Errorf("sup_norm currently supports constants, affine functions, and chapter-style closed-interval families")
	}
	return value + " (" + explanation + ")", nil
}

// MaxMetricString returns d_max(f,g)=sup |f-g| on a closed interval.
func MaxMetricString(fExpr, gExpr, lowerExpr, upperExpr string, optVar ...string) (string, error) {
	variable := "x"
	if len(optVar) > 1 {
		return "", fmt.Errorf("usage: max_metric(f, g, a, b[, x])")
	}
	if len(optVar) == 1 {
		variable = normalizeStandaloneVariable(optVar[0], "x")
	}
	interval, err := parseRealClosedInterval(lowerExpr, upperExpr, variable, "max_metric")
	if err != nil {
		return "", err
	}
	fAST, err := parseStandaloneExpr(fExpr)
	if err != nil {
		return "", err
	}
	gAST, err := parseStandaloneExpr(gExpr)
	if err != nil {
		return "", err
	}
	diff := normalizeStandaloneExpr(ast.NewSub(fAST, gAST), variable)
	value, explanation, ok := supNormAST(diff, variable, interval)
	if !ok {
		return "", fmt.Errorf("max_metric currently supports the same closed-interval families as sup_norm")
	}
	return value + " (" + explanation + ")", nil
}

// PointwiseLimitDataString reports the pointwise behaviour of a supported sequence of functions.
func PointwiseLimitDataString(seqExpr, nVarExpr, lowerExpr, upperExpr string, optVar ...string) (string, error) {
	spaceVar := "x"
	if len(optVar) > 1 {
		return "", fmt.Errorf("usage: pointwise_limit_data(f_n, n, a, b[, x])")
	}
	if len(optVar) == 1 {
		spaceVar = normalizeStandaloneVariable(optVar[0], "x")
	}
	nVar := normalizeStandaloneVariable(strings.TrimSpace(nVarExpr), "n")
	interval, err := parseRealClosedInterval(lowerExpr, upperExpr, spaceVar, "pointwise_limit_data")
	if err != nil {
		return "", err
	}
	seqAST, err := parseStandaloneExpr(seqExpr)
	if err != nil {
		return "", err
	}
	seqAST = normalizeStandaloneExpr(seqAST, spaceVar)
	data, ok := pointwiseLimitData(seqAST, spaceVar, nVar, interval)
	if !ok {
		return "", fmt.Errorf("pointwise_limit_data currently supports chapter-style families such as g(x)/n^p and x^n")
	}
	return formatStandaloneObject([]string{
		"domain = " + interval.text(),
		"pointwise = " + boolString(data.pointwise),
		"limit = " + data.limitText,
		"reason = " + data.reason,
	}), nil
}

// UniformConvergenceDataString checks whether a supported sequence converges uniformly to a candidate limit.
func UniformConvergenceDataString(seqExpr, limitExpr, nVarExpr, lowerExpr, upperExpr string, optVar ...string) (string, error) {
	spaceVar := "x"
	if len(optVar) > 1 {
		return "", fmt.Errorf("usage: uniform_convergence_data(f_n, f, n, a, b[, x])")
	}
	if len(optVar) == 1 {
		spaceVar = normalizeStandaloneVariable(optVar[0], "x")
	}
	nVar := normalizeStandaloneVariable(strings.TrimSpace(nVarExpr), "n")
	interval, err := parseRealClosedInterval(lowerExpr, upperExpr, spaceVar, "uniform_convergence_data")
	if err != nil {
		return "", err
	}
	seqAST, err := parseStandaloneExpr(seqExpr)
	if err != nil {
		return "", err
	}
	limitAST, err := parseStandaloneExpr(limitExpr)
	if err != nil {
		return "", err
	}
	seqAST = normalizeStandaloneExpr(seqAST, spaceVar)
	limitAST = normalizeStandaloneExpr(limitAST, spaceVar)
	data, ok := uniformConvergenceData(seqAST, limitAST, spaceVar, nVar, interval)
	if !ok {
		return "", fmt.Errorf("uniform_convergence_data currently supports chapter-style families such as g(x)/n^p and x^n")
	}
	fields := []string{
		"domain = " + interval.text(),
		"candidate_limit = " + data.limitText,
		"pointwise = " + boolString(data.pointwise),
		"uniform = " + boolString(data.uniform),
		"reason = " + data.reason,
	}
	if data.supDistance != "" {
		fields = append(fields, "sup_distance = "+data.supDistance)
	}
	return formatStandaloneObject(fields), nil
}

// FunctionSpaceLimitDataString reports max-metric convergence data on C[a,b].
func FunctionSpaceLimitDataString(seqExpr, limitExpr, metricExpr, lowerExpr, upperExpr string, optArgs ...string) (string, error) {
	if strings.ToLower(strings.TrimSpace(metricExpr)) != "dmax" &&
		strings.ToLower(strings.TrimSpace(metricExpr)) != "max" &&
		strings.ToLower(strings.TrimSpace(metricExpr)) != "max_metric" {
		return "", fmt.Errorf("function_space_limit_data currently supports only the max metric (use dmax)")
	}
	nVar := "n"
	spaceVar := "x"
	switch len(optArgs) {
	case 0:
	case 1:
		nVar = normalizeStandaloneVariable(optArgs[0], "n")
	case 2:
		nVar = normalizeStandaloneVariable(optArgs[0], "n")
		spaceVar = normalizeStandaloneVariable(optArgs[1], "x")
	default:
		return "", fmt.Errorf("usage: function_space_limit_data(f_n, f, metric, a, b[, n[, x]])")
	}
	return UniformConvergenceDataString(seqExpr, limitExpr, nVar, lowerExpr, upperExpr, spaceVar)
}

type pointwiseSequenceData struct {
	pointwise bool
	limitText string
	reason    string
}

type uniformSequenceData struct {
	pointwise   bool
	uniform     bool
	limitText   string
	supDistance string
	reason      string
}

func pointwiseLimitData(seq ast.Expr, spaceVar, nVar string, interval *realClosedInterval) (pointwiseSequenceData, bool) {
	if coeff, power, ok := matchDividedByNPower(seq, nVar); ok {
		bound, explanation, ok := supNormAST(coeff, spaceVar, interval)
		if !ok {
			return pointwiseSequenceData{}, false
		}
		return pointwiseSequenceData{
			pointwise: true,
			limitText: "0",
			reason:    "for each fixed " + spaceVar + " in " + interval.text() + ", |f_n(" + spaceVar + ")| <= " + bound + "/(" + nVar + "^" + power + "); " + explanation,
		}, true
	}
	if coeff, ok := matchScaledPowerOfVariable(seq, spaceVar, nVar); ok {
		return pointwisePowerLimitData(coeff, spaceVar, nVar, interval)
	}
	return pointwiseSequenceData{}, false
}

func uniformConvergenceData(seq, limit ast.Expr, spaceVar, nVar string, interval *realClosedInterval) (uniformSequenceData, bool) {
	limitText := simplifyStandaloneFormattedExpr(limit, spaceVar)
	diff := normalizeStandaloneExpr(ast.NewSub(cloneExprAST(seq), cloneExprAST(limit)), spaceVar)
	if coeff, power, ok := matchDividedByNPower(diff, nVar); ok {
		bound, _, ok := supNormAST(coeff, spaceVar, interval)
		if !ok {
			return uniformSequenceData{}, false
		}
		supDistance := bound
		if power == "1" {
			supDistance += "/" + nVar
		} else {
			supDistance += "/(" + nVar + "^" + power + ")"
		}
		supDistance = simplifySymbolicOutput(supDistance, spaceVar)
		return uniformSequenceData{
			pointwise:   true,
			uniform:     true,
			limitText:   limitText,
			supDistance: supDistance,
			reason:      "sup_{x in " + interval.text() + "} |f_n(x)-f(x)| = " + supDistance + " by closed-interval boundedness; hence the max-metric distance tends to 0",
		}, true
	}
	if coeff, ok := matchScaledPowerOfVariable(diff, spaceVar, nVar); ok {
		zeroLimit := realExprCanonicalString(limit) == "0"
		if !zeroLimit {
			return uniformSequenceData{
				pointwise: false,
				uniform:   false,
				limitText: limitText,
				reason:    "the supported x^n family is only recognized against the zero candidate in this first theorem-backed version",
			}, true
		}
		return uniformPowerLimitData(coeff, spaceVar, nVar, interval)
	}
	if sameExpr(seq, limit) {
		return uniformSequenceData{
			pointwise:   true,
			uniform:     true,
			limitText:   limitText,
			supDistance: "0",
			reason:      "f_n = f identically",
		}, true
	}
	return uniformSequenceData{}, false
}

func pointwisePowerLimitData(coeff ast.Expr, spaceVar, nVar string, interval *realClosedInterval) (pointwiseSequenceData, bool) {
	coeffText := simplifyStandaloneFormattedExpr(coeff, spaceVar)
	if realExprCanonicalString(coeff) != "1" {
		if realExprCanonicalString(coeff) == "0" {
			return pointwiseSequenceData{pointwise: true, limitText: "0", reason: "identically zero family"}, true
		}
	}
	if interval.strictlyInsideUnitDisc() {
		limit := "0"
		if realExprCanonicalString(coeff) != "1" {
			limit = "0"
		}
		return pointwiseSequenceData{
			pointwise: true,
			limitText: limit,
			reason:    "|" + spaceVar + "| <= " + interval.maxAbs().RatString() + " < 1 on " + interval.text() + ", so " + spaceVar + "^" + nVar + " -> 0 pointwise",
		}, true
	}
	if interval.nonNegative() && interval.upperRat.Cmp(big.NewRat(1, 1)) == 0 && interval.lowerRat.Cmp(big.NewRat(1, 1)) < 0 {
		limitText := "0 for " + formatStandaloneSetExpr(interval.lowerAST, spaceVar) + " <= " + spaceVar + " < 1, and " + coeffText + " at " + spaceVar + " = 1"
		return pointwiseSequenceData{
			pointwise: true,
			limitText: limitText,
			reason:    "for 0 <= " + spaceVar + " < 1, " + spaceVar + "^" + nVar + " -> 0, while 1^" + nVar + " = 1",
		}, true
	}
	if interval.contains(big.NewRat(-1, 1)) {
		return pointwiseSequenceData{
			pointwise: false,
			limitText: "does not exist",
			reason:    "the sequence (-1)^" + nVar + " oscillates, so the x^n family has no pointwise limit on an interval containing -1",
		}, true
	}
	return pointwiseSequenceData{}, false
}

func uniformPowerLimitData(coeff ast.Expr, spaceVar, nVar string, interval *realClosedInterval) (uniformSequenceData, bool) {
	if realExprCanonicalString(coeff) == "0" {
		return uniformSequenceData{
			pointwise:   true,
			uniform:     true,
			limitText:   "0",
			supDistance: "0",
			reason:      "identically zero family",
		}, true
	}
	if realExprCanonicalString(coeff) != "1" {
		return uniformSequenceData{}, false
	}
	radius := interval.maxAbs()
	if radius.Cmp(big.NewRat(1, 1)) < 0 {
		supDistance := simplifySymbolicOutput("("+radius.RatString()+")^"+nVar, spaceVar)
		return uniformSequenceData{
			pointwise:   true,
			uniform:     true,
			limitText:   "0",
			supDistance: supDistance,
			reason:      "sup_{x in " + interval.text() + "} |x^" + nVar + "| = " + supDistance + " because |x| <= " + radius.RatString() + " < 1 on the interval",
		}, true
	}
	if interval.nonNegative() && interval.upperRat.Cmp(big.NewRat(1, 1)) == 0 {
		return uniformSequenceData{
			pointwise: false,
			uniform:   false,
			limitText: "0",
			reason:    "not even pointwise to 0 on " + interval.text() + " because x=1 gives 1^" + nVar + " = 1",
		}, true
	}
	if interval.contains(big.NewRat(-1, 1)) {
		return uniformSequenceData{
			pointwise: false,
			uniform:   false,
			limitText: "0",
			reason:    "no pointwise limit on an interval containing -1 because (-1)^" + nVar + " oscillates",
		}, true
	}
	return uniformSequenceData{}, false
}

func matchDividedByNPower(expr ast.Expr, nVar string) (ast.Expr, string, bool) {
	switch e := expr.(type) {
	case *ast.BinaryExpr:
		if e.Op == ast.BinaryDiv && !containsVariable(e.Left, nVar) {
			if power, ok := positivePowerOfVariable(e.Right, nVar); ok {
				return e.Left, power, true
			}
		}
		if e.Op == ast.BinaryMul {
			if power, ok := negativePowerOfVariable(e.Left, nVar); ok && !containsVariable(e.Right, nVar) {
				return e.Right, power, true
			}
			if power, ok := negativePowerOfVariable(e.Right, nVar); ok && !containsVariable(e.Left, nVar) {
				return e.Left, power, true
			}
		}
	case *ast.UnaryExpr:
		if e.Op == ast.UnaryMinus {
			if coeff, power, ok := matchDividedByNPower(e.Expr, nVar); ok {
				return &ast.UnaryExpr{Op: ast.UnaryMinus, Expr: coeff}, power, true
			}
		}
	}
	return nil, "", false
}

func positivePowerOfVariable(expr ast.Expr, variable string) (string, bool) {
	if isNamedVariable(expr, variable) {
		return "1", true
	}
	pow, ok := expr.(*ast.BinaryExpr)
	if !ok || pow.Op != ast.BinaryPow || !isNamedVariable(pow.Left, variable) {
		return "", false
	}
	value, ok := evalNumericRat(pow.Right)
	if !ok || value == nil || value.Sign() <= 0 || !value.IsInt() {
		return "", false
	}
	return value.Num().String(), true
}

func negativePowerOfVariable(expr ast.Expr, variable string) (string, bool) {
	pow, ok := expr.(*ast.BinaryExpr)
	if !ok || pow.Op != ast.BinaryPow || !isNamedVariable(pow.Left, variable) {
		return "", false
	}
	if unary, ok := pow.Right.(*ast.UnaryExpr); ok && unary.Op == ast.UnaryMinus {
		value, ok := evalNumericRat(unary.Expr)
		if ok && value != nil && value.Sign() > 0 && value.IsInt() {
			return value.Num().String(), true
		}
	}
	return "", false
}

func matchScaledPowerOfVariable(expr ast.Expr, spaceVar, nVar string) (ast.Expr, bool) {
	if pow, ok := expr.(*ast.BinaryExpr); ok && pow.Op == ast.BinaryPow && isNamedVariable(pow.Left, spaceVar) && isNamedVariable(pow.Right, nVar) {
		return oneExprAST(), true
	}
	if mul, ok := expr.(*ast.BinaryExpr); ok && mul.Op == ast.BinaryMul {
		if pow, ok := mul.Left.(*ast.BinaryExpr); ok && pow.Op == ast.BinaryPow && isNamedVariable(pow.Left, spaceVar) && isNamedVariable(pow.Right, nVar) && !containsVariable(mul.Right, spaceVar) && !containsVariable(mul.Right, nVar) {
			return mul.Right, true
		}
		if pow, ok := mul.Right.(*ast.BinaryExpr); ok && pow.Op == ast.BinaryPow && isNamedVariable(pow.Left, spaceVar) && isNamedVariable(pow.Right, nVar) && !containsVariable(mul.Left, spaceVar) && !containsVariable(mul.Left, nVar) {
			return mul.Left, true
		}
	}
	return nil, false
}

func supNormAST(expr ast.Expr, variable string, interval *realClosedInterval) (string, string, bool) {
	if !containsVariable(expr, variable) {
		value, ok := evalNumericRat(expr)
		if !ok {
			return absoluteStandaloneText(ast.Format(expr)), "constant on " + interval.text(), true
		}
		return absBigRat(value).RatString(), "constant on " + interval.text(), true
	}
	if coeffAST, constAST, ok := symbolicAffineInVar(expr, variable); ok {
		lowerVal, okLower := evalExprAtRational(expr, variable, interval.lowerRat)
		upperVal, okUpper := evalExprAtRational(expr, variable, interval.upperRat)
		if okLower && okUpper {
			value := maxRat(absBigRat(lowerVal), absBigRat(upperVal))
			coeffText := simplifyStandaloneFormattedExpr(coeffAST, variable)
			constText := simplifyStandaloneFormattedExpr(constAST, variable)
			return value.RatString(), "absolute value of the affine function " + coeffText + "*" + variable + "+" + constText + " attains its maximum at an endpoint of " + interval.text(), true
		}
		lowerText := formatExprAtRational(expr, variable, interval.lowerRat)
		upperText := formatExprAtRational(expr, variable, interval.upperRat)
		lowerAbs := absoluteStandaloneText(lowerText)
		upperAbs := absoluteStandaloneText(upperText)
		if realExprCanonicalString(mustParseStandalone(lowerText)) == "0" {
			return upperAbs, "absolute value of an affine function on a closed interval is controlled by the nonzero endpoint value", true
		}
		if realExprCanonicalString(mustParseStandalone(upperText)) == "0" {
			return lowerAbs, "absolute value of an affine function on a closed interval is controlled by the nonzero endpoint value", true
		}
		return "max(" + lowerAbs + ", " + upperAbs + ")", "absolute value of an affine function attains its maximum at an endpoint of " + interval.text(), true
	}
	if hasConstantNonzeroDerivative(expr, variable) {
		lowerText := formatExprAtRational(expr, variable, interval.lowerRat)
		upperText := formatExprAtRational(expr, variable, interval.upperRat)
		lowerAbs := absoluteStandaloneText(lowerText)
		upperAbs := absoluteStandaloneText(upperText)
		if realExprCanonicalString(mustParseStandalone(lowerText)) == "0" {
			return upperAbs, "absolute value of a constant-slope function on a closed interval is controlled by the nonzero endpoint value", true
		}
		if realExprCanonicalString(mustParseStandalone(upperText)) == "0" {
			return lowerAbs, "absolute value of a constant-slope function on a closed interval is controlled by the nonzero endpoint value", true
		}
		return "max(" + lowerAbs + ", " + upperAbs + ")", "absolute value of a constant-slope function attains its maximum at an endpoint of " + interval.text(), true
	}
	if isNamedVariable(expr, variable) {
		return interval.maxAbs().RatString(), "|" + variable + "| is maximized at an endpoint of " + interval.text(), true
	}
	if pow, ok := expr.(*ast.BinaryExpr); ok && pow.Op == ast.BinaryPow && isNamedVariable(pow.Left, variable) {
		exp, ok := evalNumericRat(pow.Right)
		if ok && exp != nil && exp.IsInt() && exp.Sign() > 0 && interval.nonNegative() {
			upper := absBigRat(interval.upperRat)
			return upper.RatString(), variable + "^" + exp.Num().String() + " is monotone on the non-negative interval " + interval.text(), true
		}
	}
	return "", "", false
}

func hasConstantNonzeroDerivative(expr ast.Expr, variable string) bool {
	derivText, err := DifferentiateString(ast.Format(expr), variable)
	if err != nil || strings.TrimSpace(derivText) == "" {
		return false
	}
	derivAST, err := parseStandaloneExpr(derivText)
	if err != nil {
		return false
	}
	derivAST = normalizeStandaloneExpr(derivAST, variable)
	if containsVariable(derivAST, variable) {
		return false
	}
	return realExprCanonicalString(derivAST) != "0"
}

func symbolicAffineInVar(expr ast.Expr, variable string) (ast.Expr, ast.Expr, bool) {
	terms := make([]ast.Expr, 0, 8)
	flattenAddTerms(expr, &terms)
	coeff := zeroExprAST()
	constant := zeroExprAST()
	for _, term := range terms {
		if !containsVariable(term, variable) {
			constant = ast.NewAdd(constant, term)
			continue
		}
		switch {
		case isNamedVariable(term, variable):
			coeff = ast.NewAdd(coeff, oneExprAST())
		default:
			left, right, ok := matchLinearTerm(term, variable)
			if !ok {
				return nil, nil, false
			}
			if containsVariable(left, variable) || containsVariable(right, variable) {
				return nil, nil, false
			}
			if isNamedVariable(right, variable) {
				coeff = ast.NewAdd(coeff, left)
			} else {
				coeff = ast.NewAdd(coeff, right)
			}
		}
	}
	return normalizeStandaloneExpr(coeff, variable), normalizeStandaloneExpr(constant, variable), true
}

func matchLinearTerm(expr ast.Expr, variable string) (ast.Expr, ast.Expr, bool) {
	if unary, ok := expr.(*ast.UnaryExpr); ok && unary.Op == ast.UnaryMinus {
		left, right, ok := matchLinearTerm(unary.Expr, variable)
		if !ok {
			return nil, nil, false
		}
		return &ast.UnaryExpr{Op: ast.UnaryMinus, Expr: left}, right, true
	}
	bin, ok := expr.(*ast.BinaryExpr)
	if !ok {
		return nil, nil, false
	}
	switch bin.Op {
	case ast.BinaryMul:
		if isNamedVariable(bin.Left, variable) && !containsVariable(bin.Right, variable) {
			return bin.Right, bin.Left, true
		}
		if isNamedVariable(bin.Right, variable) && !containsVariable(bin.Left, variable) {
			return bin.Left, bin.Right, true
		}
	case ast.BinaryDiv:
		if !containsVariable(bin.Right, variable) {
			if isNamedVariable(bin.Left, variable) {
				return ast.NewDiv(oneExprAST(), bin.Right), bin.Left, true
			}
			leftCoeff, right, ok := matchLinearTerm(bin.Left, variable)
			if ok && isNamedVariable(right, variable) && !containsVariable(leftCoeff, variable) {
				return ast.NewDiv(leftCoeff, bin.Right), right, true
			}
		}
	}
	return nil, nil, false
}

func flattenAddTerms(expr ast.Expr, out *[]ast.Expr) {
	if expr == nil {
		return
	}
	if bin, ok := expr.(*ast.BinaryExpr); ok {
		switch bin.Op {
		case ast.BinaryAdd:
			flattenAddTerms(bin.Left, out)
			flattenAddTerms(bin.Right, out)
			return
		case ast.BinarySub:
			flattenAddTerms(bin.Left, out)
			*out = append(*out, &ast.UnaryExpr{Op: ast.UnaryMinus, Expr: bin.Right})
			return
		}
	}
	*out = append(*out, expr)
}

func simplifySymbolicOutput(raw, variable string) string {
	parsed, err := parseStandaloneExpr(raw)
	if err != nil {
		return raw
	}
	parsed = normalizeStandaloneExpr(parsed, variable)
	out := simplifyStandaloneFormattedExpr(parsed, variable)
	return strings.ReplaceAll(out, " / ", "/")
}

func absoluteStandaloneText(raw string) string {
	parsed, err := parseStandaloneExpr(raw)
	if err != nil {
		return "abs(" + raw + ")"
	}
	parsed = normalizeStandaloneExpr(parsed, "x")
	text, err := absRealStandaloneExpr(parsed)
	if err != nil {
		return "abs(" + simplifyStandaloneFormattedExpr(parsed, "x") + ")"
	}
	return text
}
