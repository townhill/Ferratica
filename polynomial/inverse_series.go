package polynomial

import (
	"ferratica/ast"
	"fmt"
	"strings"
)

type localInverseData struct {
	pointText      string
	valueText      string
	derivativeText string
	invertible     bool
	inverseSeries  string
}

// InverseSeriesString returns the local inverse series for f near z=a as a
// Taylor series in a target variable w about w0 = f(a). The current scope
// supports analytic points with nonzero linear term and uses exact coefficient
// comparison (series reversion) rather than numeric approximation.
func InverseSeriesString(expr, variable, pointExpr, targetVar, orderExpr string) (string, error) {
	variable = normalizeStandaloneVariable(variable, "z")
	targetVar = normalizeStandaloneVariable(targetVar, "w")
	order, err := parseNonNegativeIntExpr(orderExpr, "inverse-series order")
	if err != nil {
		return "", err
	}
	data, err := buildLocalInverseData(expr, variable, pointExpr, targetVar, order)
	if err != nil {
		return "", err
	}
	if !data.invertible {
		return "", fmt.Errorf("inverse_series requires f'(%s) != 0", strings.TrimSpace(pointExpr))
	}
	return data.inverseSeries, nil
}

// LocalInverseString reports the inverse-function test f'(a) != 0 together with
// the supported local inverse series when the inverse exists.
func LocalInverseString(expr, variable, pointExpr, orderExpr string) (string, error) {
	variable = normalizeStandaloneVariable(variable, "z")
	order, err := parseNonNegativeIntExpr(orderExpr, "local-inverse order")
	if err != nil {
		return "", err
	}
	data, err := buildLocalInverseData(expr, variable, pointExpr, "w", order)
	if err != nil {
		return "", err
	}
	lines := []string{
		"value = " + data.valueText,
		"derivative = " + data.derivativeText,
	}
	if !data.invertible {
		lines = append(lines, "invertible = false")
		return strings.Join(lines, "\n"), nil
	}
	lines = append(lines, "invertible = true")
	lines = append(lines, "inverse_series = "+data.inverseSeries)
	return strings.Join(lines, "\n"), nil
}

func buildLocalInverseData(expr, variable, pointExpr, targetVar string, order int) (*localInverseData, error) {
	parsed, pointAST, coeffs, err := analyticSeriesCoefficientsForInverse(expr, variable, pointExpr, order)
	if err != nil {
		return nil, err
	}
	_ = parsed

	valueText := seriesCoeffText(coeffs, 0)
	derivativeText := seriesCoeffText(coeffs, 1)
	if isZeroFormalSeriesCoeff(derivativeText, targetVar) {
		return &localInverseData{
			pointText:      simplifyLaurentCoefficientText(ast.Format(pointAST), targetVar),
			valueText:      valueText,
			derivativeText: derivativeText,
			invertible:     false,
		}, nil
	}

	valueAST, err := parseStandaloneConstantAST(valueText, targetVar, "inverse-series target point")
	if err != nil {
		return nil, err
	}
	base := formatSeriesBase(targetVar, valueAST)
	inverseCoeffs, err := formalInverseSeriesCoefficients(coeffs, order, targetVar)
	if err != nil {
		return nil, err
	}
	inverseCoeffs[0] = simplifyLaurentCoefficientText(ast.Format(pointAST), targetVar)
	return &localInverseData{
		pointText:      simplifyLaurentCoefficientText(ast.Format(pointAST), targetVar),
		valueText:      valueText,
		derivativeText: derivativeText,
		invertible:     true,
		inverseSeries:  formatLaurentSeriesText(inverseCoeffs, base),
	}, nil
}

func analyticSeriesCoefficientsForInverse(expr, variable, pointExpr string, order int) (ast.Expr, ast.Expr, map[int]string, error) {
	parsed, pointAST, err := parseLaurentPointInputs(expr, variable, pointExpr)
	if err != nil {
		return nil, nil, nil, err
	}
	data, err := laurentSeriesDataForExpr(expr, parsed, variable, pointAST, 0, order)
	if err != nil {
		return nil, nil, nil, err
	}
	if data.poleOrder > 0 {
		return nil, nil, nil, fmt.Errorf("inverse_series requires an analytic/removable point, not %s", data.singularity)
	}
	coeffs := make(map[int]string, order+1)
	for exp := 0; exp <= order; exp++ {
		coeffs[exp] = seriesCoeffText(data.coeffs, exp)
	}
	return parsed, pointAST, coeffs, nil
}

func formalInverseSeriesCoefficients(source map[int]string, order int, variable string) (map[int]string, error) {
	linear := seriesCoeffText(source, 1)
	if isZeroFormalSeriesCoeff(linear, variable) {
		return nil, fmt.Errorf("inverse series requires a nonzero linear coefficient")
	}
	out := make(map[int]string, order)
	for n := 1; n <= order; n++ {
		known := "0"
		for m := 2; m <= n; m++ {
			am := seriesCoeffText(source, m)
			if isZeroFormalSeriesCoeff(am, variable) {
				continue
			}
			powerCoeff := formalSeriesPowerCoefficient(out, m, n, variable)
			if isZeroFormalSeriesCoeff(powerCoeff, variable) {
				continue
			}
			known = combineFormalSeriesTexts(known, multiplyFormalSeriesTexts(am, powerCoeff, variable), "+", variable)
		}
		target := "0"
		if n == 1 {
			target = "1"
		}
		numer := combineFormalSeriesTexts(target, known, "-", variable)
		coeff := divideFormalSeriesTexts(numer, linear, variable)
		if isZeroFormalSeriesCoeff(coeff, variable) {
			continue
		}
		out[n] = coeff
	}
	return out, nil
}

func formalSeriesPowerCoefficient(series map[int]string, power, order int, variable string) string {
	if order < 0 {
		return "0"
	}
	if power == 0 {
		if order == 0 {
			return "1"
		}
		return "0"
	}
	current := map[int]string{0: "1"}
	for step := 0; step < power; step++ {
		next := make(map[int]string)
		for expA, coeffA := range current {
			if isZeroFormalSeriesCoeff(coeffA, variable) {
				continue
			}
			for expB, coeffB := range series {
				if expB <= 0 || isZeroFormalSeriesCoeff(coeffB, variable) {
					continue
				}
				exp := expA + expB
				if exp > order {
					continue
				}
				product := multiplyFormalSeriesTexts(coeffA, coeffB, variable)
				next[exp] = combineFormalSeriesTexts(next[exp], product, "+", variable)
			}
		}
		current = next
	}
	return seriesCoeffText(current, order)
}

func combineFormalSeriesTexts(left, right, op, variable string) string {
	left = strings.TrimSpace(left)
	right = strings.TrimSpace(right)
	if left == "" {
		left = "0"
	}
	if right == "" {
		right = "0"
	}
	switch op {
	case "+":
		if isZeroFormalSeriesCoeff(left, variable) {
			return simplifyLaurentCoefficientText(right, variable)
		}
		if isZeroFormalSeriesCoeff(right, variable) {
			return simplifyLaurentCoefficientText(left, variable)
		}
	case "-":
		if isZeroFormalSeriesCoeff(right, variable) {
			return simplifyLaurentCoefficientText(left, variable)
		}
	}
	return simplifyLaurentCoefficientText("(("+left+")"+op+"("+right+"))", variable)
}

func multiplyFormalSeriesTexts(left, right, variable string) string {
	left = strings.TrimSpace(left)
	right = strings.TrimSpace(right)
	if left == "" || right == "" || isZeroFormalSeriesCoeff(left, variable) || isZeroFormalSeriesCoeff(right, variable) {
		return "0"
	}
	if simplifyLaurentCoefficientText(left, variable) == "1" {
		return simplifyLaurentCoefficientText(right, variable)
	}
	if simplifyLaurentCoefficientText(right, variable) == "1" {
		return simplifyLaurentCoefficientText(left, variable)
	}
	return simplifyLaurentCoefficientText("(("+left+")*(("+right+")))", variable)
}

func divideFormalSeriesTexts(numer, denom, variable string) string {
	numer = strings.TrimSpace(numer)
	denom = strings.TrimSpace(denom)
	if numer == "" || isZeroFormalSeriesCoeff(numer, variable) {
		return "0"
	}
	if isZeroFormalSeriesCoeff(denom, variable) {
		return "0"
	}
	if simplifyLaurentCoefficientText(denom, variable) == "1" {
		return simplifyLaurentCoefficientText(numer, variable)
	}
	return simplifyLaurentCoefficientText("(("+numer+")/(("+denom+")))", variable)
}

func isZeroFormalSeriesCoeff(text, variable string) bool {
	return strings.TrimSpace(simplifyLaurentCoefficientText(text, variable)) == "0"
}

func seriesCoeffText(coeffs map[int]string, exp int) string {
	if coeffs == nil {
		return "0"
	}
	text, ok := coeffs[exp]
	if !ok {
		return "0"
	}
	return simplifyLaurentCoefficientText(text, "w")
}
