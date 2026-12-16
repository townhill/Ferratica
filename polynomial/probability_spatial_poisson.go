package polynomial

import (
	"fmt"
	"math/big"
	"strings"
)

type spatialFormulaExpr struct {
	raw string
	rat *big.Rat
}

func SpatialPoissonCountDataString(lambdaExpr, areaExpr string) (string, error) {
	lambda, err := parsePositiveSpatialFormulaExpr(lambdaExpr, "density lambda")
	if err != nil {
		return "", err
	}
	area, err := parsePositiveSpatialFormulaExpr(areaExpr, "area")
	if err != nil {
		return "", err
	}
	mu := spatialPoissonParameter(lambda, area)
	return formatBlumFields(
		"process = two_dimensional_Poisson",
		"density = "+lambda.raw,
		"area = "+area.raw,
		"parameter = "+mu,
		"distribution = Poisson("+mu+")",
		"mean = "+mu,
		"variance = "+mu,
		"pmf = P(N=n)=exp(-"+mu+")*("+mu+")^n/n!",
		"source = M343 Book 2 lines 1903-1975",
	), nil
}

func SpatialPoissonCountPMFString(lambdaExpr, areaExpr, nExpr string) (string, error) {
	lambda, area, n, err := parseSpatialPoissonCountArgs(lambdaExpr, areaExpr, nExpr)
	if err != nil {
		return "", err
	}
	return spatialPoissonPMFFormula(lambda, area, n), nil
}

func SpatialPoissonCountCDFString(lambdaExpr, areaExpr, nExpr string) (string, error) {
	lambda, area, n, err := parseSpatialPoissonCountArgs(lambdaExpr, areaExpr, nExpr)
	if err != nil {
		return "", err
	}
	return spatialPoissonCDFFormula(lambda, area, n), nil
}

func SpatialPoissonCountAtLeastString(lambdaExpr, areaExpr, nExpr string) (string, error) {
	lambda, area, n, err := parseSpatialPoissonCountArgs(lambdaExpr, areaExpr, nExpr)
	if err != nil {
		return "", err
	}
	if n == 0 {
		return "1", nil
	}
	return "1 - " + spatialPoissonCDFFormula(lambda, area, n-1), nil
}

func SpatialRectanglePointsString(widthExpr, heightExpr, uXExpr, uYExpr string) (string, error) {
	width, err := parsePositiveSpatialFormulaExpr(widthExpr, "rectangle width")
	if err != nil {
		return "", err
	}
	height, err := parsePositiveSpatialFormulaExpr(heightExpr, "rectangle height")
	if err != nil {
		return "", err
	}
	uX, err := parseProbabilityRatVector(uXExpr, "x-coordinate uniform")
	if err != nil {
		return "", err
	}
	uY, err := parseProbabilityRatVector(uYExpr, "y-coordinate uniform")
	if err != nil {
		return "", err
	}
	if len(uX) == 0 {
		return "", fmt.Errorf("rectangle simulation requires at least one coordinate pair")
	}
	if len(uX) != len(uY) {
		return "", fmt.Errorf("rectangle simulation requires equal numbers of x and y uniforms")
	}
	points := make([]string, len(uX))
	for i := range uX {
		x := spatialScaleFormula(width, uX[i])
		y := spatialScaleFormula(height, uY[i])
		points[i] = "(" + x + ", " + y + ")"
	}
	return formatBlumFields(
		"region = rectangle("+width.raw+" by "+height.raw+")",
		"x_coordinates = width*u_x",
		"y_coordinates = height*u_y",
		"points = ["+strings.Join(points, ", ")+"]",
		"source = M343 Book 2 lines 2020-2042",
	), nil
}

func RayleighNearestDataString(lambdaExpr string) (string, error) {
	lambda, err := parsePositiveSpatialFormulaExpr(lambdaExpr, "density lambda")
	if err != nil {
		return "", err
	}
	theta := rayleighThetaFormula(lambda, spatialSymbolExpr("x"))
	return formatBlumFields(
		"distribution = Rayleigh_nearest_neighbor",
		"applies_to = R_and_S_for_two_dimensional_Poisson_process",
		"density = "+lambda.raw,
		"cdf = 1 - exp(-"+theta+")",
		"survival = exp(-"+theta+")",
		"pdf = "+rayleighPDFFormula(lambda, spatialSymbolExpr("x")),
		"mean = "+rayleighMeanFormula(lambda),
		"variance = "+rayleighVarianceFormula(lambda),
		"source = M343 Book 2 lines 2267-2407",
	), nil
}

func RayleighNearestCDFString(lambdaExpr, xExpr string) (string, error) {
	lambda, x, err := parseRayleighArgs(lambdaExpr, xExpr)
	if err != nil {
		return "", err
	}
	return "1 - exp(-" + rayleighThetaFormula(lambda, x) + ")", nil
}

func RayleighNearestSurvivalString(lambdaExpr, xExpr string) (string, error) {
	lambda, x, err := parseRayleighArgs(lambdaExpr, xExpr)
	if err != nil {
		return "", err
	}
	return "exp(-" + rayleighThetaFormula(lambda, x) + ")", nil
}

func RayleighNearestBetweenString(lambdaExpr, lowerExpr, upperExpr string) (string, error) {
	lambda, err := parsePositiveSpatialFormulaExpr(lambdaExpr, "density lambda")
	if err != nil {
		return "", err
	}
	lower, err := parseNonNegativeSpatialFormulaExpr(lowerExpr, "lower distance")
	if err != nil {
		return "", err
	}
	upper, err := parseNonNegativeSpatialFormulaExpr(upperExpr, "upper distance")
	if err != nil {
		return "", err
	}
	if lower.rat != nil && upper.rat != nil && lower.rat.Cmp(upper.rat) > 0 {
		return "", fmt.Errorf("lower distance must be <= upper distance")
	}
	lowerTheta := rayleighThetaFormula(lambda, lower)
	upperTheta := rayleighThetaFormula(lambda, upper)
	return "exp(-" + lowerTheta + ") - exp(-" + upperTheta + ")", nil
}

func NearestNeighbor1DDataString(lambdaExpr string) (string, error) {
	lambda, err := parsePositiveSpatialFormulaExpr(lambdaExpr, "density lambda")
	if err != nil {
		return "", err
	}
	rate := spatialProductFormula(big.NewRat(2, 1), spatialExprFactor(lambda), "")
	theta := spatialProductFormula(big.NewRat(2, 1), spatialExprFactor(lambda), "x")
	return formatBlumFields(
		"dimension = 1",
		"applies_to = R_and_S_for_one_dimensional_Poisson_process",
		"distribution = Exponential("+rate+")",
		"cdf = 1 - exp(-"+theta+")",
		"survival = exp(-"+theta+")",
		"mean = 1/("+rate+")",
		"source = M343 Book 2 lines 4305-4323",
	), nil
}

func NearestNeighbor3DDataString(lambdaExpr string) (string, error) {
	lambda, err := parsePositiveSpatialFormulaExpr(lambdaExpr, "density lambda")
	if err != nil {
		return "", err
	}
	theta := nearestNeighbor3DThetaFormula(lambda, spatialSymbolExpr("x"))
	return formatBlumFields(
		"dimension = 3",
		"applies_to = R_for_three_dimensional_Poisson_process",
		"cdf = 1 - exp(-"+theta+")",
		"survival = exp(-"+theta+")",
		"pdf = "+spatialProductFormula(big.NewRat(4, 1), "pi", spatialExprFactor(lambda), "x^2", "")+"*exp(-"+theta+")",
		"median = ((3*log(2))/(4*pi*"+lambda.raw+"))^(1/3)",
		"source = M343 Book 2 lines 4330-4375",
	), nil
}

func parseSpatialPoissonCountArgs(lambdaExpr, areaExpr, nExpr string) (spatialFormulaExpr, spatialFormulaExpr, int, error) {
	lambda, err := parsePositiveSpatialFormulaExpr(lambdaExpr, "density lambda")
	if err != nil {
		return spatialFormulaExpr{}, spatialFormulaExpr{}, 0, err
	}
	area, err := parsePositiveSpatialFormulaExpr(areaExpr, "area")
	if err != nil {
		return spatialFormulaExpr{}, spatialFormulaExpr{}, 0, err
	}
	n, err := parseNonNegativeIntExprLocal(nExpr, "count n")
	if err != nil {
		return spatialFormulaExpr{}, spatialFormulaExpr{}, 0, err
	}
	return lambda, area, n, nil
}

func parseRayleighArgs(lambdaExpr, xExpr string) (spatialFormulaExpr, spatialFormulaExpr, error) {
	lambda, err := parsePositiveSpatialFormulaExpr(lambdaExpr, "density lambda")
	if err != nil {
		return spatialFormulaExpr{}, spatialFormulaExpr{}, err
	}
	x, err := parseNonNegativeSpatialFormulaExpr(xExpr, "distance")
	if err != nil {
		return spatialFormulaExpr{}, spatialFormulaExpr{}, err
	}
	return lambda, x, nil
}

func parsePositiveSpatialFormulaExpr(raw, what string) (spatialFormulaExpr, error) {
	expr, err := parseSpatialFormulaExpr(raw, what)
	if err != nil {
		return spatialFormulaExpr{}, err
	}
	if expr.rat != nil && expr.rat.Sign() <= 0 {
		return spatialFormulaExpr{}, fmt.Errorf("%s must be positive", what)
	}
	return expr, nil
}

func parseNonNegativeSpatialFormulaExpr(raw, what string) (spatialFormulaExpr, error) {
	expr, err := parseSpatialFormulaExpr(raw, what)
	if err != nil {
		return spatialFormulaExpr{}, err
	}
	if expr.rat != nil && expr.rat.Sign() < 0 {
		return spatialFormulaExpr{}, fmt.Errorf("%s must be nonnegative", what)
	}
	return expr, nil
}

func parseSpatialFormulaExpr(raw, what string) (spatialFormulaExpr, error) {
	trimmed := strings.TrimSpace(raw)
	if trimmed == "" {
		return spatialFormulaExpr{}, fmt.Errorf("%s must be nonempty", what)
	}
	parsed, err := parseStandaloneExpr(trimmed)
	if err != nil {
		return spatialFormulaExpr{}, err
	}
	normalized := normalizeStandaloneExpr(parsed, "x")
	if value, ok := evalNumericRat(normalized); ok {
		return spatialFormulaExpr{raw: ratExpr(value), rat: value}, nil
	}
	return spatialFormulaExpr{raw: trimmed}, nil
}

func spatialSymbolExpr(symbol string) spatialFormulaExpr {
	return spatialFormulaExpr{raw: symbol}
}

func spatialPoissonParameter(lambda, area spatialFormulaExpr) string {
	return spatialProductFormula(big.NewRat(1, 1), spatialExprFactor(lambda), spatialExprFactor(area), "")
}

func spatialPoissonPMFFormula(lambda, area spatialFormulaExpr, n int) string {
	if lambda.rat != nil && area.rat != nil {
		mu := probMul(lambda.rat, area.rat)
		coeff := probQuo(ratPowNonNegative(mu, n), new(big.Rat).SetInt(probabilityFactorialBig(n)))
		return spatialProductFormula(coeff, "exp(-"+ratExpr(mu)+")", "")
	}
	mu := spatialPoissonParameter(lambda, area)
	if n == 0 {
		return "exp(-" + mu + ")"
	}
	return "exp(-" + mu + ")*" + formatPowerExpr(mu, n) + "/" + probabilityFactorialBig(n).String()
}

func spatialPoissonCDFFormula(lambda, area spatialFormulaExpr, n int) string {
	if lambda.rat != nil && area.rat != nil {
		mu := probMul(lambda.rat, area.rat)
		sum := big.NewRat(0, 1)
		for i := 0; i <= n; i++ {
			term := probQuo(ratPowNonNegative(mu, i), new(big.Rat).SetInt(probabilityFactorialBig(i)))
			sum = probAdd(sum, term)
		}
		return spatialProductFormula(sum, "exp(-"+ratExpr(mu)+")", "")
	}
	mu := spatialPoissonParameter(lambda, area)
	terms := make([]string, 0, n+1)
	for i := 0; i <= n; i++ {
		if i == 0 {
			terms = append(terms, "1")
			continue
		}
		terms = append(terms, formatPowerExpr(mu, i)+"/"+probabilityFactorialBig(i).String())
	}
	return "exp(-" + mu + ")*(" + strings.Join(terms, " + ") + ")"
}

func spatialScaleFormula(length spatialFormulaExpr, u *big.Rat) string {
	if length.rat != nil {
		return ratExpr(probMul(length.rat, u))
	}
	return spatialProductFormula(u, length.raw, "")
}

func rayleighThetaFormula(lambda, x spatialFormulaExpr) string {
	coeff := big.NewRat(1, 1)
	factors := []string{"pi"}
	if lambda.rat != nil {
		coeff = probMul(coeff, lambda.rat)
	} else {
		factors = append(factors, lambda.raw)
	}
	if x.rat != nil {
		coeff = probMul(coeff, ratPowNonNegative(x.rat, 2))
	} else {
		factors = append(factors, formatPowerExpr(x.raw, 2))
	}
	return spatialProductFormula(coeff, append(factors, "")...)
}

func rayleighPDFFormula(lambda, x spatialFormulaExpr) string {
	coeff := big.NewRat(2, 1)
	factors := []string{"pi"}
	if lambda.rat != nil {
		coeff = probMul(coeff, lambda.rat)
	} else {
		factors = append(factors, lambda.raw)
	}
	if x.rat != nil {
		coeff = probMul(coeff, x.rat)
	} else {
		factors = append(factors, x.raw)
	}
	factors = append(factors, "exp(-"+rayleighThetaFormula(lambda, x)+")", "")
	return spatialProductFormula(coeff, factors...)
}

func rayleighMeanFormula(lambda spatialFormulaExpr) string {
	if lambda.rat != nil {
		return "1/(2*sqrt(" + ratExpr(lambda.rat) + "))"
	}
	return "1/(2*sqrt(" + lambda.raw + "))"
}

func rayleighVarianceFormula(lambda spatialFormulaExpr) string {
	if lambda.rat != nil {
		denomCoeff := probMul(big.NewRat(4, 1), lambda.rat)
		return "(4 - pi)/(" + spatialProductFormula(denomCoeff, "pi", "") + ")"
	}
	return "(4 - pi)/(4*pi*" + lambda.raw + ")"
}

func nearestNeighbor3DThetaFormula(lambda, x spatialFormulaExpr) string {
	coeff := big.NewRat(4, 3)
	factors := []string{"pi"}
	if lambda.rat != nil {
		coeff = probMul(coeff, lambda.rat)
	} else {
		factors = append(factors, lambda.raw)
	}
	if x.rat != nil {
		coeff = probMul(coeff, ratPowNonNegative(x.rat, 3))
	} else {
		factors = append(factors, formatPowerExpr(x.raw, 3))
	}
	return spatialProductFormula(coeff, append(factors, "")...)
}

func spatialExprFactor(expr spatialFormulaExpr) string {
	if expr.rat != nil {
		return ratExpr(expr.rat)
	}
	return expr.raw
}

func spatialProductFormula(coeff *big.Rat, factors ...string) string {
	c := new(big.Rat).Set(coeff)
	parts := make([]string, 0, len(factors)+1)
	for _, factor := range factors {
		factor = strings.TrimSpace(factor)
		if factor == "" || factor == "1" {
			continue
		}
		if value, ok := new(big.Rat).SetString(factor); ok {
			c = probMul(c, value)
			continue
		}
		parts = append(parts, factor)
	}
	if c.Sign() == 0 {
		return "0"
	}
	if !probEq(c, probOne) || len(parts) == 0 {
		parts = append([]string{ratExpr(c)}, parts...)
	}
	return strings.Join(parts, "*")
}
