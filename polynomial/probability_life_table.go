package polynomial

import (
	"ferratica/ast"
	"fmt"
	"math/big"
	"strings"
)

func SurvivalFromPDFString(pdfExpr, variable string) (string, error) {
	variable = normalizeStandaloneVariable(variable, "x")
	if err := validateStandaloneExpression(pdfExpr); err != nil {
		return "", err
	}
	dummy := lifeTableDummyVariable(variable)
	density, err := substituteStandaloneVariable(pdfExpr, variable, dummy)
	if err != nil {
		return "", err
	}
	qFormula := "int(" + density + ", " + dummy + ", " + variable + ", inf)"
	return formatBlumFields(
		"pdf = "+strings.TrimSpace(pdfExpr),
		"Q("+variable+") = "+qFormula,
		"F("+variable+") = 1 - Q("+variable+")",
		"formula = Q(x)=P(X>x)=int_x^inf f(u)du=1-F(x)",
		"source = M343 Book 4 lines 4258-4269",
	), nil
}

func LifeExpectancyFromSurvivalString(qExpr, variable string, upperExpr ...string) (string, error) {
	variable = normalizeStandaloneVariable(variable, "x")
	if err := validateStandaloneExpression(qExpr); err != nil {
		return "", err
	}
	if len(upperExpr) > 1 {
		return "", fmt.Errorf("life_expectancy_from_survival accepts at most one optional finite upper endpoint")
	}
	upper := "inf"
	if len(upperExpr) == 1 {
		upper = strings.TrimSpace(upperExpr[0])
		if upper == "" {
			return "", fmt.Errorf("upper endpoint must be nonempty")
		}
	}
	expectation := "int(" + strings.TrimSpace(qExpr) + ", " + variable + ", 0, " + upper + ")"
	if upper != "inf" {
		expectation = lifeTableDefiniteIntegralOrFormula(qExpr, variable, "0", upper)
	}
	return formatBlumFields(
		"Q("+variable+") = "+strings.TrimSpace(qExpr),
		"e_0 = "+expectation,
		"formula = e_0=int_0^inf Q(x)dx",
		"source = M343 Book 4 lines 4272-4287",
	), nil
}

func MortalityFromSurvivalString(qExpr, variable string) (string, error) {
	variable = normalizeStandaloneVariable(variable, "x")
	if err := validateStandaloneExpression(qExpr); err != nil {
		return "", err
	}
	deriv, err := DifferentiateString(qExpr, variable)
	if err != nil {
		return "", err
	}
	raw := "-(" + deriv + ")/(" + strings.TrimSpace(qExpr) + ")"
	mortality := lifeTableSimplifyOrRaw(raw, variable)
	return formatBlumFields(
		"Q("+variable+") = "+strings.TrimSpace(qExpr),
		"dQ/d"+variable+" = "+deriv,
		"h("+variable+") = "+mortality,
		"formula = h(x)=-(1/Q(x))*dQ/dx",
		"source = M343 Book 4 lines 4325-4379",
	), nil
}

func SurvivalFromMortalityString(hExpr, variable string) (string, error) {
	variable = normalizeStandaloneVariable(variable, "x")
	if err := validateStandaloneExpression(hExpr); err != nil {
		return "", err
	}
	integral := lifeTableDefiniteIntegralOrFormula(hExpr, variable, "0", variable)
	survival := "exp(-(" + integral + "))"
	if !strings.Contains(integral, "int(") {
		survival = lifeTableSimplifyOrRaw(survival, variable)
	}
	return formatBlumFields(
		"h("+variable+") = "+strings.TrimSpace(hExpr),
		"cumulative_hazard = "+integral,
		"Q("+variable+") = "+survival,
		"formula = Q(x)=exp(-int_0^x h(u)du)",
		"source = M343 Book 4 lines 4349-4379",
	), nil
}

func PDFFromSurvivalString(qExpr, variable string) (string, error) {
	variable = normalizeStandaloneVariable(variable, "t")
	if err := validateStandaloneExpression(qExpr); err != nil {
		return "", err
	}
	deriv, err := DifferentiateString(qExpr, variable)
	if err != nil {
		return "", err
	}
	pdf := lifeTableSimplifyOrRaw("-("+deriv+")", variable)
	return formatBlumFields(
		"Q("+variable+") = "+strings.TrimSpace(qExpr),
		"dQ/d"+variable+" = "+deriv,
		"g("+variable+") = "+pdf,
		"formula = g(t)=-Q'(t)",
		"source = M343 Book 5 lines 1846-1856 and 2051-2113",
	), nil
}

func PDFFromHazardString(hExpr, variable string) (string, error) {
	variable = normalizeStandaloneVariable(variable, "t")
	if err := validateStandaloneExpression(hExpr); err != nil {
		return "", err
	}
	integral := lifeTableDefiniteIntegralOrFormula(hExpr, variable, "0", variable)
	survival := "exp(-(" + integral + "))"
	pdf := "(" + strings.TrimSpace(hExpr) + ")*(" + survival + ")"
	return formatBlumFields(
		"h("+variable+") = "+strings.TrimSpace(hExpr),
		"cumulative_hazard = "+integral,
		"Q("+variable+") = "+survival,
		"g("+variable+") = "+pdf,
		"formula = g(t)=h(t)Q(t), Q(t)=exp(-int_0^t h(u)du)",
		"source = M343 Book 5 lines 2051-2113",
	), nil
}

func RemainingLifetimeSurvivalString(qExpr, variable, ageExpr, futureExpr string) (string, error) {
	variable = normalizeStandaloneVariable(variable, "t")
	if err := validateStandaloneExpression(qExpr); err != nil {
		return "", err
	}
	ageAST, err := parseStandaloneExpr(ageExpr)
	if err != nil {
		return "", err
	}
	futureAST, err := parseStandaloneExpr(futureExpr)
	if err != nil {
		return "", err
	}
	ageFuture := ast.NewAdd(ageAST, futureAST)
	qAgeFuture, err := substituteSingleVarIntoString(qExpr, variable, ageFuture)
	if err != nil {
		return "", err
	}
	qAge, err := substituteSingleVarIntoString(qExpr, variable, ageAST)
	if err != nil {
		return "", err
	}
	remaining := lifeTableSimplifyOrRaw("("+qAgeFuture+")/("+qAge+")", variable)
	return formatBlumFields(
		"Q("+variable+") = "+strings.TrimSpace(qExpr),
		"age = "+strings.TrimSpace(ageExpr),
		"future_time = "+strings.TrimSpace(futureExpr),
		"P(T_age > future_time) = "+remaining,
		"formula = P(T_z>t)=Q(z+t)/Q(z)",
		"source = M343 Book 5 lines 1933-1978",
	), nil
}

func LifetimeAgingCriterionString(qExpr, variable, ageVariable, futureVariable string) (string, error) {
	variable = normalizeStandaloneVariable(variable, "t")
	ageVariable = normalizeStandaloneVariable(ageVariable, "z")
	futureVariable = normalizeStandaloneVariable(futureVariable, "u")
	if err := validateStandaloneExpression(qExpr); err != nil {
		return "", err
	}
	ageAST := ast.NewVariable(ageVariable)
	futureAST := ast.NewVariable(futureVariable)
	ageFuture := ast.NewAdd(ageAST, futureAST)
	qAgeFuture, err := substituteSingleVarIntoString(qExpr, variable, ageFuture)
	if err != nil {
		return "", err
	}
	qAge, err := substituteSingleVarIntoString(qExpr, variable, ageAST)
	if err != nil {
		return "", err
	}
	qFuture, err := substituteSingleVarIntoString(qExpr, variable, futureAST)
	if err != nil {
		return "", err
	}
	product := lifeTableSimplifyOrRaw("("+qAge+")*("+qFuture+")", variable)
	difference := lifeTableSimplifyOrRaw("("+product+") - ("+qAgeFuture+")", variable)
	return formatBlumFields(
		"Q("+variable+") = "+strings.TrimSpace(qExpr),
		"Q("+ageVariable+"+"+futureVariable+") = "+qAgeFuture,
		"Q("+ageVariable+")*Q("+futureVariable+") = "+product,
		"comparison = Q("+ageVariable+")Q("+futureVariable+") - Q("+ageVariable+"+"+futureVariable+") = "+difference,
		"NBU_if = comparison > 0 for all positive age and future time",
		"NWU_if = comparison < 0 for all positive age and future time",
		"memoryless_if = comparison = 0 for all positive age and future time",
		"source = M343 Book 5 lines 1933-2024",
	), nil
}

func LifetimeExponentialDataString(lambdaExpr string) (string, error) {
	lambda, err := lifeTableParameter(lambdaExpr, "lambda")
	if err != nil {
		return "", err
	}
	return formatBlumFields(
		"family = exponential lifetime",
		"pdf = "+lambda+"*exp(-"+lambda+"*t)",
		"cdf = 1 - exp(-"+lambda+"*t)",
		"survivor = exp(-"+lambda+"*t)",
		"mean = 1/("+lambda+")",
		"variance = 1/("+lambda+")^2",
		"hazard = "+lambda,
		"aging_class = memoryless; NBU/NWU comparison is equality",
		"source = M343 Book 5 lines 1858-1883 and 2059-2071",
	), nil
}

func LifetimeGamma2DataString(lambdaExpr string) (string, error) {
	lambda, err := lifeTableParameter(lambdaExpr, "lambda")
	if err != nil {
		return "", err
	}
	return formatBlumFields(
		"family = Gamma(2, lambda) lifetime",
		"pdf = ("+lambda+")^2*t*exp(-"+lambda+"*t)",
		"survivor = (1 + "+lambda+"*t)*exp(-"+lambda+"*t)",
		"mean = 2/("+lambda+")",
		"variance = 2/("+lambda+")^2",
		"hazard = ("+lambda+")^2*t/(1 + "+lambda+"*t)",
		"aging_class = NBU",
		"proof = Q(z)Q(t)-Q(z+t)=("+lambda+")^2*z*t*exp(-"+lambda+"*(z+t)) > 0",
		"source = M343 Book 5 lines 1908-1928, 2026-2048, and 2073-2090",
	), nil
}

func LifetimeUniformDataString(upperExpr string) (string, error) {
	upper, err := lifeTableParameter(upperExpr, "upper endpoint")
	if err != nil {
		return "", err
	}
	return formatBlumFields(
		"family = uniform lifetime U(0, a)",
		"a = "+upper,
		"pdf = 1/("+upper+") for 0<=t<="+upper,
		"cdf = t/("+upper+") for 0<=t<="+upper,
		"survivor = ("+upper+" - t)/("+upper+") for 0<=t<="+upper,
		"mean = "+upper+"/2",
		"variance = ("+upper+")^2/12",
		"hazard = 1/("+upper+" - t)",
		"aging_class = NBU on 0<z,0<t,z+t<"+upper,
		"proof = Q(z)Q(t)-Q(z+t)=z*t/("+upper+")^2 > 0",
		"source = M343 Book 5 lines 1884-1890, 1981-2024, and 2072-2078",
	), nil
}

func LifetimeParetoDataString(betaExpr, cExpr string) (string, error) {
	beta, err := lifeTableParameter(betaExpr, "beta")
	if err != nil {
		return "", err
	}
	c, err := lifeTableParameter(cExpr, "c")
	if err != nil {
		return "", err
	}
	return formatBlumFields(
		"family = Pareto-style lifetime",
		"pdf = "+beta+"*"+c+"/(1 + "+beta+"*t)^("+c+" + 1)",
		"survivor = 1/(1 + "+beta+"*t)^("+c+")",
		"mean = 1/("+beta+"*("+c+" - 1)) for "+c+" > 1",
		"hazard = "+beta+"*"+c+"/(1 + "+beta+"*t)",
		"aging_class = NWU",
		"proof = Q(z+t)/(Q(z)Q(t)) = ((1+"+beta+"*z)*(1+"+beta+"*t)/(1+"+beta+"*(z+t)))^("+c+") > 1",
		"source = M343 Book 5 lines 1892-1905, 1981-2024, and 2092-2096",
	), nil
}

func SurvivalWithExtraPoissonHazardString(q0Expr, lambdaExpr, variable string) (string, error) {
	variable = normalizeStandaloneVariable(variable, "t")
	if err := validateStandaloneExpression(q0Expr); err != nil {
		return "", err
	}
	lambda, err := lifeTableParameter(lambdaExpr, "surge rate lambda")
	if err != nil {
		return "", err
	}
	q0 := strings.TrimSpace(q0Expr)
	q1 := "(" + q0 + ")*exp(-(" + lambda + ")*" + variable + ")"
	q0Deriv, err := DifferentiateString(q0, variable)
	if err != nil {
		return "", err
	}
	h0 := "-(" + q0Deriv + ")/(" + q0 + ")"
	h1 := "(" + h0 + ") + (" + lambda + ")"
	return formatBlumFields(
		"baseline_survivor = "+q0,
		"surge_rate = "+lambda,
		"installed_survivor = "+q1,
		"baseline_hazard = "+h0,
		"installed_hazard = "+h1,
		"formula = Q1(t)=Q0(t)*exp(-lambda*t), h1(t)=h0(t)+lambda",
		"source = M343 Book 5 lines 6379-6397",
	), nil
}

func RenewalLengthBiasedDiscreteString(valuesExpr, probsExpr string) (string, error) {
	values, err := parsePositiveRatVector(valuesExpr, "lifetime support values")
	if err != nil {
		return "", err
	}
	probs, err := parseProbabilityRatVector(probsExpr, "lifetime probabilities")
	if err != nil {
		return "", err
	}
	if len(values) != len(probs) {
		return "", fmt.Errorf("lifetime values and probabilities must have the same length")
	}
	probSum := big.NewRat(0, 1)
	for _, p := range probs {
		probSum.Add(probSum, p)
	}
	if !probEq(probSum, probOne) {
		return "", fmt.Errorf("lifetime probabilities must sum to 1, got %s", ratExpr(probSum))
	}
	mu := big.NewRat(0, 1)
	for i := range values {
		mu.Add(mu, probMul(values[i], probs[i]))
	}
	if mu.Sign() == 0 {
		return "", fmt.Errorf("mean lifetime must be positive")
	}
	weighted := make([]*big.Rat, len(values))
	for i := range values {
		weighted[i] = probQuo(probMul(values[i], probs[i]), mu)
	}
	return formatBlumFields(
		"lifetime_values = "+formatRatVector(values),
		"lifetime_probabilities = "+formatRatVector(probs),
		"mean_lifetime = "+ratExpr(mu),
		"length_biased_probabilities = "+formatRatVector(weighted),
		"formula = P(W=w)=w*f_w/mu_T",
		"source = M343 Book 5 lines 2239-2267",
	), nil
}

func RenewalTotalLifetimeDensityString(pdfExpr, variable, meanExpr string) (string, error) {
	variable = normalizeStandaloneVariable(variable, "t")
	if err := validateStandaloneExpression(pdfExpr); err != nil {
		return "", err
	}
	mean, err := lifeTableParameter(meanExpr, "mean lifetime")
	if err != nil {
		return "", err
	}
	density := variable + "*(" + strings.TrimSpace(pdfExpr) + ")/(" + mean + ")"
	return formatBlumFields(
		"g("+variable+") = "+strings.TrimSpace(pdfExpr),
		"mu_T = "+mean,
		"f_W("+variable+") = "+density,
		"formula = f_W(w)=w*g(w)/mu_T",
		"interpretation = length-biased total lifetime of component in use at observer arrival",
		"source = M343 Book 5 lines 2294-2298",
	), nil
}

func RenewalResidualLifetimeDensityString(qExpr, variable, meanExpr string) (string, error) {
	variable = normalizeStandaloneVariable(variable, "t")
	if err := validateStandaloneExpression(qExpr); err != nil {
		return "", err
	}
	mean, err := lifeTableParameter(meanExpr, "mean lifetime")
	if err != nil {
		return "", err
	}
	density := "(" + strings.TrimSpace(qExpr) + ")/(" + mean + ")"
	return formatBlumFields(
		"Q("+variable+") = "+strings.TrimSpace(qExpr),
		"mu_T = "+mean,
		"f_V("+variable+") = "+density,
		"formula = f_V(v)=Q(v)/mu_T",
		"interpretation = residual lifetime of component in use at observer arrival",
		"source = M343 Book 5 lines 2407-2412",
	), nil
}

func EquilibriumFirstRenewalDensityString(qExpr, variable, meanExpr string) (string, error) {
	variable = normalizeStandaloneVariable(variable, "t")
	if err := validateStandaloneExpression(qExpr); err != nil {
		return "", err
	}
	mean, err := lifeTableParameter(meanExpr, "mean lifetime")
	if err != nil {
		return "", err
	}
	density := "(" + strings.TrimSpace(qExpr) + ")/(" + mean + ")"
	return formatBlumFields(
		"Q("+variable+") = "+strings.TrimSpace(qExpr),
		"mu_T = "+mean,
		"g*("+variable+") = "+density,
		"formula = g*(t)=Q(t)/mu_T",
		"interpretation = first-renewal density in the equilibrium renewal process",
		"source = M343 Book 5 lines 2483-2505",
	), nil
}

func EquilibriumRenewalFunctionString(meanExpr, timeExpr string) (string, error) {
	mean, err := lifeTableParameter(meanExpr, "mean lifetime")
	if err != nil {
		return "", err
	}
	timeExpr = strings.TrimSpace(timeExpr)
	if timeExpr == "" {
		return "", fmt.Errorf("time must be nonempty")
	}
	if err := validateStandaloneExpression(timeExpr); err != nil {
		return "", err
	}
	value := "(" + timeExpr + ")/(" + mean + ")"
	if timeRat, terr := parseExactRationalStandalone(timeExpr, "time"); terr == nil {
		if meanRat, merr := parseExactRationalStandalone(mean, "mean lifetime"); merr == nil && meanRat.Sign() > 0 {
			value = ratExpr(probQuo(timeRat, meanRat))
		}
	}
	return formatBlumFields(
		"mu_T = "+mean,
		"time = "+timeExpr,
		"mu*(t) = "+value,
		"formula = mu*(t)=t/mu_T",
		"source = M343 Book 5 lines 2514-2535",
	), nil
}

func RenewalTotalResidualMeansString(meanExpr, varianceExpr string) (string, error) {
	mean, err := lifeTableParameter(meanExpr, "mean lifetime")
	if err != nil {
		return "", err
	}
	variance, err := lifeTableParameter(varianceExpr, "lifetime variance")
	if err != nil {
		return "", err
	}
	totalMean := "(" + mean + ") + (" + variance + ")/(" + mean + ")"
	residualMean := "1/2*((" + mean + ") + (" + variance + ")/(" + mean + "))"
	if meanRat, merr := parseExactRationalStandalone(mean, "mean lifetime"); merr == nil && meanRat.Sign() > 0 {
		if varRat, verr := parseExactRationalStandalone(variance, "lifetime variance"); verr == nil {
			totalRat := probAdd(meanRat, probQuo(varRat, meanRat))
			totalMean = ratExpr(totalRat)
			residualMean = ratExpr(probQuo(totalRat, big.NewRat(2, 1)))
		}
	}
	return formatBlumFields(
		"mu_T = "+mean,
		"sigma_T^2 = "+variance,
		"E(W) = "+totalMean,
		"E(V) = "+residualMean,
		"formula_total = E(W)=mu_T+sigma_T^2/mu_T",
		"formula_residual = E(V)=1/2*E(W)",
		"source = M343 Book 5 lines 2357-2363, 2460-2464, and 6327-6341",
	), nil
}

func LifeTableExpectationString(agesExpr, livesExpr, scaleExpr string) (string, error) {
	ages, lives, err := parseLifeTableAgesAndLives(agesExpr, livesExpr)
	if err != nil {
		return "", err
	}
	scale, err := parsePositiveRat(scaleExpr, "life table scale")
	if err != nil {
		return "", err
	}
	areas := make([]*big.Rat, len(ages)-1)
	totalScaled := big.NewRat(0, 1)
	for i := 0; i < len(ages)-1; i++ {
		width := probSub(ages[i+1], ages[i])
		heightSum := probAdd(lives[i], lives[i+1])
		areas[i] = probQuo(probMul(width, heightSum), big.NewRat(2, 1))
		totalScaled.Add(totalScaled, areas[i])
	}
	expectation := probQuo(totalScaled, scale)
	return formatBlumFields(
		"ages = "+formatRatVector(ages),
		"life_table_counts = "+formatRatVector(lives),
		"scale = "+ratExpr(scale),
		"trapezoid_scaled_areas = "+formatRatVector(areas),
		"scaled_total_area = "+ratExpr(totalScaled),
		"e_0 = "+ratExpr(expectation),
		"formula = sum_i (x_{i+1}-x_i)*(l_i+l_{i+1})/(2*scale)",
		"source = M343 Book 4 lines 4512-4541",
	), nil
}

func LifeTableIntervalMortalityString(agesExpr, livesExpr string) (string, error) {
	ages, lives, err := parseLifeTableAgesAndLives(agesExpr, livesExpr)
	if err != nil {
		return "", err
	}
	rates := make([]*big.Rat, len(ages)-1)
	intervals := make([]string, len(ages)-1)
	for i := 0; i < len(ages)-1; i++ {
		width := probSub(ages[i+1], ages[i])
		den := probMul(width, probAdd(lives[i], lives[i+1]))
		if den.Sign() == 0 {
			return "", fmt.Errorf("life table interval %d has zero denominator in mortality estimate", i)
		}
		rates[i] = probQuo(probMul(big.NewRat(2, 1), probSub(lives[i], lives[i+1])), den)
		intervals[i] = "[" + ratExpr(ages[i]) + ", " + ratExpr(ages[i+1]) + "]"
	}
	return formatBlumFields(
		"ages = "+formatRatVector(ages),
		"life_table_counts = "+formatRatVector(lives),
		"intervals = ["+strings.Join(intervals, ", ")+"]",
		"m_x = "+formatRatVector(rates),
		"formula = m_x=2*(l_x-l_{x+k})/(k*(l_x+l_{x+k}))",
		"source = M343 Book 4 lines 4551-4580",
	), nil
}

func StationaryAgeDensityString(qExpr, variable string, e0Expr ...string) (string, error) {
	variable = normalizeStandaloneVariable(variable, "x")
	if err := validateStandaloneExpression(qExpr); err != nil {
		return "", err
	}
	if len(e0Expr) > 1 {
		return "", fmt.Errorf("stationary_age_density accepts at most one optional e0 value")
	}
	e0 := "int(" + strings.TrimSpace(qExpr) + ", " + variable + ", 0, inf)"
	if len(e0Expr) == 1 {
		e0Rat, err := parsePositiveRat(e0Expr[0], "e0")
		if err != nil {
			return "", err
		}
		e0 = ratExpr(e0Rat)
	}
	density := "(" + strings.TrimSpace(qExpr) + ")/(" + e0 + ")"
	if !strings.Contains(e0, "int(") {
		density = lifeTableSimplifyOrRaw(density, variable)
	}
	return formatBlumFields(
		"Q("+variable+") = "+strings.TrimSpace(qExpr),
		"e_0 = "+e0,
		"g("+variable+") = "+density,
		"formula = g(x)=Q(x)/e_0",
		"source = M343 Book 4 lines 4614-4842 and 4970-4976",
	), nil
}

func StableAgeDensityString(qExpr, variable, thetaExpr string) (string, error) {
	variable = normalizeStandaloneVariable(variable, "x")
	if err := validateStandaloneExpression(qExpr); err != nil {
		return "", err
	}
	if err := validateStandaloneExpression(thetaExpr); err != nil {
		return "", err
	}
	dummy := lifeTableDummyVariable(variable)
	qDummy, err := substituteStandaloneVariable(qExpr, variable, dummy)
	if err != nil {
		return "", err
	}
	theta := strings.TrimSpace(thetaExpr)
	normalizer := "int(exp(-(" + theta + ")*" + dummy + ")*(" + qDummy + "), " + dummy + ", 0, inf)"
	density := "exp(-(" + theta + ")*" + variable + ")*(" + strings.TrimSpace(qExpr) + ")/(" + normalizer + ")"
	return formatBlumFields(
		"Q("+variable+") = "+strings.TrimSpace(qExpr),
		"theta = "+theta,
		"normalizer = "+normalizer,
		"g("+variable+") = "+density,
		"formula = g(x)=exp(-theta*x)Q(x)/int_0^inf exp(-theta*u)Q(u)du",
		"source = M343 Book 4 lines 4885-5080",
	), nil
}

func PopulationPyramidBinsString(densityExpr, variable, boundsExpr string) (string, error) {
	variable = normalizeStandaloneVariable(variable, "x")
	if err := validateStandaloneExpression(densityExpr); err != nil {
		return "", err
	}
	bounds, err := parseExactRatVector(boundsExpr, "population pyramid bounds")
	if err != nil {
		return "", err
	}
	if len(bounds) < 2 {
		return "", fmt.Errorf("population pyramid bounds must contain at least two ages")
	}
	for i := 1; i < len(bounds); i++ {
		if bounds[i].Cmp(bounds[i-1]) <= 0 {
			return "", fmt.Errorf("population pyramid bounds must be strictly increasing")
		}
	}
	proportions := make([]string, len(bounds)-1)
	intervals := make([]string, len(bounds)-1)
	for i := 0; i < len(bounds)-1; i++ {
		lower := ratExpr(bounds[i])
		upper := ratExpr(bounds[i+1])
		proportions[i] = lifeTableDefiniteIntegralOrFormula(densityExpr, variable, lower, upper)
		intervals[i] = "[" + lower + ", " + upper + "]"
	}
	return formatBlumFields(
		"density = "+strings.TrimSpace(densityExpr),
		"bounds = "+formatRatVector(bounds),
		"intervals = ["+strings.Join(intervals, ", ")+"]",
		"bin_proportions = ["+strings.Join(proportions, ", ")+"]",
		"formula = bin_i=int_{a_i}^{a_{i+1}} g(x)dx",
		"source = M343 Book 4 lines 5097-5160",
	), nil
}

func parseLifeTableAgesAndLives(agesExpr, livesExpr string) ([]*big.Rat, []*big.Rat, error) {
	ages, err := parseExactRatVector(agesExpr, "life table ages")
	if err != nil {
		return nil, nil, err
	}
	lives, err := parseNonNegativeRatVector(livesExpr, "life table counts")
	if err != nil {
		return nil, nil, err
	}
	if len(ages) < 2 {
		return nil, nil, fmt.Errorf("life table ages must contain at least two entries")
	}
	if len(ages) != len(lives) {
		return nil, nil, fmt.Errorf("life table ages and counts must have the same length")
	}
	for i := 1; i < len(ages); i++ {
		if ages[i].Cmp(ages[i-1]) <= 0 {
			return nil, nil, fmt.Errorf("life table ages must be strictly increasing")
		}
		if lives[i].Cmp(lives[i-1]) > 0 {
			return nil, nil, fmt.Errorf("life table counts must be nonincreasing")
		}
	}
	if lives[0].Sign() == 0 {
		return nil, nil, fmt.Errorf("initial life table count must be positive")
	}
	return ages, lives, nil
}

func lifeTableDefiniteIntegralOrFormula(expr, variable, lower, upper string) string {
	primitive, err := integrateStringSentinel(expr, variable)
	if err == nil && strings.TrimSpace(primitive) != "" && !strings.Contains(strings.ToLower(primitive), "non-elementary") {
		if lowerAST, lerr := parseStandaloneExpr(lower); lerr == nil {
			if upperAST, uerr := parseStandaloneExpr(upper); uerr == nil {
				upperValue, uerr := substituteSingleVarIntoString(primitive, variable, upperAST)
				lowerValue, lerr := substituteSingleVarIntoString(primitive, variable, lowerAST)
				if uerr == nil && lerr == nil {
					return lifeTableSimplifyOrRaw("("+upperValue+") - ("+lowerValue+")", variable)
				}
			}
		}
	}
	return definiteIntegralOrFormula(expr, variable, lower, upper)
}

func lifeTableSimplifyOrRaw(expr, variable string) string {
	simplified, err := SimplifyString(expr, variable)
	if err == nil && strings.TrimSpace(simplified) != "" {
		return simplified
	}
	return expr
}

func substituteStandaloneVariable(expr, from, to string) (string, error) {
	parsed, err := parseStandaloneExpr(expr)
	if err != nil {
		return "", err
	}
	parsed = normalizeStandaloneExpr(parsed, from)
	subbed := substituteSymbolAST(parsed, from, ast.NewVariable(to))
	return ast.Format(subbed), nil
}

func lifeTableDummyVariable(variable string) string {
	switch variable {
	case "u":
		return "v"
	case "v":
		return "u"
	default:
		return "u"
	}
}

func lifeTableParameter(expr, name string) (string, error) {
	expr = strings.TrimSpace(expr)
	if expr == "" {
		return "", fmt.Errorf("%s must be nonempty", name)
	}
	if err := validateStandaloneExpression(expr); err != nil {
		return "", err
	}
	return expr, nil
}
