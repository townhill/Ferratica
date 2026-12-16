package polynomial

import (
	"fmt"
	"math/big"
	"strings"
)

func SimpleBirthWaitingString(betaExpr, initialExpr, birthsExpr string) (string, error) {
	betaText, _, _, err := parseQueuePositiveRate(betaExpr, "birth rate beta")
	if err != nil {
		return "", err
	}
	initial, err := parsePositiveIntExpr(initialExpr, "initial population")
	if err != nil {
		return "", err
	}
	births, err := parseNonNegativeIntExprLocal(birthsExpr, "number of births")
	if err != nil {
		return "", err
	}

	rates := make([]string, births)
	for i := 0; i < births; i++ {
		rates[i] = "Exponential(" + queueMulExpr(fmt.Sprint(initial+i), betaText) + ")"
	}
	meanText := "0"
	varianceText := "0"
	if births > 0 {
		meanText = queueQuoExpr(ratExpr(birthDeathHarmonic(initial, births)), betaText)
		varianceText = queueQuoExpr(ratExpr(birthDeathHarmonicSquares(initial, births)), queuePowExpr(betaText, 2))
	}

	return formatBlumFields(
		"beta = "+betaText,
		"initial_population = "+fmt.Sprint(initial),
		"births = "+fmt.Sprint(births),
		"interbirth_distributions = "+birthDeathFormatList(rates),
		"mean_waiting_time = "+meanText,
		"variance_waiting_time = "+varianceText,
		"source = M343 Book 4 lines 288-360",
	), nil
}

func SimpleBirthProcessString(betaExpr, initialExpr, timeVar string) (string, error) {
	betaText, _, _, err := parseQueuePositiveRate(betaExpr, "birth rate beta")
	if err != nil {
		return "", err
	}
	initial, err := parsePositiveIntExpr(initialExpr, "initial population")
	if err != nil {
		return "", err
	}
	tVar := normalizeStandaloneVariable(timeVar, "t")
	pText := birthDeathNegExp(betaText, tVar)
	qText := bdSub("1", pText)
	pgfCore := bdQuo(
		bdMul("s", pText),
		bdSub("1", bdMul(qText, "s")),
	)
	fields := []string{
		"beta = " + betaText,
		"initial_population = " + fmt.Sprint(initial),
		"pgf = " + bdPow(pgfCore, initial),
		"pmf = binom(x-1," + fmt.Sprint(initial-1) + ")*(" + bdPow(pText, initial) + ")*(" + qText + ")^(x-" + fmt.Sprint(initial) + ") for x >= " + fmt.Sprint(initial),
		"mean_population = " + bdMul(fmt.Sprint(initial), birthDeathPosExp(betaText, tVar)),
		"source = M343 Book 4 lines 1461-1555",
	}
	if initial == 1 {
		fields = append(fields,
			"distribution = GeometricStart1("+pText+")",
			"tail_probability = P(X("+tVar+") > x) = ("+qText+")^x",
		)
	} else {
		fields = append(fields,
			"distribution = NegativeBinomialStart"+fmt.Sprint(initial)+"("+pText+")",
		)
	}
	return formatBlumFields(fields...), nil
}

func PureDeathProcessString(nuExpr, initialExpr, timeVar string) (string, error) {
	nuText, _, _, err := parseQueuePositiveRate(nuExpr, "death rate nu")
	if err != nil {
		return "", err
	}
	initial, err := parseNonNegativeIntExprLocal(initialExpr, "initial population")
	if err != nil {
		return "", err
	}
	tVar := normalizeStandaloneVariable(timeVar, "t")
	pText := birthDeathNegExp(nuText, tVar)
	qText := bdSub("1", pText)
	fields := []string{
		"nu = " + nuText,
		"initial_population = " + fmt.Sprint(initial),
		"next_death_from_population_x = Exponential(" + queueMulExpr("x", nuText) + ")",
		"pgf = " + bdPow(bdSub("1", bdMul(bdSub("1", "s"), pText)), initial),
		"distribution = Binomial(" + fmt.Sprint(initial) + ", " + pText + ")",
		"pmf = binom(" + fmt.Sprint(initial) + ",x)*(" + pText + ")^x*(" + qText + ")^(" + fmt.Sprint(initial) + "-x) for 0 <= x <= " + fmt.Sprint(initial),
		"mean_population = " + bdMul(fmt.Sprint(initial), pText),
		"variance_population = " + bdMul(fmt.Sprint(initial), pText, qText),
		"extinction_cdf = " + bdPow(qText, initial),
		"mean_time_to_extinction = " + queueQuoExpr(ratExpr(birthDeathHarmonic(1, initial)), nuText),
		"variance_time_to_extinction = " + queueQuoExpr(ratExpr(birthDeathHarmonicSquares(1, initial)), queuePowExpr(nuText, 2)),
		"source = M343 Book 4 lines 362-459 and 867-871",
	}
	return formatBlumFields(fields...), nil
}

func SimpleBirthDeathProcessString(betaExpr, nuExpr, initialExpr, timeVar string) (string, error) {
	betaText, betaRat, betaNumeric, err := parseQueueNonNegativeRate(betaExpr, "birth rate beta")
	if err != nil {
		return "", err
	}
	nuText, nuRat, nuNumeric, err := parseQueueNonNegativeRate(nuExpr, "death rate nu")
	if err != nil {
		return "", err
	}
	if betaNumeric && nuNumeric && betaRat.Sign() == 0 && nuRat.Sign() == 0 {
		return "", fmt.Errorf("at least one of beta or nu must be positive")
	}
	initial, err := parseNonNegativeIntExprLocal(initialExpr, "initial population")
	if err != nil {
		return "", err
	}
	tVar := normalizeStandaloneVariable(timeVar, "t")
	fields := []string{
		"beta = " + betaText,
		"nu = " + nuText,
		"initial_population = " + fmt.Sprint(initial),
		"overall_birth_rate = " + queueMulExpr(betaText, "x"),
		"overall_death_rate = " + queueMulExpr(nuText, "x"),
	}

	if birthDeathRatesEqual(betaText, nuText, betaRat, nuRat, betaNumeric, nuNumeric) {
		betaT := bdMul(betaText, tVar)
		numerator := bdSub(bdAdd(betaT, "s"), bdMul("s", betaT))
		denominator := bdSub(bdAdd(betaT, "1"), bdMul("s", betaT))
		fields = append(fields,
			"pgf = "+bdPow(bdQuo(numerator, denominator), initial),
			"mean_population = "+fmt.Sprint(initial),
			"extinction_by_time = "+bdPow(bdQuo(betaT, bdAdd(betaT, "1")), initial),
			"eventual_extinction_probability = 1",
			"source = M343 Book 4 lines 1884-2140 and 6403-6460",
		)
		return formatBlumFields(fields...), nil
	}

	deltaText := queueSubExpr(nuText, betaText)
	expDelta := birthDeathExp(deltaText, tVar)
	oneMinusS := bdSub("1", "s")
	nuMinusBetaS := bdSub(nuText, bdMul(betaText, "s"))
	numerator := bdSub(
		bdMul(nuText, oneMinusS),
		bdMul(nuMinusBetaS, expDelta),
	)
	denominator := bdSub(
		bdMul(betaText, oneMinusS),
		bdMul(nuMinusBetaS, expDelta),
	)
	extinctionByTime := bdPow(
		bdQuo(
			bdMul(nuText, bdSub("1", expDelta)),
			bdSub(betaText, bdMul(nuText, expDelta)),
		),
		initial,
	)
	fields = append(fields,
		"pgf = "+bdPow(bdQuo(numerator, denominator), initial),
		"mean_population = "+bdMul(fmt.Sprint(initial), birthDeathExp(queueSubExpr(betaText, nuText), tVar)),
		"extinction_by_time = "+extinctionByTime,
	)

	if betaNumeric && nuNumeric {
		switch betaRat.Cmp(nuRat) {
		case -1:
			fields = append(fields,
				"eventual_extinction_probability = 1",
				"survival_with_unbounded_growth_probability = 0",
			)
		case 1:
			ext := queuePowRat(probQuo(nuRat, betaRat), initial)
			fields = append(fields,
				"eventual_extinction_probability = "+ratExpr(ext),
				"survival_with_unbounded_growth_probability = "+ratExpr(probSub(probOne, ext)),
			)
		default:
			fields = append(fields, "eventual_extinction_probability = 1")
		}
	} else {
		fields = append(fields,
			"eventual_extinction_probability = piecewise(beta <= nu -> 1, beta > nu -> "+bdPow(queueQuoExpr(nuText, betaText), initial)+")",
			"survival_with_unbounded_growth_probability = piecewise(beta <= nu -> 0, beta > nu -> "+bdSub("1", bdPow(queueQuoExpr(nuText, betaText), initial))+")",
		)
	}
	fields = append(fields, "source = M343 Book 4 lines 1884-2140 and 6288-6468")
	return formatBlumFields(fields...), nil
}

func SimpleBirthDeathEmbeddedString(betaExpr, nuExpr, initialExpr string, thresholdExpr ...string) (string, error) {
	betaText, betaRat, _, err := parseQueuePositiveRate(betaExpr, "birth rate beta")
	if err != nil {
		return "", err
	}
	nuText, nuRat, _, err := parseQueuePositiveRate(nuExpr, "death rate nu")
	if err != nil {
		return "", err
	}
	initial, err := parsePositiveIntExpr(initialExpr, "initial population")
	if err != nil {
		return "", err
	}
	total := probAdd(betaRat, nuRat)
	pBirth := probQuo(betaRat, total)
	pDeath := probQuo(nuRat, total)
	fields := []string{
		"beta = " + betaText,
		"nu = " + nuText,
		"initial_population = " + fmt.Sprint(initial),
		"p_birth = " + ratExpr(pBirth),
		"p_death = " + ratExpr(pDeath),
		"embedded_chain = simple_random_walk_with_absorbing_state_0",
		"eventual_extinction_probability = " + ratExpr(casinoRuinProbability(pBirth, initial)),
	}
	if len(thresholdExpr) > 0 {
		threshold, err := parsePositiveIntExpr(thresholdExpr[0], "threshold population")
		if err != nil {
			return "", err
		}
		if initial > threshold {
			return "", fmt.Errorf("threshold population must satisfy initial_population <= threshold")
		}
		ruin := gamblerRuinProbability(pBirth, initial, threshold)
		fields = append(fields,
			"threshold_population = "+fmt.Sprint(threshold),
			"probability_die_out_before_threshold = "+ratExpr(ruin),
			"probability_hit_threshold_before_0 = "+ratExpr(probSub(probOne, ruin)),
		)
	}
	fields = append(fields, "source = M343 Book 4 lines 2039-2124")
	return formatBlumFields(fields...), nil
}

func ImmigrationDeathProcessString(lambdaExpr, nuExpr, initialExpr, timeVar string) (string, error) {
	lambdaText, _, _, err := parseQueuePositiveRate(lambdaExpr, "immigration rate lambda")
	if err != nil {
		return "", err
	}
	nuText, _, _, err := parseQueuePositiveRate(nuExpr, "death rate nu")
	if err != nil {
		return "", err
	}
	initial, err := parseNonNegativeIntExprLocal(initialExpr, "initial population")
	if err != nil {
		return "", err
	}
	tVar := normalizeStandaloneVariable(timeVar, "t")
	pText := birthDeathNegExp(nuText, tVar)
	qText := bdSub("1", pText)
	poissonMean := bdMul(queueQuoExpr(lambdaText, nuText), qText)
	fields := []string{
		"lambda = " + lambdaText,
		"nu = " + nuText,
		"initial_population = " + fmt.Sprint(initial),
		"initial_survivors_distribution = Binomial(" + fmt.Sprint(initial) + ", " + pText + ")",
		"immigrant_survivors_distribution = Poisson(" + poissonMean + ")",
		"pgf = " + bdMul(
			bdPow(bdSub("1", bdMul(bdSub("1", "s"), pText)), initial),
			bdExp(bdMul("-1", queueQuoExpr(lambdaText, nuText), bdSub("1", "s"), qText)),
		),
		"mean_population = " + bdAdd(bdMul(fmt.Sprint(initial), pText), poissonMean),
		"equilibrium_distribution = Poisson(" + queueQuoExpr(lambdaText, nuText) + ")",
		"source = M343 Book 4 lines 2148-2260",
	}
	return formatBlumFields(fields...), nil
}

func BirthDeathForwardString(betaExpr, nuExpr string, variable ...string) (string, error) {
	betaText, _, _, err := parseQueueRate(betaExpr)
	if err != nil {
		return "", fmt.Errorf("birth rate beta_x: %w", err)
	}
	nuText, _, _, err := parseQueueRate(nuExpr)
	if err != nil {
		return "", fmt.Errorf("death rate nu_x: %w", err)
	}
	tVar := "t"
	if len(variable) > 0 {
		tVar = normalizeStandaloneVariable(variable[0], "t")
	}
	xMinus1 := queueSubExpr("x", "1")
	xPlus1 := queueAddExpr("x", "1")
	betaXm1 := substituteFormulaString(betaText, "x", xMinus1)
	beta0 := substituteFormulaString(betaText, "x", "0")
	nuXp1 := substituteFormulaString(nuText, "x", xPlus1)
	nu1 := substituteFormulaString(nuText, "x", "1")
	return formatBlumFields(
		"beta_x = "+betaText,
		"nu_x = "+nuText,
		"convention = nu_0 = 0 and p_-1 = 0",
		"forward_equation_x0 = dp_0/d"+tVar+" = ("+nu1+")*p_1 - ("+beta0+")*p_0",
		"forward_equation_general = dp_x/d"+tVar+" = ("+betaXm1+")*p_(x-1) + ("+nuXp1+")*p_(x+1) - (("+betaText+") + ("+nuText+"))*p_x for x >= 1",
		"source = M343 Book 4 lines 1724-1847",
	), nil
}

func birthDeathHarmonic(start, count int) *big.Rat {
	sum := big.NewRat(0, 1)
	for i := 0; i < count; i++ {
		sum = probAdd(sum, big.NewRat(1, int64(start+i)))
	}
	return sum
}

func birthDeathHarmonicSquares(start, count int) *big.Rat {
	sum := big.NewRat(0, 1)
	for i := 0; i < count; i++ {
		den := int64(start + i)
		sum = probAdd(sum, big.NewRat(1, den*den))
	}
	return sum
}

func birthDeathFormatList(values []string) string {
	if len(values) == 0 {
		return "[]"
	}
	return "[" + strings.Join(values, ", ") + "]"
}

func birthDeathNegExp(rateText, timeVar string) string {
	return bdExp(bdMul("-1", rateText, timeVar))
}

func birthDeathPosExp(rateText, timeVar string) string {
	return bdExp(bdMul(rateText, timeVar))
}

func birthDeathExp(rateText, timeVar string) string {
	if timeVar == "1" {
		return bdExp(rateText)
	}
	return bdExp(bdMul(rateText, timeVar))
}

func birthDeathRatesEqual(betaText, nuText string, betaRat, nuRat *big.Rat, betaNumeric, nuNumeric bool) bool {
	if betaNumeric && nuNumeric {
		return betaRat.Cmp(nuRat) == 0
	}
	return betaText == nuText
}

func bdAdd(parts ...string) string {
	clean := make([]string, 0, len(parts))
	for _, part := range parts {
		part = strings.TrimSpace(part)
		if part == "" || part == "0" {
			continue
		}
		clean = append(clean, part)
	}
	if len(clean) == 0 {
		return "0"
	}
	if len(clean) == 1 {
		return clean[0]
	}
	return "(" + strings.Join(clean, " + ") + ")"
}

func bdSub(a, b string) string {
	a = strings.TrimSpace(a)
	b = strings.TrimSpace(b)
	switch {
	case a == "":
		a = "0"
	case b == "" || b == "0":
		return a
	}
	return "(" + a + " - " + b + ")"
}

func bdMul(parts ...string) string {
	clean := make([]string, 0, len(parts))
	negate := false
	for _, part := range parts {
		part = strings.TrimSpace(part)
		if part == "" || part == "1" {
			continue
		}
		if part == "-1" {
			negate = !negate
			continue
		}
		if part == "0" {
			return "0"
		}
		clean = append(clean, part)
	}
	if len(clean) == 0 {
		if negate {
			return "-1"
		}
		return "1"
	}
	product := ""
	if len(clean) == 1 {
		product = clean[0]
	} else {
		product = "(" + strings.Join(clean, "*") + ")"
	}
	if negate {
		return "(-" + product + ")"
	}
	return product
}

func bdQuo(a, b string) string {
	a = strings.TrimSpace(a)
	b = strings.TrimSpace(b)
	if a == "" {
		a = "0"
	}
	if b == "" || b == "1" {
		return a
	}
	return "(" + a + ")/(" + b + ")"
}

func bdPow(base string, n int) string {
	base = strings.TrimSpace(base)
	switch n {
	case 0:
		return "1"
	case 1:
		return base
	default:
		return "(" + base + ")^" + fmt.Sprint(n)
	}
}

func bdExp(arg string) string {
	return "exp(" + arg + ")"
}
