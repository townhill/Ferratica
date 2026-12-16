package polynomial

import (
	"fmt"
	"math/big"
)

type eventSizeMomentData struct {
	values         []*big.Rat
	probabilities  []*big.Rat
	probabilitySum *big.Rat
	mean           *big.Rat
	secondMoment   *big.Rat
	variance       *big.Rat
}

type compoundPoissonData struct {
	lambda         *big.Rat
	t              *big.Rat
	mu             *big.Rat
	varianceY      *big.Rat
	lambdaT        *big.Rat
	mean           *big.Rat
	variance       *big.Rat
	index          *big.Rat
	classification string
}

func EventSizeMomentsString(valuesExpr, probabilitiesExpr string) (string, error) {
	data, err := eventSizeMoments(valuesExpr, probabilitiesExpr)
	if err != nil {
		return "", err
	}
	return formatBlumFields(
		"values = "+formatRatVector(data.values),
		"probabilities = "+formatRatVector(data.probabilities),
		"probability_sum = "+ratExpr(data.probabilitySum),
		"mean = "+ratExpr(data.mean),
		"second_moment = "+ratExpr(data.secondMoment),
		"variance = "+ratExpr(data.variance),
		"source = M343 Book 2 lines 1648-1657 and solutions 3308-3326",
	), nil
}

func CompoundPoissonDataString(lambdaExpr, tExpr, muExpr, varianceExpr string) (string, error) {
	data, err := compoundPoissonDataFromInputs(lambdaExpr, tExpr, muExpr, varianceExpr)
	if err != nil {
		return "", err
	}
	return formatCompoundPoissonData(data, "source = M343 Book 2 lines 1494-1632 and 1691-1772"), nil
}

func CompoundPoissonFromTableString(lambdaExpr, tExpr, valuesExpr, probabilitiesExpr string) (string, error) {
	moments, err := eventSizeMoments(valuesExpr, probabilitiesExpr)
	if err != nil {
		return "", err
	}
	lambda, t, err := parseCompoundPoissonRateTime(lambdaExpr, tExpr)
	if err != nil {
		return "", err
	}
	data, err := compoundPoissonDataFromRats(lambda, t, moments.mean, moments.variance)
	if err != nil {
		return "", err
	}
	fields := compoundPoissonFields(data)
	fields = append([]string{
		"values = " + formatRatVector(moments.values),
		"probabilities = " + formatRatVector(moments.probabilities),
		"event_size_mean = " + ratExpr(moments.mean),
		"event_size_variance = " + ratExpr(moments.variance),
	}, fields...)
	fields = append(fields, "source = M343 Book 2 lines 1648-1657 and solutions 3308-3326")
	return formatBlumFields(fields...), nil
}

func CompoundPoissonIndexString(muExpr, varianceExpr string) (string, error) {
	mu, err := parsePositiveRat(muExpr, "event-size mean mu")
	if err != nil {
		return "", err
	}
	varianceY, err := parseNonNegativeRat(varianceExpr, "event-size variance")
	if err != nil {
		return "", err
	}
	index := compoundPoissonIndex(mu, varianceY)
	return formatBlumFields(
		"index = "+ratExpr(index),
		"formula = sigma^2/mu + mu",
		"classification = "+dispersionClassification(index),
		"source = M343 Book 2 lines 1691-1772",
	), nil
}

func PointProcessDispersionString(meanExpr, varianceExpr string) (string, error) {
	mean, err := parsePositiveRat(meanExpr, "point-process mean")
	if err != nil {
		return "", err
	}
	variance, err := parseNonNegativeRat(varianceExpr, "point-process variance")
	if err != nil {
		return "", err
	}
	index := probQuo(variance, mean)
	return formatBlumFields(
		"mean = "+ratExpr(mean),
		"variance = "+ratExpr(variance),
		"index = "+ratExpr(index),
		"formula = V[X(t)]/E[X(t)]",
		"classification = "+dispersionClassification(index),
		"source = M343 Book 2 lines 1691-1728",
	), nil
}

func CompoundPoissonGeometricG1DataString(lambdaExpr, tExpr, pExpr string) (string, error) {
	p, q, err := parseStrictProbabilityWithComplement(pExpr, "geometric G1 p")
	if err != nil {
		return "", err
	}
	mu := probQuo(probOne, p)
	varianceY := probQuo(q, probMul(p, p))
	data, err := compoundPoissonDataFromRateTimeInputs(lambdaExpr, tExpr, mu, varianceY)
	if err != nil {
		return "", err
	}
	fields := append([]string{"event_size_distribution = GeometricG1(" + ratExpr(p) + ")"}, compoundPoissonFields(data)...)
	fields = append(fields, "source = M343 Book 2 lines 1527-1544 and 1638-1646")
	return formatBlumFields(fields...), nil
}

func CompoundPoissonGeometricG0DataString(lambdaExpr, tExpr, alphaExpr string) (string, error) {
	alpha, q, err := parseStrictProbabilityWithComplement(alphaExpr, "geometric G0 alpha")
	if err != nil {
		return "", err
	}
	mu := probQuo(alpha, q)
	varianceY := probQuo(alpha, probMul(q, q))
	data, err := compoundPoissonDataFromRateTimeInputs(lambdaExpr, tExpr, mu, varianceY)
	if err != nil {
		return "", err
	}
	fields := append([]string{"event_size_distribution = GeometricG0(" + ratExpr(alpha) + ")"}, compoundPoissonFields(data)...)
	fields = append(fields, "source = M343 Book 2 lines 1659-1667 and solutions 3328-3345")
	return formatBlumFields(fields...), nil
}

func CompoundPoissonBernoulliDataString(lambdaExpr, tExpr, pExpr string) (string, error) {
	p, err := parseProbabilityRat(pExpr, "Bernoulli p")
	if err != nil {
		return "", err
	}
	q := probSub(probOne, p)
	varianceY := probMul(p, q)
	data, err := compoundPoissonDataFromRateTimeInputs(lambdaExpr, tExpr, p, varianceY)
	if err != nil {
		return "", err
	}
	fields := append([]string{"event_size_distribution = Bernoulli(" + ratExpr(p) + ")"}, compoundPoissonFields(data)...)
	fields = append(fields, "source = M343 Book 2 lines 1546-1557 and Activity 7.3")
	return formatBlumFields(fields...), nil
}

func CompoundPoissonPoissonSizeDataString(lambdaExpr, tExpr, muExpr string) (string, error) {
	mu, err := parsePositiveRat(muExpr, "Poisson event-size mean")
	if err != nil {
		return "", err
	}
	data, err := compoundPoissonDataFromRateTimeInputs(lambdaExpr, tExpr, mu, mu)
	if err != nil {
		return "", err
	}
	fields := append([]string{"event_size_distribution = Poisson(" + ratExpr(mu) + ")"}, compoundPoissonFields(data)...)
	fields = append(fields, "source = M343 Book 2 lines 1748-1758 and solutions 3835-3843")
	return formatBlumFields(fields...), nil
}

func eventSizeMoments(valuesExpr, probabilitiesExpr string) (*eventSizeMomentData, error) {
	values, err := parseNonNegativeRatVector(valuesExpr, "event-size value")
	if err != nil {
		return nil, err
	}
	probabilities, err := parseProbabilityRatVector(probabilitiesExpr, "event-size probability")
	if err != nil {
		return nil, err
	}
	if len(values) == 0 {
		return nil, fmt.Errorf("event-size table must be nonempty")
	}
	if len(values) != len(probabilities) {
		return nil, fmt.Errorf("event-size values and probabilities must have the same length")
	}
	probabilitySum := big.NewRat(0, 1)
	mean := big.NewRat(0, 1)
	secondMoment := big.NewRat(0, 1)
	for i := range values {
		probabilitySum = probAdd(probabilitySum, probabilities[i])
		mean = probAdd(mean, probMul(values[i], probabilities[i]))
		secondMoment = probAdd(secondMoment, probMul(probMul(values[i], values[i]), probabilities[i]))
	}
	if !probEq(probabilitySum, probOne) {
		return nil, fmt.Errorf("event-size probabilities must sum to 1")
	}
	variance := probSub(secondMoment, probMul(mean, mean))
	if variance.Sign() < 0 {
		return nil, fmt.Errorf("event-size variance is negative")
	}
	return &eventSizeMomentData{
		values:         values,
		probabilities:  probabilities,
		probabilitySum: probabilitySum,
		mean:           mean,
		secondMoment:   secondMoment,
		variance:       variance,
	}, nil
}

func compoundPoissonDataFromInputs(lambdaExpr, tExpr, muExpr, varianceExpr string) (*compoundPoissonData, error) {
	lambda, t, err := parseCompoundPoissonRateTime(lambdaExpr, tExpr)
	if err != nil {
		return nil, err
	}
	mu, err := parsePositiveRat(muExpr, "event-size mean mu")
	if err != nil {
		return nil, err
	}
	varianceY, err := parseNonNegativeRat(varianceExpr, "event-size variance")
	if err != nil {
		return nil, err
	}
	return compoundPoissonDataFromRats(lambda, t, mu, varianceY)
}

func compoundPoissonDataFromRateTimeInputs(lambdaExpr, tExpr string, mu, varianceY *big.Rat) (*compoundPoissonData, error) {
	lambda, t, err := parseCompoundPoissonRateTime(lambdaExpr, tExpr)
	if err != nil {
		return nil, err
	}
	return compoundPoissonDataFromRats(lambda, t, mu, varianceY)
}

func parseCompoundPoissonRateTime(lambdaExpr, tExpr string) (*big.Rat, *big.Rat, error) {
	lambda, err := parsePositiveRat(lambdaExpr, "compound Poisson rate lambda")
	if err != nil {
		return nil, nil, err
	}
	t, err := parsePositiveRat(tExpr, "time t")
	if err != nil {
		return nil, nil, err
	}
	return lambda, t, nil
}

func compoundPoissonDataFromRats(lambda, t, mu, varianceY *big.Rat) (*compoundPoissonData, error) {
	if mu.Sign() <= 0 {
		return nil, fmt.Errorf("event-size mean mu must be positive")
	}
	if varianceY.Sign() < 0 {
		return nil, fmt.Errorf("event-size variance must be nonnegative")
	}
	lambdaT := probMul(lambda, t)
	mean := probMul(mu, lambdaT)
	variance := probMul(lambdaT, probAdd(varianceY, probMul(mu, mu)))
	index := compoundPoissonIndex(mu, varianceY)
	return &compoundPoissonData{
		lambda:         lambda,
		t:              t,
		mu:             mu,
		varianceY:      varianceY,
		lambdaT:        lambdaT,
		mean:           mean,
		variance:       variance,
		index:          index,
		classification: dispersionClassification(index),
	}, nil
}

func compoundPoissonIndex(mu, varianceY *big.Rat) *big.Rat {
	return probAdd(probQuo(varianceY, mu), mu)
}

func formatCompoundPoissonData(data *compoundPoissonData, source string) string {
	fields := compoundPoissonFields(data)
	fields = append(fields, source)
	return formatBlumFields(fields...)
}

func compoundPoissonFields(data *compoundPoissonData) []string {
	return []string{
		"lambda = " + ratExpr(data.lambda),
		"t = " + ratExpr(data.t),
		"lambda_t = " + ratExpr(data.lambdaT),
		"event_size_mean_mu = " + ratExpr(data.mu),
		"event_size_variance_sigma2 = " + ratExpr(data.varianceY),
		"mean = " + ratExpr(data.mean),
		"variance = " + ratExpr(data.variance),
		"index = " + ratExpr(data.index),
		"mean_formula = mu*lambda*t",
		"variance_formula = lambda*t*(sigma^2 + mu^2)",
		"index_formula = sigma^2/mu + mu",
		"classification = " + data.classification,
	}
}

func dispersionClassification(index *big.Rat) string {
	switch index.Cmp(probOne) {
	case -1:
		return "regular_less_variable_than_poisson"
	case 1:
		return "overdispersed_more_variable_than_poisson"
	default:
		return "poisson_like_random_reference"
	}
}
