package polynomial

import (
	"fmt"
	"math/big"
)

type homogeneousPoissonCountData struct {
	lambda    *big.Rat
	length    *big.Rat
	parameter *big.Rat
}

func PoissonProcessCountDataString(lambdaExpr, tExpr string) (string, error) {
	data, err := homogeneousPoissonCountDataFromLength(lambdaExpr, tExpr)
	if err != nil {
		return "", err
	}
	return formatHomogeneousPoissonCountData(data, "interval = (0,"+ratExpr(data.length)+"]", "source = M343 Book 2 lines 534-555 and 630-641"), nil
}

func PoissonProcessIntervalDataString(lambdaExpr, lowerExpr, upperExpr string) (string, error) {
	data, lower, upper, err := homogeneousPoissonCountDataFromInterval(lambdaExpr, lowerExpr, upperExpr)
	if err != nil {
		return "", err
	}
	return formatHomogeneousPoissonCountData(data, "interval = ("+ratExpr(lower)+","+ratExpr(upper)+"]", "source = M343 Book 2 lines 630-641"), nil
}

func PoissonProcessCountPMFString(lambdaExpr, tExpr, nExpr string) (string, error) {
	data, n, err := homogeneousPoissonCountArgs(lambdaExpr, tExpr, nExpr)
	if err != nil {
		return "", err
	}
	return poissonPMFExactRat(data.parameter, n), nil
}

func PoissonProcessCountCDFString(lambdaExpr, tExpr, nExpr string) (string, error) {
	data, n, err := homogeneousPoissonCountArgs(lambdaExpr, tExpr, nExpr)
	if err != nil {
		return "", err
	}
	return poissonCDFWithParameter(ratExpr(data.parameter), n), nil
}

func PoissonProcessCountAtLeastString(lambdaExpr, tExpr, nExpr string) (string, error) {
	data, n, err := homogeneousPoissonCountArgs(lambdaExpr, tExpr, nExpr)
	if err != nil {
		return "", err
	}
	if n == 0 {
		return "1", nil
	}
	return "1 - " + poissonCDFWithParameter(ratExpr(data.parameter), n-1), nil
}

func PoissonProcessIntervalPMFString(lambdaExpr, lowerExpr, upperExpr, nExpr string) (string, error) {
	data, _, _, err := homogeneousPoissonCountDataFromInterval(lambdaExpr, lowerExpr, upperExpr)
	if err != nil {
		return "", err
	}
	n, err := parseNonNegativeIntExprLocal(nExpr, "count n")
	if err != nil {
		return "", err
	}
	return poissonPMFExactRat(data.parameter, n), nil
}

func PoissonWaitingTimeDataString(lambdaExpr string) (string, error) {
	lambda, err := parsePositiveRat(lambdaExpr, "Poisson process rate lambda")
	if err != nil {
		return "", err
	}
	mean := probQuo(probOne, lambda)
	variance := probQuo(probOne, probMul(lambda, lambda))
	return formatBlumFields(
		"distribution = Exponential("+ratExpr(lambda)+")",
		"survival = P(T > t) = exp(-"+ratExpr(lambda)+"*t)",
		"cdf = P(T <= t) = 1 - exp(-"+ratExpr(lambda)+"*t)",
		"mean = "+ratExpr(mean),
		"variance = "+ratExpr(variance),
		"source = M343 Book 2 lines 771-915",
	), nil
}

func PoissonWaitingSurvivalString(lambdaExpr, tExpr string) (string, error) {
	lambda, t, err := parsePoissonRateAndNonnegativeTime(lambdaExpr, tExpr)
	if err != nil {
		return "", err
	}
	return "exp(-" + ratExpr(probMul(lambda, t)) + ")", nil
}

func PoissonWaitingCDFString(lambdaExpr, tExpr string) (string, error) {
	survival, err := PoissonWaitingSurvivalString(lambdaExpr, tExpr)
	if err != nil {
		return "", err
	}
	return "1 - " + survival, nil
}

func PoissonNthArrivalDataString(lambdaExpr, nExpr string) (string, error) {
	lambda, err := parsePositiveRat(lambdaExpr, "Poisson process rate lambda")
	if err != nil {
		return "", err
	}
	n, err := parsePositiveIntExpr(nExpr, "arrival index n")
	if err != nil {
		return "", err
	}
	nRat := big.NewRat(int64(n), 1)
	mean := probQuo(nRat, lambda)
	variance := probQuo(nRat, probMul(lambda, lambda))
	return formatBlumFields(
		"arrival = W_"+fmt.Sprint(n),
		"distribution = Gamma(shape="+fmt.Sprint(n)+", rate="+ratExpr(lambda)+")",
		"mean = "+ratExpr(mean),
		"variance = "+ratExpr(variance),
		"pdf = "+ratExpr(ratPowNonNegative(lambda, n))+"*t^"+fmt.Sprint(n-1)+"*exp(-"+ratExpr(lambda)+"*t)/"+probabilityFactorialBig(n-1).String(),
		"source = M343 Book 2 lines 657-681 and 923-951",
	), nil
}

func PoissonSimulationScaleString(lambdaExpr, tableValuesExpr string) (string, error) {
	lambda, err := parsePositiveRat(lambdaExpr, "Poisson process rate lambda")
	if err != nil {
		return "", err
	}
	values, err := parseNonNegativeRatVector(tableValuesExpr, "M(1) table value")
	if err != nil {
		return "", err
	}
	if len(values) == 0 {
		return "", fmt.Errorf("M(1) table values must be nonempty")
	}
	meanInterval := probQuo(probOne, lambda)
	waiting := make([]*big.Rat, len(values))
	arrivals := make([]*big.Rat, len(values))
	total := big.NewRat(0, 1)
	for i, value := range values {
		waiting[i] = probMul(meanInterval, value)
		total = probAdd(total, waiting[i])
		arrivals[i] = new(big.Rat).Set(total)
	}
	return formatBlumFields(
		"lambda = "+ratExpr(lambda),
		"mean_interval = "+ratExpr(meanInterval),
		"table_values_M1 = "+formatRatVector(values),
		"waiting_times = "+formatRatVector(waiting),
		"arrival_times = "+formatRatVector(arrivals),
		"formula = t_j = e_j/lambda",
		"source = M343 Book 2 lines 923-951",
	), nil
}

func PoissonRateFromMeanIntervalString(meanExpr string) (string, error) {
	mean, err := parsePositiveRat(meanExpr, "mean inter-event time")
	if err != nil {
		return "", err
	}
	return ratExpr(probQuo(probOne, mean)), nil
}

func PoissonMeanIntervalString(lambdaExpr string) (string, error) {
	lambda, err := parsePositiveRat(lambdaExpr, "Poisson process rate lambda")
	if err != nil {
		return "", err
	}
	return ratExpr(probQuo(probOne, lambda)), nil
}

func homogeneousPoissonCountArgs(lambdaExpr, tExpr, nExpr string) (*homogeneousPoissonCountData, int, error) {
	data, err := homogeneousPoissonCountDataFromLength(lambdaExpr, tExpr)
	if err != nil {
		return nil, 0, err
	}
	n, err := parseNonNegativeIntExprLocal(nExpr, "count n")
	if err != nil {
		return nil, 0, err
	}
	return data, n, nil
}

func homogeneousPoissonCountDataFromLength(lambdaExpr, tExpr string) (*homogeneousPoissonCountData, error) {
	lambda, t, err := parsePoissonRateAndNonnegativeTime(lambdaExpr, tExpr)
	if err != nil {
		return nil, err
	}
	return &homogeneousPoissonCountData{lambda: lambda, length: t, parameter: probMul(lambda, t)}, nil
}

func homogeneousPoissonCountDataFromInterval(lambdaExpr, lowerExpr, upperExpr string) (*homogeneousPoissonCountData, *big.Rat, *big.Rat, error) {
	lambda, err := parsePositiveRat(lambdaExpr, "Poisson process rate lambda")
	if err != nil {
		return nil, nil, nil, err
	}
	lower, err := parseNonNegativeRat(lowerExpr, "interval lower endpoint")
	if err != nil {
		return nil, nil, nil, err
	}
	upper, err := parseNonNegativeRat(upperExpr, "interval upper endpoint")
	if err != nil {
		return nil, nil, nil, err
	}
	if upper.Cmp(lower) < 0 {
		return nil, nil, nil, fmt.Errorf("interval upper endpoint must be >= lower endpoint")
	}
	length := probSub(upper, lower)
	return &homogeneousPoissonCountData{lambda: lambda, length: length, parameter: probMul(lambda, length)}, lower, upper, nil
}

func parsePoissonRateAndNonnegativeTime(lambdaExpr, tExpr string) (*big.Rat, *big.Rat, error) {
	lambda, err := parsePositiveRat(lambdaExpr, "Poisson process rate lambda")
	if err != nil {
		return nil, nil, err
	}
	t, err := parseNonNegativeRat(tExpr, "time t")
	if err != nil {
		return nil, nil, err
	}
	return lambda, t, nil
}

func formatHomogeneousPoissonCountData(data *homogeneousPoissonCountData, interval, source string) string {
	return formatBlumFields(
		"process = homogeneous_Poisson",
		"lambda = "+ratExpr(data.lambda),
		interval,
		"length = "+ratExpr(data.length),
		"parameter = "+ratExpr(data.parameter),
		"distribution = Poisson("+ratExpr(data.parameter)+")",
		"mean = "+ratExpr(data.parameter),
		"variance = "+ratExpr(data.parameter),
		"pmf = P(X=n)=exp(-"+ratExpr(data.parameter)+")*("+ratExpr(data.parameter)+")^n/n!",
		source,
	)
}
