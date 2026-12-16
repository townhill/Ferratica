package polynomial

import (
	"fmt"
	"math/big"
	"strings"
)

func ProbabilityIntegralTransformString(cdfExpr, variable, uExpr string) (string, error) {
	variable = normalizeStandaloneVariable(variable, "x")
	if _, err := parseStandaloneExpr(cdfExpr); err != nil {
		return "", err
	}
	u, err := parseStrictUnitRat(uExpr, "uniform observation u")
	if err != nil {
		return "", err
	}
	return formatBlumFields(
		"theorem = U=F(X) is Uniform(0,1)",
		"equation = "+strings.TrimSpace(cdfExpr)+" = "+ratExpr(u),
		"simulated_value = solve("+strings.TrimSpace(cdfExpr)+" = "+ratExpr(u)+", "+variable+")",
		"source = M343 Book 1 lines 2446-2508",
	), nil
}

func NormalSimulationTransformString(muExpr, sigmaExpr, zExpr string) (string, error) {
	mu, err := parseExactRationalStandalone(muExpr, "normal simulation mu")
	if err != nil {
		return "", err
	}
	sigma, err := parsePositiveRat(sigmaExpr, "normal simulation sigma")
	if err != nil {
		return "", err
	}
	z, err := parseExactRationalStandalone(zExpr, "standard normal observation z")
	if err != nil {
		return "", err
	}
	x := probAdd(mu, probMul(sigma, z))
	return formatBlumFields(
		"transform = x = sigma*z + mu",
		"mu = "+ratExpr(mu),
		"sigma = "+ratExpr(sigma),
		"z = "+ratExpr(z),
		"x = "+ratExpr(x),
		"source = M343 Book 1 lines 2539-2568",
	), nil
}

func ExponentialTableTransformString(lambdaExpr, yExpr string) (string, error) {
	lambda, err := parsePositiveRat(lambdaExpr, "exponential lambda")
	if err != nil {
		return "", err
	}
	y, err := parseNonNegativeRat(yExpr, "mean-one exponential observation")
	if err != nil {
		return "", err
	}
	x := probQuo(y, lambda)
	return formatBlumFields(
		"transform = x = y/lambda",
		"lambda = "+ratExpr(lambda),
		"mean_one_observation = "+ratExpr(y),
		"x = "+ratExpr(x),
		"source = M343 Book 1 lines 2524-2538",
	), nil
}

func DiscreteInverseCDFString(valuesExpr, probsExpr, uExpr string) (string, error) {
	values, probs, err := parseDiscreteInverseCDFInputs(valuesExpr, probsExpr)
	if err != nil {
		return "", err
	}
	u, err := parseStrictUnitRat(uExpr, "uniform observation u")
	if err != nil {
		return "", err
	}
	return formatDiscreteInverseCDFSelection(values, probs, u), nil
}

func BinomialInverseCDFString(nExpr, pExpr, uExpr string) (string, error) {
	n, err := parseNonNegativeIntExprLocal(nExpr, "binomial inverse-CDF n")
	if err != nil {
		return "", err
	}
	p, err := parseProbabilityRat(pExpr, "binomial inverse-CDF p")
	if err != nil {
		return "", err
	}
	u, err := parseStrictUnitRat(uExpr, "uniform observation u")
	if err != nil {
		return "", err
	}
	q := probSub(probOne, p)
	values := make([]*big.Rat, n+1)
	probs := make([]*big.Rat, n+1)
	for x := 0; x <= n; x++ {
		values[x] = big.NewRat(int64(x), 1)
		prob := new(big.Rat).SetInt(new(big.Int).Binomial(int64(n), int64(x)))
		prob.Mul(prob, ratPowNonNegative(p, x))
		prob.Mul(prob, ratPowNonNegative(q, n-x))
		probs[x] = prob
	}
	return formatDiscreteInverseCDFSelection(values, probs, u), nil
}

func parseDiscreteInverseCDFInputs(valuesExpr, probsExpr string) ([]*big.Rat, []*big.Rat, error) {
	values, err := parseExactRatVector(valuesExpr, "discrete inverse-CDF values")
	if err != nil {
		return nil, nil, err
	}
	probs, err := parseProbabilityRatVector(probsExpr, "discrete inverse-CDF probabilities")
	if err != nil {
		return nil, nil, err
	}
	if len(values) == 0 {
		return nil, nil, fmt.Errorf("discrete inverse-CDF values must be nonempty")
	}
	if len(values) != len(probs) {
		return nil, nil, fmt.Errorf("values and probabilities must have the same length")
	}
	total := new(big.Rat)
	for _, p := range probs {
		total.Add(total, p)
	}
	if !probEq(total, probOne) {
		return nil, nil, fmt.Errorf("probabilities must sum to 1, got %s", ratExpr(total))
	}
	return values, probs, nil
}

func formatDiscreteInverseCDFSelection(values, probs []*big.Rat, u *big.Rat) string {
	cdf := make([]*big.Rat, len(probs))
	cum := new(big.Rat)
	selected := len(probs) - 1
	for i, p := range probs {
		cum = probAdd(cum, p)
		cdf[i] = new(big.Rat).Set(cum)
		if u.Cmp(cdf[i]) <= 0 {
			selected = i
			break
		}
	}
	for i := selected + 1; i < len(probs); i++ {
		cum = probAdd(cum, probs[i])
		cdf[i] = new(big.Rat).Set(cum)
	}
	previousCDF := big.NewRat(0, 1)
	if selected > 0 {
		previousCDF = cdf[selected-1]
	}
	return formatBlumFields(
		"values = "+formatRatVector(values),
		"probabilities = "+formatRatVector(probs),
		"cdf = "+formatRatVector(cdf),
		"u = "+ratExpr(u),
		"selected_value = "+ratExpr(values[selected]),
		"criterion = F(previous) < u <= F(selected)",
		"inequality = "+ratExpr(previousCDF)+" < "+ratExpr(u)+" <= "+ratExpr(cdf[selected]),
		"source = M343 Book 1 lines 2569-2628",
	)
}
