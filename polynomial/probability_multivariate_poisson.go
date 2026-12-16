package polynomial

import (
	"fmt"
	"math/big"
	"strings"
)

type multivariatePoissonSplitData struct {
	lambda        *big.Rat
	probabilities []*big.Rat
	rates         []*big.Rat
}

type multivariatePoissonSuperpositionData struct {
	rates         []*big.Rat
	totalRate     *big.Rat
	probabilities []*big.Rat
}

func MultivariatePoissonSplitString(lambdaExpr, probabilitiesExpr string) (string, error) {
	data, err := multivariatePoissonSplit(lambdaExpr, probabilitiesExpr)
	if err != nil {
		return "", err
	}
	return formatBlumFields(
		"total_rate = "+ratExpr(data.lambda),
		"type_probabilities = "+formatRatVector(data.probabilities),
		"type_rates = "+formatRatVector(data.rates),
		"component_law = independent Poisson processes with rates lambda_i = lambda*p_i",
		"source = M343 Book 2 lines 974-993",
	), nil
}

func MultivariatePoissonSuperposeString(ratesExpr string) (string, error) {
	data, err := multivariatePoissonSuperposition(ratesExpr)
	if err != nil {
		return "", err
	}
	return formatBlumFields(
		"component_rates = "+formatRatVector(data.rates),
		"total_rate = "+ratExpr(data.totalRate),
		"type_probabilities = "+formatRatVector(data.probabilities),
		"superposed_process = Poisson_process("+ratExpr(data.totalRate)+")",
		"source = M343 Book 2 lines 1025-1035",
	), nil
}

func MultivariatePoissonTypeProbabilitiesString(ratesExpr string) (string, error) {
	data, err := multivariatePoissonSuperposition(ratesExpr)
	if err != nil {
		return "", err
	}
	return formatBlumFields(
		"component_rates = "+formatRatVector(data.rates),
		"total_rate = "+ratExpr(data.totalRate),
		"type_probabilities = "+formatRatVector(data.probabilities),
		"formula = p_i = lambda_i/(lambda_1 + ... + lambda_k)",
		"source = M343 Book 2 lines 1025-1035",
	), nil
}

func MultivariatePoissonTypePMFString(lambdaExpr, probabilitiesExpr, typeIndexExpr, tExpr, nExpr string) (string, error) {
	data, err := multivariatePoissonSplit(lambdaExpr, probabilitiesExpr)
	if err != nil {
		return "", err
	}
	index, err := parseOneBasedIndex(typeIndexExpr, len(data.rates), "type index")
	if err != nil {
		return "", err
	}
	t, err := parsePositiveRat(tExpr, "time t")
	if err != nil {
		return "", err
	}
	n, err := parseNonNegativeIntExprLocal(nExpr, "count n")
	if err != nil {
		return "", err
	}
	mu := probMul(data.rates[index], t)
	return poissonPMFExactRat(mu, n), nil
}

func MultivariatePoissonJointPMFString(lambdaExpr, probabilitiesExpr, tExpr, countsExpr string) (string, error) {
	data, err := multivariatePoissonSplit(lambdaExpr, probabilitiesExpr)
	if err != nil {
		return "", err
	}
	t, err := parsePositiveRat(tExpr, "time t")
	if err != nil {
		return "", err
	}
	counts, err := parseNonNegativeIntVector(countsExpr, "count")
	if err != nil {
		return "", err
	}
	if len(counts) != len(data.rates) {
		return "", fmt.Errorf("counts vector length must match probability vector length")
	}
	coefficient := big.NewRat(1, 1)
	for i, count := range counts {
		mu := probMul(data.rates[i], t)
		term := probQuo(ratPowNonNegative(mu, count), new(big.Rat).SetInt(probabilityFactorialBig(count)))
		coefficient = probMul(coefficient, term)
	}
	lambdaT := probMul(data.lambda, t)
	return spatialProductFormula(coefficient, "exp(-"+ratExpr(lambdaT)+")", ""), nil
}

func multivariatePoissonSplit(lambdaExpr, probabilitiesExpr string) (*multivariatePoissonSplitData, error) {
	lambda, err := parsePositiveRat(lambdaExpr, "total rate lambda")
	if err != nil {
		return nil, err
	}
	probabilities, err := parseProbabilityRatVector(probabilitiesExpr, "type probability")
	if err != nil {
		return nil, err
	}
	if len(probabilities) == 0 {
		return nil, fmt.Errorf("type probability vector must be nonempty")
	}
	sum := big.NewRat(0, 1)
	rates := make([]*big.Rat, len(probabilities))
	for i, p := range probabilities {
		sum = probAdd(sum, p)
		rates[i] = probMul(lambda, p)
	}
	if !probEq(sum, probOne) {
		return nil, fmt.Errorf("type probabilities must sum to 1")
	}
	return &multivariatePoissonSplitData{lambda: lambda, probabilities: probabilities, rates: rates}, nil
}

func multivariatePoissonSuperposition(ratesExpr string) (*multivariatePoissonSuperpositionData, error) {
	rates, err := parsePositiveRatVector(ratesExpr, "component rate")
	if err != nil {
		return nil, err
	}
	total := big.NewRat(0, 1)
	for _, rate := range rates {
		total = probAdd(total, rate)
	}
	probabilities := make([]*big.Rat, len(rates))
	for i, rate := range rates {
		probabilities[i] = probQuo(rate, total)
	}
	return &multivariatePoissonSuperpositionData{rates: rates, totalRate: total, probabilities: probabilities}, nil
}

func parseOneBasedIndex(raw string, length int, what string) (int, error) {
	index, err := parsePositiveIntExpr(raw, what)
	if err != nil {
		return 0, err
	}
	if index < 1 || index > length {
		return 0, fmt.Errorf("%s must be between 1 and %d", what, length)
	}
	return index - 1, nil
}

func parseNonNegativeIntVector(raw, what string) ([]int, error) {
	parts, err := parseBracketCSVList(raw)
	if err != nil {
		return nil, err
	}
	if len(parts) == 0 {
		return nil, fmt.Errorf("%s vector must be nonempty", what)
	}
	counts := make([]int, len(parts))
	for i, part := range parts {
		count, err := parseNonNegativeIntExprLocal(strings.TrimSpace(part), fmt.Sprintf("%s[%d]", what, i))
		if err != nil {
			return nil, err
		}
		counts[i] = count
	}
	return counts, nil
}

func poissonPMFExactRat(mu *big.Rat, n int) string {
	coefficient := probQuo(ratPowNonNegative(mu, n), new(big.Rat).SetInt(probabilityFactorialBig(n)))
	return spatialProductFormula(coefficient, "exp(-"+ratExpr(mu)+")", "")
}
