package polynomial

import (
	"fmt"
	"math/big"
	"strings"
)

type spatialDispersionTestData struct {
	counts                    []int
	k                         int
	total                     *big.Rat
	mean                      *big.Rat
	sumSquares                *big.Rat
	sumSquaredDeviations      *big.Rat
	statistic                 *big.Rat
	validTotal                bool
	validAverage              bool
	validConditions           bool
	lowerCritical             *big.Rat
	upperCritical             *big.Rat
	decision                  string
	directionalInterpretation string
}

type hopkinsTestData struct {
	rDistances                []*big.Rat
	sDistances                []*big.Rat
	n                         int
	sumR2                     *big.Rat
	sumS2                     *big.Rat
	statistic                 *big.Rat
	lowerCritical             *big.Rat
	upperCritical             *big.Rat
	decision                  string
	directionalInterpretation string
}

func SpatialDispersionStatisticString(countsExpr string) (string, error) {
	data, err := spatialDispersionData(countsExpr)
	if err != nil {
		return "", err
	}
	return ratExpr(data.statistic), nil
}

func SpatialDispersionTestString(countsExpr string, criticalArgs ...string) (string, error) {
	data, err := spatialDispersionData(countsExpr)
	if err != nil {
		return "", err
	}
	if err := applyTwoSidedCriticalDecision(criticalArgs, data.statistic, "regular", "clustered", &data.lowerCritical, &data.upperCritical, &data.decision); err != nil {
		return "", err
	}
	fields := []string{
		"test = chi_square_dispersion",
		"counts = " + formatIntVector(data.counts),
		fmt.Sprintf("k = %d", data.k),
		"M = " + ratExpr(data.total),
		"x_bar = " + ratExpr(data.mean),
		"sum_x_i_squared = " + ratExpr(data.sumSquares),
		"sum_squared_deviations = " + ratExpr(data.sumSquaredDeviations),
		"T = " + ratExpr(data.statistic),
		fmt.Sprintf("null_distribution = chi_square(%d)", data.k-1),
		fmt.Sprintf("valid_M_ge_20 = %t", data.validTotal),
		fmt.Sprintf("valid_M_over_k_ge_4 = %t", data.validAverage),
		fmt.Sprintf("valid_conditions = %t", data.validConditions),
		"interpretation = " + data.directionalInterpretation,
	}
	if data.lowerCritical != nil && data.upperCritical != nil {
		fields = append(fields,
			"lower_critical = "+ratExpr(data.lowerCritical),
			"upper_critical = "+ratExpr(data.upperCritical),
			"rejection_region = T <= "+ratExpr(data.lowerCritical)+" or T >= "+ratExpr(data.upperCritical),
			"decision = "+data.decision,
		)
	} else {
		fields = append(fields, "decision = provide lower and upper critical values for a fixed-level decision")
	}
	fields = append(fields, "source = M343 Book 2 lines 2479-2505")
	return formatBlumFields(fields...), nil
}

func HopkinsStatisticString(rExpr, sExpr string) (string, error) {
	data, err := hopkinsData(rExpr, sExpr)
	if err != nil {
		return "", err
	}
	return ratExpr(data.statistic), nil
}

func HopkinsTestString(rExpr, sExpr string, criticalArgs ...string) (string, error) {
	data, err := hopkinsData(rExpr, sExpr)
	if err != nil {
		return "", err
	}
	if err := applyTwoSidedCriticalDecision(criticalArgs, data.statistic, "regular", "clustered", &data.lowerCritical, &data.upperCritical, &data.decision); err != nil {
		return "", err
	}
	fields := []string{
		"test = Hopkins",
		"R_distances = " + formatRatVector(data.rDistances),
		"S_distances = " + formatRatVector(data.sDistances),
		fmt.Sprintf("n = %d", data.n),
		"sum_R_i_squared = " + ratExpr(data.sumR2),
		"sum_S_i_squared = " + ratExpr(data.sumS2),
		"H = " + ratExpr(data.statistic),
		fmt.Sprintf("null_distribution = F(%d,%d)", 2*data.n, 2*data.n),
		"interpretation = " + data.directionalInterpretation,
	}
	if data.lowerCritical != nil && data.upperCritical != nil {
		fields = append(fields,
			"lower_critical = "+ratExpr(data.lowerCritical),
			"upper_critical = "+ratExpr(data.upperCritical),
			"rejection_region = H <= "+ratExpr(data.lowerCritical)+" or H >= "+ratExpr(data.upperCritical),
			"decision = "+data.decision,
		)
	} else {
		fields = append(fields, "decision = provide lower and upper critical values for a fixed-level decision")
	}
	fields = append(fields, "source = M343 Book 2 lines 2596-2624")
	return formatBlumFields(fields...), nil
}

func spatialDispersionData(countsExpr string) (*spatialDispersionTestData, error) {
	parts, err := parseBracketCSVList(countsExpr)
	if err != nil {
		return nil, err
	}
	if len(parts) < 2 {
		return nil, fmt.Errorf("spatial dispersion test requires at least two quadrat counts")
	}
	counts := make([]int, len(parts))
	totalInt := big.NewInt(0)
	sumSquaresInt := big.NewInt(0)
	for i, part := range parts {
		count, err := parseNonNegativeIntExprLocal(strings.TrimSpace(part), fmt.Sprintf("count[%d]", i))
		if err != nil {
			return nil, err
		}
		counts[i] = count
		countInt := big.NewInt(int64(count))
		totalInt.Add(totalInt, countInt)
		sumSquaresInt.Add(sumSquaresInt, new(big.Int).Mul(countInt, countInt))
	}
	if totalInt.Sign() == 0 {
		return nil, fmt.Errorf("spatial dispersion test requires at least one observed object")
	}
	k := len(counts)
	kRat := big.NewRat(int64(k), 1)
	total := new(big.Rat).SetInt(totalInt)
	sumSquares := new(big.Rat).SetInt(sumSquaresInt)
	mean := probQuo(total, kRat)
	totalSquared := probMul(total, total)
	sumSquaredDeviations := probSub(sumSquares, probQuo(totalSquared, kRat))
	statistic := probQuo(probSub(probMul(kRat, sumSquares), totalSquared), total)
	validTotal := total.Cmp(big.NewRat(20, 1)) >= 0
	validAverage := total.Cmp(big.NewRat(int64(4*k), 1)) >= 0
	return &spatialDispersionTestData{
		counts:                    counts,
		k:                         k,
		total:                     total,
		mean:                      mean,
		sumSquares:                sumSquares,
		sumSquaredDeviations:      sumSquaredDeviations,
		statistic:                 statistic,
		validTotal:                validTotal,
		validAverage:              validAverage,
		validConditions:           validTotal && validAverage,
		directionalInterpretation: directionalPattern(statistic),
	}, nil
}

func hopkinsData(rExpr, sExpr string) (*hopkinsTestData, error) {
	rDistances, err := parseNonNegativeRatVector(rExpr, "R distance")
	if err != nil {
		return nil, err
	}
	sDistances, err := parseNonNegativeRatVector(sExpr, "S distance")
	if err != nil {
		return nil, err
	}
	if len(rDistances) == 0 {
		return nil, fmt.Errorf("Hopkins test requires nonempty distance samples")
	}
	if len(rDistances) != len(sDistances) {
		return nil, fmt.Errorf("Hopkins test requires the same number of R and S distances")
	}
	sumR2 := sumRatSquares(rDistances)
	sumS2 := sumRatSquares(sDistances)
	if sumS2.Sign() == 0 {
		return nil, fmt.Errorf("Hopkins test requires at least one positive S distance")
	}
	statistic := probQuo(sumR2, sumS2)
	return &hopkinsTestData{
		rDistances:                rDistances,
		sDistances:                sDistances,
		n:                         len(rDistances),
		sumR2:                     sumR2,
		sumS2:                     sumS2,
		statistic:                 statistic,
		directionalInterpretation: directionalPattern(statistic),
	}, nil
}

func parseNonNegativeRatVector(raw, what string) ([]*big.Rat, error) {
	parts, err := parseBracketCSVList(raw)
	if err != nil {
		return nil, err
	}
	values := make([]*big.Rat, len(parts))
	for i, part := range parts {
		values[i], err = parseNonNegativeRat(strings.TrimSpace(part), fmt.Sprintf("%s[%d]", what, i))
		if err != nil {
			return nil, err
		}
	}
	return values, nil
}

func sumRatSquares(values []*big.Rat) *big.Rat {
	total := big.NewRat(0, 1)
	for _, value := range values {
		total = probAdd(total, probMul(value, value))
	}
	return total
}

func applyTwoSidedCriticalDecision(args []string, statistic *big.Rat, lowTailLabel, highTailLabel string, lowerOut, upperOut **big.Rat, decisionOut *string) error {
	if len(args) == 0 {
		return nil
	}
	if len(args) != 2 {
		return fmt.Errorf("fixed-level decision requires either no critical values or lower and upper critical values")
	}
	lower, err := parseNonNegativeRat(args[0], "lower critical value")
	if err != nil {
		return err
	}
	upper, err := parseNonNegativeRat(args[1], "upper critical value")
	if err != nil {
		return err
	}
	if lower.Cmp(upper) >= 0 {
		return fmt.Errorf("lower critical value must be less than upper critical value")
	}
	*lowerOut = lower
	*upperOut = upper
	switch {
	case statistic.Cmp(lower) <= 0:
		*decisionOut = "reject_randomness_" + lowTailLabel
	case statistic.Cmp(upper) >= 0:
		*decisionOut = "reject_randomness_" + highTailLabel
	default:
		*decisionOut = "do_not_reject_randomness"
	}
	return nil
}

func directionalPattern(statistic *big.Rat) string {
	switch statistic.Cmp(probOne) {
	case -1:
		return "below_1_regular_tendency"
	case 1:
		return "above_1_clustered_tendency"
	default:
		return "near_1_random_reference"
	}
}

func formatIntVector(values []int) string {
	parts := make([]string, len(values))
	for i, value := range values {
		parts[i] = fmt.Sprint(value)
	}
	return "[" + strings.Join(parts, ", ") + "]"
}
