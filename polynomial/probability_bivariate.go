package polynomial

import (
	"fmt"
	"math/big"
	"strings"
)

func JointDiscreteDataString(xsExpr, ysExpr, matrixExpr string) (string, error) {
	dist, err := parseDiscreteJointDistribution(xsExpr, ysExpr, matrixExpr)
	if err != nil {
		return "", err
	}
	return formatBlumFields(
		"x_values = "+formatRatVector(dist.xs),
		"y_values = "+formatRatVector(dist.ys),
		"joint = "+formatRatMatrix(dist.joint),
		"p_X = "+formatRatVector(dist.marginalX),
		"p_Y = "+formatRatVector(dist.marginalY),
		"total = "+ratExpr(dist.total),
		fmt.Sprintf("independent = %t", dist.independent),
		"source = M343 Book 1 lines 2667-2861",
	), nil
}

func JointMarginalXString(xsExpr, ysExpr, matrixExpr string) (string, error) {
	dist, err := parseDiscreteJointDistribution(xsExpr, ysExpr, matrixExpr)
	if err != nil {
		return "", err
	}
	return formatRatVector(dist.marginalX), nil
}

func JointMarginalYString(xsExpr, ysExpr, matrixExpr string) (string, error) {
	dist, err := parseDiscreteJointDistribution(xsExpr, ysExpr, matrixExpr)
	if err != nil {
		return "", err
	}
	return formatRatVector(dist.marginalY), nil
}

func ConditionalYGivenXString(xsExpr, ysExpr, matrixExpr, xExpr string) (string, error) {
	dist, err := parseDiscreteJointDistribution(xsExpr, ysExpr, matrixExpr)
	if err != nil {
		return "", err
	}
	row, err := dist.rowForX(xExpr)
	if err != nil {
		return "", err
	}
	return formatRatVector(row), nil
}

func ConditionalXGivenYString(xsExpr, ysExpr, matrixExpr, yExpr string) (string, error) {
	dist, err := parseDiscreteJointDistribution(xsExpr, ysExpr, matrixExpr)
	if err != nil {
		return "", err
	}
	col, err := dist.columnForY(yExpr)
	if err != nil {
		return "", err
	}
	return formatRatVector(col), nil
}

func ConditionalExpectationYGivenXString(xsExpr, ysExpr, matrixExpr, xExpr string) (string, error) {
	dist, err := parseDiscreteJointDistribution(xsExpr, ysExpr, matrixExpr)
	if err != nil {
		return "", err
	}
	row, err := dist.rowForX(xExpr)
	if err != nil {
		return "", err
	}
	return ratExpr(weightedRatSum(dist.ys, row)), nil
}

func ConditionalExpectationXGivenYString(xsExpr, ysExpr, matrixExpr, yExpr string) (string, error) {
	dist, err := parseDiscreteJointDistribution(xsExpr, ysExpr, matrixExpr)
	if err != nil {
		return "", err
	}
	col, err := dist.columnForY(yExpr)
	if err != nil {
		return "", err
	}
	return ratExpr(weightedRatSum(dist.xs, col)), nil
}

func JointIndependentString(xsExpr, ysExpr, matrixExpr string) (string, error) {
	dist, err := parseDiscreteJointDistribution(xsExpr, ysExpr, matrixExpr)
	if err != nil {
		return "", err
	}
	if dist.independent {
		return "true", nil
	}
	return "false", nil
}

func JointExpectationDataString(xsExpr, ysExpr, matrixExpr string) (string, error) {
	dist, err := parseDiscreteJointDistribution(xsExpr, ysExpr, matrixExpr)
	if err != nil {
		return "", err
	}
	condYGivenX := make([]string, len(dist.xs))
	condXGivenY := make([]string, len(dist.ys))
	eYByTotal := new(big.Rat)
	eXByTotal := new(big.Rat)
	for i := range dist.xs {
		if dist.marginalX[i].Sign() == 0 {
			condYGivenX[i] = "undefined"
			continue
		}
		row := dist.conditionalRow(i)
		e := weightedRatSum(dist.ys, row)
		condYGivenX[i] = ratExpr(e)
		eYByTotal.Add(eYByTotal, probMul(e, dist.marginalX[i]))
	}
	for j := range dist.ys {
		if dist.marginalY[j].Sign() == 0 {
			condXGivenY[j] = "undefined"
			continue
		}
		col := dist.conditionalColumn(j)
		e := weightedRatSum(dist.xs, col)
		condXGivenY[j] = ratExpr(e)
		eXByTotal.Add(eXByTotal, probMul(e, dist.marginalY[j]))
	}
	eX := weightedRatSum(dist.xs, dist.marginalX)
	eY := weightedRatSum(dist.ys, dist.marginalY)
	return formatBlumFields(
		"E(X) = "+ratExpr(eX),
		"E(Y) = "+ratExpr(eY),
		"E(Y|X) = ["+strings.Join(condYGivenX, ", ")+"]",
		"E(X|Y) = ["+strings.Join(condXGivenY, ", ")+"]",
		"E(Y)_by_total_expectation = "+ratExpr(eYByTotal),
		"E(X)_by_total_expectation = "+ratExpr(eXByTotal),
		"source = M343 Book 1 lines 2907-3073",
	), nil
}

func TotalExpectationString(valuesExpr, weightsExpr string) (string, error) {
	total, _, _, err := totalExpectationData(valuesExpr, weightsExpr)
	if err != nil {
		return "", err
	}
	return ratExpr(total), nil
}

func TotalExpectationDataString(valuesExpr, weightsExpr string) (string, error) {
	total, values, weights, err := totalExpectationData(valuesExpr, weightsExpr)
	if err != nil {
		return "", err
	}
	products := make([]*big.Rat, len(values))
	for i := range values {
		products[i] = probMul(values[i], weights[i])
	}
	return formatBlumFields(
		"conditional_expectations = "+formatRatVector(values),
		"weights = "+formatRatVector(weights),
		"branch_products = "+formatRatVector(products),
		"total_expectation = "+ratExpr(total),
		"formula = sum_i E(X|Y=y_i)*P(Y=y_i)",
		"source = M343 Book 1 lines 3041-3073",
	), nil
}

func BivariateContinuousFormulasString(densityExpr, xVar, yVar string) (string, error) {
	xVar = strings.TrimSpace(xVar)
	yVar = strings.TrimSpace(yVar)
	if !isSimpleIdentifier(xVar) || !isSimpleIdentifier(yVar) || xVar == yVar {
		return "", fmt.Errorf("x and y variables must be distinct identifiers")
	}
	if _, err := parseStandaloneExpr(densityExpr); err != nil {
		return "", err
	}
	return formatBlumFields(
		"joint_pdf = "+strings.TrimSpace(densityExpr),
		fmt.Sprintf("f_%s(%s) = int(%s, %s, -inf, inf)", xVar, xVar, strings.TrimSpace(densityExpr), yVar),
		fmt.Sprintf("f_%s(%s) = int(%s, %s, -inf, inf)", yVar, yVar, strings.TrimSpace(densityExpr), xVar),
		fmt.Sprintf("f(%s|%s) = (%s)/f_%s(%s)", yVar, xVar, strings.TrimSpace(densityExpr), xVar, xVar),
		fmt.Sprintf("f(%s|%s) = (%s)/f_%s(%s)", xVar, yVar, strings.TrimSpace(densityExpr), yVar, yVar),
		fmt.Sprintf("E(%s|%s) = int(%s*((%s)/f_%s(%s)), %s, -inf, inf)", yVar, xVar, yVar, strings.TrimSpace(densityExpr), xVar, xVar, yVar),
		fmt.Sprintf("E(%s|%s) = int(%s*((%s)/f_%s(%s)), %s, -inf, inf)", xVar, yVar, xVar, strings.TrimSpace(densityExpr), yVar, yVar, xVar),
		"source = M343 Book 1 lines 2935-3032",
	), nil
}

type discreteJointDistribution struct {
	xs          []*big.Rat
	ys          []*big.Rat
	joint       [][]*big.Rat
	marginalX   []*big.Rat
	marginalY   []*big.Rat
	total       *big.Rat
	independent bool
}

func parseDiscreteJointDistribution(xsExpr, ysExpr, matrixExpr string) (*discreteJointDistribution, error) {
	xs, err := parseExactRatVector(xsExpr, "x values")
	if err != nil {
		return nil, err
	}
	ys, err := parseExactRatVector(ysExpr, "y values")
	if err != nil {
		return nil, err
	}
	if len(xs) == 0 || len(ys) == 0 {
		return nil, fmt.Errorf("x and y value lists must be nonempty")
	}
	joint, err := parseProbabilityRatMatrix(matrixExpr, "joint p.m.f.")
	if err != nil {
		return nil, err
	}
	if len(joint) != len(xs) {
		return nil, fmt.Errorf("joint p.m.f. row count must match x values")
	}
	for i, row := range joint {
		if len(row) != len(ys) {
			return nil, fmt.Errorf("joint p.m.f. row %d length must match y values", i)
		}
	}
	dist := &discreteJointDistribution{
		xs:        xs,
		ys:        ys,
		joint:     joint,
		marginalX: make([]*big.Rat, len(xs)),
		marginalY: make([]*big.Rat, len(ys)),
		total:     new(big.Rat),
	}
	for i := range xs {
		dist.marginalX[i] = new(big.Rat)
	}
	for j := range ys {
		dist.marginalY[j] = new(big.Rat)
	}
	for i, row := range joint {
		for j, p := range row {
			dist.marginalX[i].Add(dist.marginalX[i], p)
			dist.marginalY[j].Add(dist.marginalY[j], p)
			dist.total.Add(dist.total, p)
		}
	}
	if !probEq(dist.total, probOne) {
		return nil, fmt.Errorf("joint p.m.f. probabilities must sum to 1, got %s", ratExpr(dist.total))
	}
	dist.independent = true
	for i, row := range joint {
		for j, p := range row {
			if !probEq(p, probMul(dist.marginalX[i], dist.marginalY[j])) {
				dist.independent = false
				break
			}
		}
		if !dist.independent {
			break
		}
	}
	return dist, nil
}

func (d *discreteJointDistribution) rowForX(xExpr string) ([]*big.Rat, error) {
	x, err := parseExactRationalStandalone(xExpr, "x")
	if err != nil {
		return nil, err
	}
	for i, value := range d.xs {
		if probEq(value, x) {
			if d.marginalX[i].Sign() == 0 {
				return nil, fmt.Errorf("P(X=%s) is zero", ratExpr(x))
			}
			return d.conditionalRow(i), nil
		}
	}
	return nil, fmt.Errorf("x value %s is not in support", ratExpr(x))
}

func (d *discreteJointDistribution) columnForY(yExpr string) ([]*big.Rat, error) {
	y, err := parseExactRationalStandalone(yExpr, "y")
	if err != nil {
		return nil, err
	}
	for j, value := range d.ys {
		if probEq(value, y) {
			if d.marginalY[j].Sign() == 0 {
				return nil, fmt.Errorf("P(Y=%s) is zero", ratExpr(y))
			}
			return d.conditionalColumn(j), nil
		}
	}
	return nil, fmt.Errorf("y value %s is not in support", ratExpr(y))
}

func (d *discreteJointDistribution) conditionalRow(i int) []*big.Rat {
	out := make([]*big.Rat, len(d.ys))
	for j := range d.ys {
		out[j] = probQuo(d.joint[i][j], d.marginalX[i])
	}
	return out
}

func (d *discreteJointDistribution) conditionalColumn(j int) []*big.Rat {
	out := make([]*big.Rat, len(d.xs))
	for i := range d.xs {
		out[i] = probQuo(d.joint[i][j], d.marginalY[j])
	}
	return out
}

func totalExpectationData(valuesExpr, weightsExpr string) (*big.Rat, []*big.Rat, []*big.Rat, error) {
	values, err := parseExactRatVector(valuesExpr, "conditional expectations")
	if err != nil {
		return nil, nil, nil, err
	}
	weights, err := parseProbabilityRatVector(weightsExpr, "weights")
	if err != nil {
		return nil, nil, nil, err
	}
	if len(values) == 0 {
		return nil, nil, nil, fmt.Errorf("conditional expectation list must be nonempty")
	}
	if len(values) != len(weights) {
		return nil, nil, nil, fmt.Errorf("conditional expectation and weight lists must have the same length")
	}
	weightSum := new(big.Rat)
	for _, weight := range weights {
		weightSum.Add(weightSum, weight)
	}
	if !probEq(weightSum, probOne) {
		return nil, nil, nil, fmt.Errorf("weights must sum to 1, got %s", ratExpr(weightSum))
	}
	return weightedRatSum(values, weights), values, weights, nil
}

func parseExactRatVector(raw, what string) ([]*big.Rat, error) {
	parts, err := parseBracketCSVList(raw)
	if err != nil {
		return nil, err
	}
	values := make([]*big.Rat, len(parts))
	for i, part := range parts {
		values[i], err = parseExactRationalStandalone(strings.TrimSpace(part), fmt.Sprintf("%s[%d]", what, i))
		if err != nil {
			return nil, err
		}
	}
	return values, nil
}

func parseProbabilityRatMatrix(raw, what string) ([][]*big.Rat, error) {
	rowsRaw, err := parseBracketCSVList(raw)
	if err != nil {
		return nil, err
	}
	if len(rowsRaw) == 0 {
		return nil, fmt.Errorf("%s matrix must be nonempty", what)
	}
	matrix := make([][]*big.Rat, len(rowsRaw))
	for i, rowRaw := range rowsRaw {
		matrix[i], err = parseProbabilityRatVector(strings.TrimSpace(rowRaw), fmt.Sprintf("%s row %d", what, i))
		if err != nil {
			return nil, err
		}
		if len(matrix[i]) == 0 {
			return nil, fmt.Errorf("%s row %d must be nonempty", what, i)
		}
	}
	return matrix, nil
}

func formatRatMatrix(matrix [][]*big.Rat) string {
	rows := make([]string, len(matrix))
	for i, row := range matrix {
		rows[i] = formatRatVector(row)
	}
	return "[" + strings.Join(rows, ", ") + "]"
}

func weightedRatSum(values, weights []*big.Rat) *big.Rat {
	total := new(big.Rat)
	for i := range values {
		total.Add(total, probMul(values[i], weights[i]))
	}
	return total
}

func isSimpleIdentifier(s string) bool {
	if s == "" {
		return false
	}
	for i, r := range s {
		if i == 0 {
			if !(r == '_' || r >= 'A' && r <= 'Z' || r >= 'a' && r <= 'z') {
				return false
			}
			continue
		}
		if !(r == '_' || r >= 'A' && r <= 'Z' || r >= 'a' && r <= 'z' || r >= '0' && r <= '9') {
			return false
		}
	}
	return true
}
