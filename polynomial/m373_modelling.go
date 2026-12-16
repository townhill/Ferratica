package polynomial

import (
	"fmt"
	"math"
	"sort"
	"strconv"
	"strings"
)

func StationaryPointClassifyString(exprRaw, xRaw, yRaw string, decimalPlaces int, optArgs ...string) (string, error) {
	if len(optArgs) > 2 {
		return "", fmt.Errorf("usage: stationary_point_classify(f, x0, y0[, xvar[, yvar]])")
	}
	xVar, yVar := "x", "y"
	if len(optArgs) >= 1 {
		xVar = normalizeStandaloneVariable(optArgs[0], "x")
	}
	if len(optArgs) == 2 {
		yVar = normalizeStandaloneVariable(optArgs[1], "y")
	}
	x0, err := parseStandaloneRealFloat(xRaw)
	if err != nil {
		return "", fmt.Errorf("invalid x0: %w", err)
	}
	y0, err := parseStandaloneRealFloat(yRaw)
	if err != nil {
		return "", fmt.Errorf("invalid y0: %w", err)
	}
	fxRaw, err := DifferentiateString(exprRaw, xVar)
	if err != nil {
		return "", err
	}
	fyRaw, err := DifferentiateString(exprRaw, yVar)
	if err != nil {
		return "", err
	}
	fxxRaw, _ := DifferentiateString(fxRaw, xVar)
	fxyRaw, _ := DifferentiateString(fxRaw, yVar)
	fyyRaw, _ := DifferentiateString(fyRaw, yVar)
	fx, err := compileNumericFunction2D(fxRaw, xVar, yVar)
	if err != nil {
		return "", err
	}
	fy, err := compileNumericFunction2D(fyRaw, xVar, yVar)
	if err != nil {
		return "", err
	}
	fxx, err := compileNumericFunction2D(fxxRaw, xVar, yVar)
	if err != nil {
		return "", err
	}
	fxy, err := compileNumericFunction2D(fxyRaw, xVar, yVar)
	if err != nil {
		return "", err
	}
	fyy, err := compileNumericFunction2D(fyyRaw, xVar, yVar)
	if err != nil {
		return "", err
	}
	gx, _ := fx(x0, y0)
	gy, _ := fy(x0, y0)
	a, _ := fxx(x0, y0)
	b, _ := fxy(x0, y0)
	c, _ := fyy(x0, y0)
	det := a*c - b*b
	classification := "inconclusive"
	if det > 0 && a > 0 {
		classification = "local_minimum"
	} else if det > 0 && a < 0 {
		classification = "local_maximum"
	} else if det < 0 {
		classification = "saddle"
	}
	return formatBlumFields(
		"status = proved_feasible",
		"method = M373 Hessian stationary-point classification",
		fmt.Sprintf("gradient = %s", formatNonlinearVectorString([]float64{gx, gy}, decimalPlaces)),
		fmt.Sprintf("hessian = %s", formatNumericMatrixString([][]float64{{a, b}, {b, c}}, decimalPlaces)),
		fmt.Sprintf("determinant = %s", formatEigenFloat(det, decimalPlaces)),
		fmt.Sprintf("classification = %s", classification),
	), nil
}

func NormalEquationsDataString(xsRaw, ysRaw, degreeRaw string, decimalPlaces int) (string, error) {
	xs, err := parseNumericVectorLiteral(xsRaw)
	if err != nil {
		return "", err
	}
	ys, err := parseNumericVectorLiteral(ysRaw)
	if err != nil {
		return "", err
	}
	if len(xs) != len(ys) {
		return "", fmt.Errorf("x and y vectors must have equal length")
	}
	degree, err := parseStandalonePositiveInt(degreeRaw)
	if err != nil {
		return "", fmt.Errorf("invalid degree: %w", err)
	}
	n := degree + 1
	A := make([][]float64, n)
	b := make([]float64, n)
	for i := range A {
		A[i] = make([]float64, n)
		for j := range A[i] {
			for _, x := range xs {
				A[i][j] += math.Pow(x, float64(i+j))
			}
		}
		for k, x := range xs {
			b[i] += ys[k] * math.Pow(x, float64(i))
		}
	}
	return formatBlumFields(
		"status = proved_feasible",
		"method = M373 least-squares normal equations",
		fmt.Sprintf("normal_matrix = %s", formatNumericMatrixString(A, decimalPlaces)),
		fmt.Sprintf("normal_rhs = %s", formatNonlinearVectorString(b, decimalPlaces)),
	), nil
}

func ModelSensitivityDataString(exprRaw, pointRaw, perturbRaw string, decimalPlaces int, optArgs ...string) (string, error) {
	return InducedInstabilityDataString(exprRaw, pointRaw, perturbRaw, decimalPlaces, optArgs...)
}

func DimensionalConsistencyDataString(leftRaw, rightRaw string) (string, error) {
	left, err := parseM373DimensionProduct(leftRaw)
	if err != nil {
		return "", fmt.Errorf("left dimension: %w", err)
	}
	right, err := parseM373DimensionProduct(rightRaw)
	if err != nil {
		return "", fmt.Errorf("right dimension: %w", err)
	}
	return formatBlumFields(
		"status = proved_feasible",
		"method = M373 dimensional-consistency check",
		fmt.Sprintf("left = %s", formatM373Dimension(left)),
		fmt.Sprintf("right = %s", formatM373Dimension(right)),
		fmt.Sprintf("consistent = %t", dimensionsEqual(left, right)),
	), nil
}

func InventoryEOQDataString(demandRaw, setupRaw, holdingRaw string, decimalPlaces int) (string, error) {
	D, err := parseStandalonePositiveFloat(demandRaw)
	if err != nil {
		return "", fmt.Errorf("invalid demand: %w", err)
	}
	S, err := parseStandalonePositiveFloat(setupRaw)
	if err != nil {
		return "", fmt.Errorf("invalid setup cost: %w", err)
	}
	H, err := parseStandalonePositiveFloat(holdingRaw)
	if err != nil {
		return "", fmt.Errorf("invalid holding cost: %w", err)
	}
	q := math.Sqrt(2 * D * S / H)
	cost := math.Sqrt(2 * D * S * H)
	return formatBlumFields(
		"status = proved_feasible",
		"method = M373 inventory EOQ model",
		fmt.Sprintf("economic_order_quantity = %s", formatEigenFloat(q, decimalPlaces)),
		fmt.Sprintf("minimum_variable_cost = %s", formatEigenFloat(cost, decimalPlaces)),
	), nil
}

func parseM373DimensionProduct(raw string) (map[string]int, error) {
	dim := map[string]int{}
	clean := strings.ReplaceAll(raw, " ", "")
	sign := 1
	start := 0
	for i := 0; i <= len(clean); i++ {
		if i < len(clean) && clean[i] != '*' && clean[i] != '/' {
			continue
		}
		token := clean[start:i]
		if token == "" {
			if i < len(clean) && clean[i] == '/' {
				sign = -1
			} else {
				sign = 1
			}
			start = i + 1
			continue
		}
		base := token
		exp := 1
		if parts := strings.Split(token, "^"); len(parts) == 2 {
			base = parts[0]
			parsed, err := strconv.Atoi(parts[1])
			if err != nil {
				return nil, fmt.Errorf("invalid exponent in %q", token)
			}
			exp = parsed
		}
		if base == "1" {
			continue
		}
		if base == "" {
			return nil, fmt.Errorf("empty dimension token")
		}
		dim[base] += sign * exp
		if i < len(clean) && clean[i] == '/' {
			sign = -1
		} else {
			sign = 1
		}
		start = i + 1
	}
	for k, v := range dim {
		if v == 0 {
			delete(dim, k)
		}
	}
	return dim, nil
}

func dimensionsEqual(a, b map[string]int) bool {
	if len(a) != len(b) {
		return false
	}
	for k, v := range a {
		if b[k] != v {
			return false
		}
	}
	return true
}

func formatM373Dimension(dim map[string]int) string {
	if len(dim) == 0 {
		return "1"
	}
	keys := make([]string, 0, len(dim))
	for k := range dim {
		keys = append(keys, k)
	}
	sort.Strings(keys)
	parts := make([]string, 0, len(keys))
	for _, k := range keys {
		if dim[k] == 1 {
			parts = append(parts, k)
		} else {
			parts = append(parts, fmt.Sprintf("%s^%d", k, dim[k]))
		}
	}
	return strings.Join(parts, "*")
}
