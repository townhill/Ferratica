package polynomial

import (
	"fmt"
	"math"
)

func NonlinearJacobianDataString(systemRaw, varsRaw, pointRaw string, decimalPlaces int) (string, error) {
	sys, err := compileNumericSystem(systemRaw, varsRaw, false)
	if err != nil {
		return "", err
	}
	point, err := parseNumericVectorLiteral(pointRaw)
	if err != nil {
		return "", fmt.Errorf("invalid point vector: %w", err)
	}
	J, err := sys.jacobianAt(point)
	if err != nil {
		return "", err
	}
	rowSums := matrixAbsRowSums(J)
	return formatBlumFields(
		"status = certified_approximate",
		"method = M373 nonlinear-system Jacobian diagnostic",
		fmt.Sprintf("point = %s", formatNonlinearVectorString(point, decimalPlaces)),
		fmt.Sprintf("jacobian = %s", formatNumericMatrixString(J, decimalPlaces)),
		fmt.Sprintf("row_sum_bounds = %s", formatNonlinearVectorString(rowSums, decimalPlaces)),
		fmt.Sprintf("infinity_norm = %s", formatEigenFloat(infNorm(rowSums), decimalPlaces)),
	), nil
}

func NonlinearContractionBoxDataString(mapRaw, varsRaw, boxRaw string, decimalPlaces int) (string, error) {
	sys, err := compileNumericSystem(mapRaw, varsRaw, false)
	if err != nil {
		return "", err
	}
	box, err := parseM373BoxLiteral(boxRaw)
	if err != nil {
		return "", err
	}
	if len(box) != len(sys.vars) {
		return "", fmt.Errorf("box dimension must equal variable count")
	}
	// The Jacobian is constant only if it is proved so symbolically; agreeing
	// samples prove nothing (100*(x*(x-1)*(x-1/2))^2 has g' = 0 at 0, 1/2, 1).
	exprs, err := parseExprList(mapRaw)
	if err != nil {
		return "", fmt.Errorf("invalid function list: %w", err)
	}
	for _, expr := range exprs {
		if !m373ExprIsAffine(expr, sys.vars) {
			return "", fmt.Errorf("nonlinear_contraction_box_data currently certifies affine maps only; could not prove %s affine in %v", expr, sys.vars)
		}
	}
	points := m373BoxCornersAndCenter(box)
	corners, center := points[:len(points)-1], points[len(points)-1]
	J, err := sys.jacobianAt(center)
	if err != nil {
		return "", err
	}
	rowSums := matrixAbsRowSums(J)
	L := infNorm(rowSums)
	// M373 Unit I.4 §3 requires g(R) ⊆ R as well as L < 1. An affine map sends
	// the box onto the convex hull of its corner images, so the componentwise
	// extremes over the corners are the exact image bounds.
	image, err := m373AffineImageBox(sys, corners)
	if err != nil {
		return "", err
	}
	mapsInto := true
	for i := range box {
		if image[i][0] < box[i][0] || image[i][1] > box[i][1] {
			mapsInto = false
		}
	}
	isContraction := mapsInto && L < 1
	status := "proved_feasible"
	if !isContraction {
		status = "proved_infeasible"
	}
	return formatBlumFields(
		"status = "+status,
		"method = M373 contraction mapping theorem, constant-Jacobian affine certificate",
		fmt.Sprintf("box = %s", formatM373Box(box, decimalPlaces)),
		fmt.Sprintf("image_box = %s", formatM373Box(image, decimalPlaces)),
		fmt.Sprintf("jacobian = %s", formatNumericMatrixString(J, decimalPlaces)),
		fmt.Sprintf("row_sum_bounds = %s", formatNonlinearVectorString(rowSums, decimalPlaces)),
		fmt.Sprintf("lipschitz_bound = %s", formatEigenFloat(L, decimalPlaces)),
		fmt.Sprintf("maps_box_into_itself = %t", mapsInto),
		fmt.Sprintf("is_contraction = %t", isContraction),
	), nil
}

// m373AffineImageBox returns the componentwise [min, max] of g over the given
// box corners.
func m373AffineImageBox(sys *compiledNumericSystem, corners [][]float64) ([][2]float64, error) {
	var image [][2]float64
	for idx, corner := range corners {
		value, err := sys.evalAt(corner)
		if err != nil {
			return nil, err
		}
		if idx == 0 {
			image = make([][2]float64, len(value))
			for i, v := range value {
				image[i] = [2]float64{v, v}
			}
			continue
		}
		for i, v := range value {
			image[i][0] = math.Min(image[i][0], v)
			image[i][1] = math.Max(image[i][1], v)
		}
	}
	return image, nil
}

// m373ExprIsAffine reports whether expr is proved affine in vars: every second
// partial derivative is the exact zero polynomial. false means "not proved",
// not "proved non-affine".
func m373ExprIsAffine(expr string, vars []string) bool {
	for _, vi := range vars {
		first, err := DifferentiateString(expr, vi)
		if err != nil {
			return false
		}
		for _, vj := range vars {
			second, err := DifferentiateString(first, vj)
			if err != nil || !m373ExprIsExactZero(second, vars[0]) {
				return false
			}
		}
	}
	return true
}

func m373ExprIsExactZero(expr, mainVar string) bool {
	parsed, err := parseStandaloneExpr(expr)
	if err != nil {
		return false
	}
	p, err := BuildPolyOverField(parsed, mainVar)
	return err == nil && p != nil && p.IsZero()
}

func AddNxSystemIterationString(systemRaw, varsRaw, x0Raw, nMatrixRaw string, decimalPlaces int, optArgs ...string) (string, error) {
	if len(optArgs) > 2 {
		return "", fmt.Errorf("usage: add_nx_system_iteration(F, vars, x0, N[, tol[, max_iter]])")
	}
	sys, err := compileNumericSystem(systemRaw, varsRaw, false)
	if err != nil {
		return "", err
	}
	x, err := parseNumericVectorLiteral(x0Raw)
	if err != nil {
		return "", fmt.Errorf("invalid initial vector: %w", err)
	}
	N, err := parseNumericMatrixLiteral(nMatrixRaw)
	if err != nil {
		return "", fmt.Errorf("invalid N matrix: %w", err)
	}
	if len(N) != len(x) {
		return "", fmt.Errorf("N matrix dimension must match initial vector")
	}
	tol, maxIter, err := parseNumericMethodOptions(decimalPlaces, optArgs...)
	if err != nil {
		return "", err
	}
	var residual []float64
	iterations := 0
	for k := 1; k <= maxIter; k++ {
		Fx, err := sys.evalAt(x)
		if err != nil {
			return "", err
		}
		step := matVecMul(N, Fx)
		next := make([]float64, len(x))
		for i := range x {
			next[i] = x[i] + step[i]
		}
		residual = step
		x = next
		iterations = k
		if infNorm(step) < tol {
			break
		}
	}
	Fx, err := sys.evalAt(x)
	if err != nil {
		return "", err
	}
	return formatBlumFields(
		"status = certified_approximate",
		"method = M373 add-Nx nonlinear-system iteration",
		fmt.Sprintf("x = %s", formatNonlinearVectorString(x, decimalPlaces)),
		fmt.Sprintf("F(x) = %s", formatNonlinearVectorString(Fx, decimalPlaces)),
		fmt.Sprintf("last_step = %s", formatNonlinearVectorString(residual, decimalPlaces)),
		fmt.Sprintf("iterations = %d", iterations),
	), nil
}

func NonlinearStoppingDataString(prevRaw, currRaw, residualRaw, lipschitzRaw string, decimalPlaces int) (string, error) {
	prev, err := parseNumericVectorLiteral(prevRaw)
	if err != nil {
		return "", fmt.Errorf("invalid previous iterate: %w", err)
	}
	curr, err := parseNumericVectorLiteral(currRaw)
	if err != nil {
		return "", fmt.Errorf("invalid current iterate: %w", err)
	}
	residual, err := parseNumericVectorLiteral(residualRaw)
	if err != nil {
		return "", fmt.Errorf("invalid residual vector: %w", err)
	}
	if len(prev) != len(curr) || len(curr) != len(residual) {
		return "", fmt.Errorf("iterate and residual dimensions must match")
	}
	L, err := parseStandaloneRealFloat(lipschitzRaw)
	if err != nil {
		return "", fmt.Errorf("invalid Lipschitz constant: %w", err)
	}
	if L < 0 || L >= 1 {
		return "", fmt.Errorf("nonlinear_stopping_data requires 0 <= L < 1")
	}
	diff := make([]float64, len(curr))
	for i := range curr {
		diff[i] = curr[i] - prev[i]
	}
	stepNorm := infNorm(diff)
	errorBound := L * stepNorm / (1 - L)
	return formatBlumFields(
		"status = proved_feasible",
		"method = M373 contraction stopping criterion",
		fmt.Sprintf("step_inf_norm = %s", formatEigenFloat(stepNorm, decimalPlaces)),
		fmt.Sprintf("residual_inf_norm = %s", formatEigenFloat(infNorm(residual), decimalPlaces)),
		fmt.Sprintf("lipschitz_bound = %s", formatEigenFloat(L, decimalPlaces)),
		fmt.Sprintf("a_posteriori_error_bound = %s", formatEigenFloat(errorBound, decimalPlaces)),
	), nil
}

func parseM373BoxLiteral(raw string) ([][2]float64, error) {
	rows, err := parseNumericRectMatrixLiteral(raw)
	if err != nil {
		return nil, err
	}
	box := make([][2]float64, len(rows))
	for i, row := range rows {
		if len(row) != 2 {
			return nil, fmt.Errorf("box row %d must be [min,max]", i+1)
		}
		if row[0] > row[1] {
			return nil, fmt.Errorf("box row %d has min greater than max", i+1)
		}
		box[i] = [2]float64{row[0], row[1]}
	}
	return box, nil
}

func m373BoxCornersAndCenter(box [][2]float64) [][]float64 {
	n := len(box)
	total := 1 << n
	points := make([][]float64, 0, total+1)
	for mask := 0; mask < total; mask++ {
		point := make([]float64, n)
		for i := range box {
			if mask&(1<<i) == 0 {
				point[i] = box[i][0]
			} else {
				point[i] = box[i][1]
			}
		}
		points = append(points, point)
	}
	center := make([]float64, n)
	for i := range box {
		center[i] = (box[i][0] + box[i][1]) / 2
	}
	return append(points, center)
}

func matrixAbsRowSums(A [][]float64) []float64 {
	out := make([]float64, len(A))
	for i := range A {
		for _, v := range A[i] {
			out[i] += math.Abs(v)
		}
	}
	return out
}

func formatM373Box(box [][2]float64, decimalPlaces int) string {
	rows := make([][]float64, len(box))
	for i, interval := range box {
		rows[i] = []float64{interval[0], interval[1]}
	}
	return formatNumericMatrixString(rows, decimalPlaces)
}
