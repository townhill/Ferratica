package polynomial

import (
	"fmt"
	"math"
	"strings"
)

func VectorNormDataString(vectorRaw string, decimalPlaces int, optArgs ...string) (string, error) {
	if len(optArgs) > 1 {
		return "", fmt.Errorf("usage: vector_norm_data(v[, norm])")
	}
	v, err := parseNumericVectorLiteral(vectorRaw)
	if err != nil {
		return "", err
	}
	norm := "inf"
	if len(optArgs) == 1 {
		norm = normalizeM373NormName(optArgs[0])
	}
	value, err := vectorNormByName(v, norm)
	if err != nil {
		return "", err
	}
	return formatBlumFields(
		"status = proved_feasible",
		"method = M373 vector norm",
		fmt.Sprintf("norm = %s", norm),
		fmt.Sprintf("value = %s", formatEigenFloat(value, decimalPlaces)),
	), nil
}

func MatrixNormDataString(matrixRaw string, decimalPlaces int, optArgs ...string) (string, error) {
	if len(optArgs) > 1 {
		return "", fmt.Errorf("usage: matrix_norm_data(A[, norm])")
	}
	A, err := parseNumericMatrixLiteral(matrixRaw)
	if err != nil {
		return "", err
	}
	norm := "inf"
	if len(optArgs) == 1 {
		norm = normalizeM373NormName(optArgs[0])
	}
	value, err := matrixNormByName(A, norm)
	if err != nil {
		return "", err
	}
	return formatBlumFields(
		"status = proved_feasible",
		"method = M373 induced matrix norm",
		fmt.Sprintf("norm = %s", norm),
		fmt.Sprintf("value = %s", formatEigenFloat(value, decimalPlaces)),
	), nil
}

func LinearIterationMatrixDataString(matrixRaw, methodRaw string, decimalPlaces int, optArgs ...string) (string, error) {
	if len(optArgs) > 1 {
		return "", fmt.Errorf("usage: linear_iteration_matrix_data(A, method[, omega])")
	}
	A, err := parseNumericMatrixLiteral(matrixRaw)
	if err != nil {
		return "", err
	}
	method := strings.ToLower(strings.TrimSpace(methodRaw))
	var omega float64
	if method == "sor" {
		omega = 1
		if len(optArgs) == 1 {
			omega, err = parseStandaloneRealFloat(optArgs[0])
			if err != nil {
				return "", fmt.Errorf("invalid omega: %w", err)
			}
		}
	}
	G, err := linearIterationMatrix(A, method, omega)
	if err != nil {
		return "", err
	}
	normInf, _ := matrixNormByName(G, "inf")
	return formatBlumFields(
		"status = proved_feasible",
		"method = M373 "+method+" iteration matrix",
		fmt.Sprintf("iteration_matrix = %s", formatNumericMatrixString(G, decimalPlaces)),
		fmt.Sprintf("infinity_norm = %s", formatEigenFloat(normInf, decimalPlaces)),
		fmt.Sprintf("sufficient_convergence = %t", normInf < 1),
	), nil
}

func DiagonalDominanceDataString(matrixRaw string, decimalPlaces int) (string, error) {
	A, err := parseNumericMatrixLiteral(matrixRaw)
	if err != nil {
		return "", err
	}
	rowStrict := true
	colStrict := true
	rowMargins := make([]float64, len(A))
	colMargins := make([]float64, len(A))
	for i := range A {
		rowOff := 0.0
		colOff := 0.0
		for j := range A {
			if i == j {
				continue
			}
			rowOff += math.Abs(A[i][j])
			colOff += math.Abs(A[j][i])
		}
		rowMargins[i] = math.Abs(A[i][i]) - rowOff
		colMargins[i] = math.Abs(A[i][i]) - colOff
		if rowMargins[i] <= 0 {
			rowStrict = false
		}
		if colMargins[i] <= 0 {
			colStrict = false
		}
	}
	return formatBlumFields(
		"status = proved_feasible",
		"method = M373 strict diagonal-dominance criterion",
		fmt.Sprintf("row_margins = %s", formatNonlinearVectorString(rowMargins, decimalPlaces)),
		fmt.Sprintf("column_margins = %s", formatNonlinearVectorString(colMargins, decimalPlaces)),
		fmt.Sprintf("strictly_row_diagonally_dominant = %t", rowStrict),
		fmt.Sprintf("strictly_column_diagonally_dominant = %t", colStrict),
		fmt.Sprintf("gauss_seidel_guaranteed = %t", rowStrict || colStrict),
	), nil
}

func LinearIterationConvergenceDataString(matrixRaw string, decimalPlaces int, optArgs ...string) (string, error) {
	if len(optArgs) > 1 {
		return "", fmt.Errorf("usage: linear_iteration_convergence_data(G[, norm])")
	}
	G, err := parseNumericMatrixLiteral(matrixRaw)
	if err != nil {
		return "", err
	}
	norm := "inf"
	if len(optArgs) == 1 {
		norm = normalizeM373NormName(optArgs[0])
	}
	value, err := matrixNormByName(G, norm)
	if err != nil {
		return "", err
	}
	status := "proved_feasible"
	if value >= 1 {
		status = "semidecidable_unknown"
	}
	return formatBlumFields(
		"status = "+status,
		"method = M373 sufficient matrix-iteration convergence criterion",
		fmt.Sprintf("norm = %s", norm),
		fmt.Sprintf("norm_value = %s", formatEigenFloat(value, decimalPlaces)),
		fmt.Sprintf("convergence_guaranteed = %t", value < 1),
	), nil
}

func LinearIterationStoppingDataString(prevRaw, currRaw, lambdaRaw string, decimalPlaces int) (string, error) {
	prev, err := parseNumericVectorLiteral(prevRaw)
	if err != nil {
		return "", fmt.Errorf("invalid previous iterate: %w", err)
	}
	curr, err := parseNumericVectorLiteral(currRaw)
	if err != nil {
		return "", fmt.Errorf("invalid current iterate: %w", err)
	}
	if len(prev) != len(curr) {
		return "", fmt.Errorf("iterate dimensions must match")
	}
	lambda, err := parseStandaloneRealFloat(lambdaRaw)
	if err != nil {
		return "", fmt.Errorf("invalid lambda: %w", err)
	}
	if math.Abs(lambda) >= 1 {
		return "", fmt.Errorf("linear_iteration_stopping_data requires |lambda| < 1")
	}
	diff := make([]float64, len(prev))
	for i := range diff {
		diff[i] = curr[i] - prev[i]
	}
	step := infNorm(diff)
	bound := math.Abs(lambda) * step / (1 - math.Abs(lambda))
	return formatBlumFields(
		"status = proved_feasible",
		"method = M373 displacement-ratio stopping bound",
		fmt.Sprintf("step_inf_norm = %s", formatEigenFloat(step, decimalPlaces)),
		fmt.Sprintf("lambda = %s", formatEigenFloat(lambda, decimalPlaces)),
		fmt.Sprintf("error_bound = %s", formatEigenFloat(bound, decimalPlaces)),
	), nil
}

func normalizeM373NormName(raw string) string {
	norm := strings.ToLower(strings.TrimSpace(raw))
	switch norm {
	case "∞", "infinity", "max", "linf":
		return "inf"
	case "l1":
		return "1"
	case "l2", "euclidean":
		return "2"
	default:
		return norm
	}
}

func vectorNormByName(v []float64, norm string) (float64, error) {
	switch norm {
	case "1":
		sum := 0.0
		for _, x := range v {
			sum += math.Abs(x)
		}
		return sum, nil
	case "2":
		return l2Norm(v), nil
	case "inf":
		return infNorm(v), nil
	default:
		return 0, fmt.Errorf("unsupported norm %q; use 1, 2, or inf", norm)
	}
}

func matrixNormByName(A [][]float64, norm string) (float64, error) {
	switch norm {
	case "1":
		best := 0.0
		for j := range A {
			sum := 0.0
			for i := range A {
				sum += math.Abs(A[i][j])
			}
			if sum > best {
				best = sum
			}
		}
		return best, nil
	case "2":
		res, err := singularValueDecomposition(A, 1e-10, 100)
		if err != nil {
			return 0, err
		}
		if len(res.SingularValues) == 0 {
			return 0, fmt.Errorf("svd returned no singular values")
		}
		return res.SingularValues[0], nil
	case "inf":
		return infNorm(matrixAbsRowSums(A)), nil
	default:
		return 0, fmt.Errorf("unsupported norm %q; use 1, 2, or inf", norm)
	}
}

func linearIterationMatrix(A [][]float64, method string, omega float64) ([][]float64, error) {
	n := len(A)
	for i := range A {
		if A[i][i] == 0 {
			return nil, fmt.Errorf("zero diagonal entry at row %d", i+1)
		}
	}
	G := make([][]float64, n)
	for i := range G {
		G[i] = make([]float64, n)
	}
	switch method {
	case "jacobi":
		for i := range A {
			for j := range A {
				if i != j {
					G[i][j] = -A[i][j] / A[i][i]
				}
			}
		}
	case "gauss-seidel", "gauss_seidel":
		for j := 0; j < n; j++ {
			rhs := make([]float64, n)
			for i := 0; i < n; i++ {
				if j > i {
					rhs[i] = -A[i][j]
				}
			}
			col, err := solveLowerTriangularWithDiagonal(A, rhs)
			if err != nil {
				return nil, err
			}
			for i := range col {
				G[i][j] = col[i]
			}
		}
	case "sor":
		if omega <= 0 || omega >= 2 {
			return nil, fmt.Errorf("SOR omega should satisfy 0 < omega < 2")
		}
		for j := 0; j < n; j++ {
			rhs := make([]float64, n)
			for i := 0; i < n; i++ {
				if j == i {
					rhs[i] = (1 - omega) * A[i][i]
				} else if j > i {
					rhs[i] = -omega * A[i][j]
				}
			}
			lower := make([][]float64, n)
			for i := range A {
				lower[i] = make([]float64, n)
				for k := 0; k <= i; k++ {
					lower[i][k] = A[i][k]
					if k == i {
						lower[i][k] /= omega
					}
				}
			}
			col, err := solveLowerTriangularWithDiagonal(lower, rhs)
			if err != nil {
				return nil, err
			}
			for i := range col {
				G[i][j] = col[i]
			}
		}
	default:
		return nil, fmt.Errorf("unsupported method %q; use jacobi, gauss_seidel, or sor", method)
	}
	return G, nil
}

func solveLowerTriangularWithDiagonal(L [][]float64, b []float64) ([]float64, error) {
	n := len(L)
	x := make([]float64, n)
	for i := 0; i < n; i++ {
		sum := b[i]
		for j := 0; j < i; j++ {
			sum -= L[i][j] * x[j]
		}
		if L[i][i] == 0 {
			return nil, fmt.Errorf("singular lower triangular matrix")
		}
		x[i] = sum / L[i][i]
	}
	return x, nil
}
