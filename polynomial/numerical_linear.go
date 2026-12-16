package polynomial

import (
	"fmt"
	"math"
	"strings"
)

type iterativeRefinementResult struct {
	Solution   []float64
	Residual   []float64
	Correction []float64
	Condition  float64
	Iterations int
	Digits     int
}

type roundedLUFactorization struct {
	LU   [][]float64
	Perm []int
}

type numericLinearIterativeResult struct {
	Solution   []float64
	Residual   []float64
	Iterations int
}

type numericGaussianEliminationResult struct {
	Upper    [][]float64
	Solution []float64
	Perm     []int
}

type numericLUResult struct {
	L        [][]float64
	U        [][]float64
	Y        []float64
	Solution []float64
}

type numericLDLTResult struct {
	L        [][]float64
	D        []float64
	Y        []float64
	Z        []float64
	Solution []float64
}

type numericCholeskyResult struct {
	L        [][]float64
	Y        []float64
	Solution []float64
}

type numericCroutTridiagonalResult struct {
	L        [][]float64
	U        [][]float64
	Z        []float64
	Solution []float64
}

func JacobiIterationString(matrixRaw, rhsRaw, x0Raw string, decimalPlaces int, optArgs ...string) (string, error) {
	A, err := parseNumericMatrixLiteral(matrixRaw)
	if err != nil {
		return "", err
	}
	b, err := parseNumericVectorLiteral(rhsRaw)
	if err != nil {
		return "", fmt.Errorf("invalid right-hand side vector: %w", err)
	}
	x0, err := parseNumericVectorLiteral(x0Raw)
	if err != nil {
		return "", fmt.Errorf("invalid initial approximation vector: %w", err)
	}
	tol, maxIter, err := parseNumericMethodOptions(decimalPlaces, optArgs...)
	if err != nil {
		return "", err
	}
	res, err := jacobiIterationSolve(A, b, x0, tol, maxIter)
	if err != nil {
		return "", err
	}
	return formatNumericLinearIterativeResultString(res, decimalPlaces), nil
}

func GaussSeidelIterationString(matrixRaw, rhsRaw, x0Raw string, decimalPlaces int, optArgs ...string) (string, error) {
	A, err := parseNumericMatrixLiteral(matrixRaw)
	if err != nil {
		return "", err
	}
	b, err := parseNumericVectorLiteral(rhsRaw)
	if err != nil {
		return "", fmt.Errorf("invalid right-hand side vector: %w", err)
	}
	x0, err := parseNumericVectorLiteral(x0Raw)
	if err != nil {
		return "", fmt.Errorf("invalid initial approximation vector: %w", err)
	}
	tol, maxIter, err := parseNumericMethodOptions(decimalPlaces, optArgs...)
	if err != nil {
		return "", err
	}
	res, err := gaussSeidelIterationSolve(A, b, x0, tol, maxIter)
	if err != nil {
		return "", err
	}
	return formatNumericLinearIterativeResultString(res, decimalPlaces), nil
}

func SORString(matrixRaw, rhsRaw, x0Raw, omegaRaw string, decimalPlaces int, optArgs ...string) (string, error) {
	A, err := parseNumericMatrixLiteral(matrixRaw)
	if err != nil {
		return "", err
	}
	b, err := parseNumericVectorLiteral(rhsRaw)
	if err != nil {
		return "", fmt.Errorf("invalid right-hand side vector: %w", err)
	}
	x0, err := parseNumericVectorLiteral(x0Raw)
	if err != nil {
		return "", fmt.Errorf("invalid initial approximation vector: %w", err)
	}
	omega, err := parseStandalonePositiveFloat(omegaRaw)
	if err != nil {
		return "", fmt.Errorf("invalid relaxation parameter: %w", err)
	}
	tol, maxIter, err := parseNumericMethodOptions(decimalPlaces, optArgs...)
	if err != nil {
		return "", err
	}
	res, err := sorSolve(A, b, x0, omega, tol, maxIter)
	if err != nil {
		return "", err
	}
	return formatNumericLinearIterativeResultString(res, decimalPlaces), nil
}

func IterativeRefinementString(matrixRaw, rhsRaw string, decimalPlaces int, optArgs ...string) (string, error) {
	A, err := parseNumericMatrixLiteral(matrixRaw)
	if err != nil {
		return "", err
	}
	b, err := parseNumericVectorLiteral(rhsRaw)
	if err != nil {
		return "", fmt.Errorf("invalid right-hand side vector: %w", err)
	}
	tol, maxIter, digits, err := parseIterativeRefinementOptions(decimalPlaces, optArgs...)
	if err != nil {
		return "", err
	}
	res, err := iterativeRefinementSolve(A, b, tol, maxIter, digits)
	if err != nil {
		return "", err
	}
	return formatIterativeRefinementResultString(res, decimalPlaces), nil
}

func GaussianEliminationString(matrixRaw, rhsRaw string, decimalPlaces int) (string, error) {
	A, err := parseNumericMatrixLiteral(matrixRaw)
	if err != nil {
		return "", err
	}
	b, err := parseNumericVectorLiteral(rhsRaw)
	if err != nil {
		return "", fmt.Errorf("invalid right-hand side vector: %w", err)
	}
	res, err := gaussianEliminationSolveVariant(A, b, "none")
	if err != nil {
		return "", err
	}
	return formatGaussianEliminationResultString(res, decimalPlaces, false), nil
}

func GaussianEliminationPPString(matrixRaw, rhsRaw string, decimalPlaces int) (string, error) {
	A, err := parseNumericMatrixLiteral(matrixRaw)
	if err != nil {
		return "", err
	}
	b, err := parseNumericVectorLiteral(rhsRaw)
	if err != nil {
		return "", fmt.Errorf("invalid right-hand side vector: %w", err)
	}
	res, err := gaussianEliminationSolveVariant(A, b, "partial")
	if err != nil {
		return "", err
	}
	return formatGaussianEliminationResultString(res, decimalPlaces, true), nil
}

func GaussianEliminationSPPString(matrixRaw, rhsRaw string, decimalPlaces int) (string, error) {
	A, err := parseNumericMatrixLiteral(matrixRaw)
	if err != nil {
		return "", err
	}
	b, err := parseNumericVectorLiteral(rhsRaw)
	if err != nil {
		return "", fmt.Errorf("invalid right-hand side vector: %w", err)
	}
	res, err := gaussianEliminationSolveVariant(A, b, "scaled")
	if err != nil {
		return "", err
	}
	return formatGaussianEliminationResultString(res, decimalPlaces, true), nil
}

func LUFactorizationString(matrixRaw string, decimalPlaces int, optArgs ...string) (string, error) {
	A, err := parseNumericMatrixLiteral(matrixRaw)
	if err != nil {
		return "", err
	}
	if len(optArgs) > 1 {
		return "", fmt.Errorf("usage: lu_factorization(A[, b])")
	}
	res, err := luFactorizationSolve(A, optArgs)
	if err != nil {
		return "", err
	}
	return formatLUResultString(res, decimalPlaces), nil
}

func LDLTFactorizationString(matrixRaw string, decimalPlaces int, optArgs ...string) (string, error) {
	A, err := parseNumericMatrixLiteral(matrixRaw)
	if err != nil {
		return "", err
	}
	if len(optArgs) > 1 {
		return "", fmt.Errorf("usage: ldlt_factorization(A[, b])")
	}
	res, err := ldltFactorizationSolve(A, optArgs)
	if err != nil {
		return "", err
	}
	return formatLDLTResultString(res, decimalPlaces), nil
}

func CholeskyFactorizationString(matrixRaw string, decimalPlaces int, optArgs ...string) (string, error) {
	A, err := parseNumericMatrixLiteral(matrixRaw)
	if err != nil {
		return "", err
	}
	if len(optArgs) > 1 {
		return "", fmt.Errorf("usage: cholesky_factorization(A[, b])")
	}
	res, err := choleskyFactorizationSolve(A, optArgs)
	if err != nil {
		return "", err
	}
	return formatCholeskyResultString(res, decimalPlaces), nil
}

func CroutTridiagonalString(matrixRaw, rhsRaw string, decimalPlaces int) (string, error) {
	A, err := parseNumericMatrixLiteral(matrixRaw)
	if err != nil {
		return "", err
	}
	b, err := parseNumericVectorLiteral(rhsRaw)
	if err != nil {
		return "", fmt.Errorf("invalid right-hand side vector: %w", err)
	}
	res, err := croutTridiagonalSolve(A, b)
	if err != nil {
		return "", err
	}
	return formatCroutTridiagonalResultString(res, decimalPlaces), nil
}

func parseIterativeRefinementOptions(decimalPlaces int, optArgs ...string) (float64, int, int, error) {
	digits := 10
	if decimalPlaces > 0 {
		digits = minInt(decimalPlaces, 10)
	}
	defaultMaxIter := 10
	if len(optArgs) > 3 {
		return 0, 0, 0, fmt.Errorf("too many optional arguments")
	}
	if len(optArgs) == 3 {
		parsedDigits, err := parseStandalonePositiveInt(optArgs[2])
		if err != nil {
			return 0, 0, 0, fmt.Errorf("invalid digit count: %w", err)
		}
		digits = parsedDigits
	}
	tol := math.Pow(10, -float64(digits))
	if len(optArgs) >= 1 {
		parsedTol, err := parseStandalonePositiveFloat(optArgs[0])
		if err != nil {
			return 0, 0, 0, fmt.Errorf("invalid tolerance: %w", err)
		}
		tol = parsedTol
	}
	maxIter := defaultMaxIter
	if len(optArgs) >= 2 {
		parsedMaxIter, err := parseStandalonePositiveInt(optArgs[1])
		if err != nil {
			return 0, 0, 0, fmt.Errorf("invalid max iteration count: %w", err)
		}
		maxIter = parsedMaxIter
	}
	return tol, maxIter, digits, nil
}

func iterativeRefinementSolve(A [][]float64, b []float64, tol float64, maxIter, digits int) (*iterativeRefinementResult, error) {
	if len(A) == 0 {
		return nil, fmt.Errorf("matrix must not be empty")
	}
	if len(A) != len(b) {
		return nil, fmt.Errorf("dimension mismatch: matrix has %d rows, rhs has %d entries", len(A), len(b))
	}
	for i := range A {
		if len(A[i]) != len(A) {
			return nil, fmt.Errorf("matrix must be square")
		}
	}
	if digits <= 0 {
		return nil, fmt.Errorf("digit count must be positive")
	}

	// Algorithm 7.4 assumes t-digit arithmetic for the elimination and correction
	// solves, with residuals recomputed in double precision. We model the t-digit
	// arithmetic by rounding stored elimination updates and corrected iterates to
	// the requested number of significant digits. This preserves the structure of
	// iterative refinement even when the OCR source's hand-worked intermediate
	// decimals are not uniquely recoverable.
	factor, err := factorizeRoundedLU(A, digits)
	if err != nil {
		return nil, err
	}
	x, err := solveRoundedLU(factor, b, digits)
	if err != nil {
		return nil, err
	}

	cond := 0.0
	for k := 1; k <= maxIter; k++ {
		residual := residualVector(A, x, b)
		y, err := solveRoundedLU(factor, residual, digits)
		if err != nil {
			return nil, err
		}
		xx := make([]float64, len(x))
		for i := range x {
			xx[i] = roundToSignificantDigits(x[i]+y[i], digits)
		}
		if k == 1 {
			denom := infNorm(xx)
			if denom == 0 {
				denom = 1
			}
			cond = infNorm(y) / denom * math.Pow(10, float64(digits))
		}
		if infNorm(subVectors(xx, x)) < tol {
			finalResidual := residualVector(A, xx, b)
			return &iterativeRefinementResult{
				Solution:   xx,
				Residual:   finalResidual,
				Correction: y,
				Condition:  cond,
				Iterations: k,
				Digits:     digits,
			}, nil
		}
		x = xx
	}
	finalResidual := residualVector(A, x, b)
	return nil, fmt.Errorf("maximum number of iterations exceeded (last residual inf-norm = %s)", formatEigenFloat(infNorm(finalResidual), minInt(digits, 12)))
}

func factorizeRoundedLU(A [][]float64, digits int) (*roundedLUFactorization, error) {
	n := len(A)
	LU := make([][]float64, n)
	perm := make([]int, n)
	for i := 0; i < n; i++ {
		if len(A[i]) != n {
			return nil, fmt.Errorf("matrix must be square")
		}
		LU[i] = make([]float64, n)
		for j := 0; j < n; j++ {
			LU[i][j] = roundToSignificantDigits(A[i][j], digits)
		}
		perm[i] = i
	}

	for k := 0; k < n-1; k++ {
		pivot := k
		maxAbs := math.Abs(LU[k][k])
		for row := k + 1; row < n; row++ {
			if v := math.Abs(LU[row][k]); v > maxAbs {
				maxAbs = v
				pivot = row
			}
		}
		if maxAbs == 0 {
			return nil, fmt.Errorf("singular matrix")
		}
		if pivot != k {
			LU[k], LU[pivot] = LU[pivot], LU[k]
			perm[k], perm[pivot] = perm[pivot], perm[k]
		}
		for i := k + 1; i < n; i++ {
			LU[i][k] = roundDiv(LU[i][k], LU[k][k], digits)
			for j := k + 1; j < n; j++ {
				LU[i][j] = roundSub(LU[i][j], roundMul(LU[i][k], LU[k][j], digits), digits)
			}
		}
	}
	if math.Abs(LU[n-1][n-1]) == 0 {
		return nil, fmt.Errorf("singular matrix")
	}
	return &roundedLUFactorization{LU: LU, Perm: perm}, nil
}

func solveRoundedLU(factor *roundedLUFactorization, b []float64, digits int) ([]float64, error) {
	if factor == nil {
		return nil, fmt.Errorf("LU factorization must not be nil")
	}
	n := len(factor.LU)
	if len(b) != n {
		return nil, fmt.Errorf("dimension mismatch")
	}
	pb := make([]float64, n)
	for i := 0; i < n; i++ {
		pb[i] = roundToSignificantDigits(b[factor.Perm[i]], digits)
	}
	y := make([]float64, n)
	for i := 0; i < n; i++ {
		sum := pb[i]
		for j := 0; j < i; j++ {
			sum -= factor.LU[i][j] * y[j]
		}
		y[i] = roundToSignificantDigits(sum, digits)
	}
	x := make([]float64, n)
	for i := n - 1; i >= 0; i-- {
		sum := y[i]
		for j := i + 1; j < n; j++ {
			sum -= factor.LU[i][j] * x[j]
		}
		if factor.LU[i][i] == 0 {
			return nil, fmt.Errorf("singular matrix")
		}
		x[i] = roundDiv(sum, factor.LU[i][i], digits)
	}
	return x, nil
}

func residualVector(A [][]float64, x, b []float64) []float64 {
	r := make([]float64, len(b))
	for i := range A {
		sum := 0.0
		for j := range A[i] {
			sum += A[i][j] * x[j]
		}
		r[i] = b[i] - sum
	}
	return r
}

func roundToSignificantDigits(x float64, digits int) float64 {
	if digits <= 0 || x == 0 || math.IsNaN(x) || math.IsInf(x, 0) {
		return x
	}
	scale := math.Pow(10, float64(digits-1)-math.Floor(math.Log10(math.Abs(x))))
	return math.Round(x*scale) / scale
}

func roundSub(a, b float64, digits int) float64 { return roundToSignificantDigits(a-b, digits) }
func roundMul(a, b float64, digits int) float64 { return roundToSignificantDigits(a*b, digits) }
func roundDiv(a, b float64, digits int) float64 { return roundToSignificantDigits(a/b, digits) }

func formatIterativeRefinementResultString(res *iterativeRefinementResult, decimalPlaces int) string {
	if res == nil {
		return "{}"
	}
	return fmt.Sprintf("{x = %s, r = %s, y = %s, cond = %s, digits = %d, iterations = %d}",
		formatNonlinearVectorString(res.Solution, decimalPlaces),
		formatNonlinearVectorString(res.Residual, decimalPlaces),
		formatNonlinearVectorString(res.Correction, decimalPlaces),
		formatEigenFloat(res.Condition, decimalPlaces),
		res.Digits,
		res.Iterations,
	)
}

func jacobiIterationSolve(A [][]float64, b, x0 []float64, tol float64, maxIter int) (*numericLinearIterativeResult, error) {
	return stationaryIterationSolve(A, b, x0, 1, tol, maxIter, "jacobi")
}

func gaussSeidelIterationSolve(A [][]float64, b, x0 []float64, tol float64, maxIter int) (*numericLinearIterativeResult, error) {
	return stationaryIterationSolve(A, b, x0, 1, tol, maxIter, "gauss-seidel")
}

func sorSolve(A [][]float64, b, x0 []float64, omega, tol float64, maxIter int) (*numericLinearIterativeResult, error) {
	if omega <= 0 || omega >= 2 {
		return nil, fmt.Errorf("relaxation parameter must satisfy 0 < omega < 2")
	}
	return stationaryIterationSolve(A, b, x0, omega, tol, maxIter, "sor")
}

func stationaryIterationSolve(A [][]float64, b, x0 []float64, omega, tol float64, maxIter int, mode string) (*numericLinearIterativeResult, error) {
	if len(A) == 0 {
		return nil, fmt.Errorf("matrix must not be empty")
	}
	if len(A) != len(b) || len(A) != len(x0) {
		return nil, fmt.Errorf("dimension mismatch between matrix, rhs, and initial vector")
	}
	n := len(A)
	for i := range A {
		if len(A[i]) != n {
			return nil, fmt.Errorf("matrix must be square")
		}
		if A[i][i] == 0 {
			return nil, fmt.Errorf("zero diagonal entry at row %d", i+1)
		}
	}
	if tol <= 0 {
		return nil, fmt.Errorf("tolerance must be positive")
	}
	if maxIter <= 0 {
		return nil, fmt.Errorf("maximum number of iterations must be positive")
	}

	xOld := cloneNumericVector(x0)
	xNew := make([]float64, n)
	lastDelta := 0.0
	for k := 1; k <= maxIter; k++ {
		copy(xNew, xOld)
		for i := 0; i < n; i++ {
			sumLower := 0.0
			for j := 0; j < i; j++ {
				switch mode {
				case "jacobi":
					sumLower += A[i][j] * xOld[j]
				case "gauss-seidel", "sor":
					sumLower += A[i][j] * xNew[j]
				default:
					return nil, fmt.Errorf("unsupported stationary iteration mode %q", mode)
				}
			}
			sumUpper := 0.0
			for j := i + 1; j < n; j++ {
				sumUpper += A[i][j] * xOld[j]
			}
			base := (b[i] - sumLower - sumUpper) / A[i][i]
			switch mode {
			case "jacobi", "gauss-seidel":
				xNew[i] = base
			case "sor":
				xNew[i] = (1-omega)*xOld[i] + omega*base
			}
		}
		lastDelta = infNorm(subVectors(xNew, xOld))
		if lastDelta < tol {
			return &numericLinearIterativeResult{
				Solution:   cloneNumericVector(xNew),
				Residual:   residualVector(A, xNew, b),
				Iterations: k,
			}, nil
		}
		copy(xOld, xNew)
	}

	return nil, fmt.Errorf("maximum number of iterations exceeded (last update inf-norm = %s)", formatEigenFloat(lastDelta, 12))
}

func ConjugateGradientString(matrixRaw, rhsRaw, x0Raw string, decimalPlaces int, optArgs ...string) (string, error) {
	A, err := parseNumericMatrixLiteral(matrixRaw)
	if err != nil {
		return "", err
	}
	b, err := parseNumericVectorLiteral(rhsRaw)
	if err != nil {
		return "", fmt.Errorf("invalid right-hand side vector: %w", err)
	}
	x0, err := parseNumericVectorLiteral(x0Raw)
	if err != nil {
		return "", fmt.Errorf("invalid initial approximation vector: %w", err)
	}
	tol, maxIter, err := parseNumericMethodOptions(decimalPlaces, optArgs...)
	if err != nil {
		return "", err
	}
	res, err := conjugateGradientSolve(A, b, x0, tol, maxIter)
	if err != nil {
		return "", err
	}
	return formatNumericLinearIterativeResultString(res, decimalPlaces), nil
}

func PreconditionedConjugateGradientString(matrixRaw, rhsRaw, cInvRaw, x0Raw string, decimalPlaces int, optArgs ...string) (string, error) {
	A, err := parseNumericMatrixLiteral(matrixRaw)
	if err != nil {
		return "", err
	}
	b, err := parseNumericVectorLiteral(rhsRaw)
	if err != nil {
		return "", fmt.Errorf("invalid right-hand side vector: %w", err)
	}
	Cinv, err := parseNumericMatrixLiteral(cInvRaw)
	if err != nil {
		return "", fmt.Errorf("invalid preconditioning matrix: %w", err)
	}
	x0, err := parseNumericVectorLiteral(x0Raw)
	if err != nil {
		return "", fmt.Errorf("invalid initial approximation vector: %w", err)
	}
	tol, maxIter, err := parseNumericMethodOptions(decimalPlaces, optArgs...)
	if err != nil {
		return "", err
	}
	res, err := preconditionedConjugateGradientSolve(A, b, Cinv, x0, tol, maxIter)
	if err != nil {
		return "", err
	}
	return formatNumericLinearIterativeResultString(res, decimalPlaces), nil
}

func conjugateGradientSolve(A [][]float64, b, x0 []float64, tol float64, maxIter int) (*numericLinearIterativeResult, error) {
	if err := validateSPDLinearInputs(A, b, x0); err != nil {
		return nil, err
	}

	x := cloneNumericVector(x0)
	r := subVectors(b, matVecMul(A, x))
	v := cloneNumericVector(r)

	rr := dot(r, r)
	for k := 1; k <= maxIter; k++ {
		if l2Norm(v) < tol {
			return &numericLinearIterativeResult{
				Solution:   x,
				Residual:   r,
				Iterations: k - 1,
			}, nil
		}
		u := matVecMul(A, v)
		den := dot(v, u)
		if math.Abs(den) <= 1e-14 {
			return nil, fmt.Errorf("conjugate_gradient encountered a breakdown: <v,Av> is zero")
		}
		tk := rr / den
		x = addVectors(x, scaleVector(v, tk))
		r = subVectors(r, scaleVector(u, tk))
		rrNext := dot(r, r)
		if math.Sqrt(rrNext) < tol {
			return &numericLinearIterativeResult{
				Solution:   x,
				Residual:   r,
				Iterations: k,
			}, nil
		}
		sk := rrNext / rr
		v = addVectors(r, scaleVector(v, sk))
		rr = rrNext
	}

	return nil, fmt.Errorf("maximum number of iterations exceeded (last residual l2-norm = %s)", formatEigenFloat(l2Norm(r), 12))
}

func preconditionedConjugateGradientSolve(A [][]float64, b []float64, Cinv [][]float64, x0 []float64, tol float64, maxIter int) (*numericLinearIterativeResult, error) {
	if err := validateSPDLinearInputs(A, b, x0); err != nil {
		return nil, err
	}
	if len(Cinv) != len(A) {
		return nil, fmt.Errorf("preconditioning matrix dimension mismatch")
	}
	for i := range Cinv {
		if len(Cinv[i]) != len(A) {
			return nil, fmt.Errorf("preconditioning matrix must be square")
		}
	}

	x := cloneNumericVector(x0)
	r := subVectors(b, matVecMul(A, x))
	w := matVecMul(Cinv, r)
	v := transposeMatVecMul(Cinv, w)
	alpha := dot(w, w)

	for k := 1; k <= maxIter; k++ {
		if l2Norm(v) < tol {
			return &numericLinearIterativeResult{
				Solution:   x,
				Residual:   r,
				Iterations: k - 1,
			}, nil
		}
		u := matVecMul(A, v)
		den := dot(v, u)
		if math.Abs(den) <= 1e-14 {
			return nil, fmt.Errorf("preconditioned_conjugate_gradient encountered a breakdown: <v,Av> is zero")
		}
		tk := alpha / den
		x = addVectors(x, scaleVector(v, tk))
		r = subVectors(r, scaleVector(u, tk))
		w = matVecMul(Cinv, r)
		beta := dot(w, w)
		if math.Abs(beta) < tol && l2Norm(r) < tol {
			return &numericLinearIterativeResult{
				Solution:   x,
				Residual:   r,
				Iterations: k,
			}, nil
		}
		sk := beta / alpha
		v = addVectors(transposeMatVecMul(Cinv, w), scaleVector(v, sk))
		alpha = beta
	}

	return nil, fmt.Errorf("maximum number of iterations exceeded (last residual l2-norm = %s)", formatEigenFloat(l2Norm(r), 12))
}

func validateSPDLinearInputs(A [][]float64, b, x0 []float64) error {
	if len(A) == 0 {
		return fmt.Errorf("matrix must not be empty")
	}
	if len(A) != len(b) || len(A) != len(x0) {
		return fmt.Errorf("dimension mismatch between matrix, rhs, and initial vector")
	}
	for i := range A {
		if len(A[i]) != len(A) {
			return fmt.Errorf("matrix must be square")
		}
	}
	if !isSymmetricNumericMatrix(A, 1e-12) {
		return fmt.Errorf("matrix must be symmetric")
	}
	return nil
}

func transposeMatVecMul(A [][]float64, x []float64) []float64 {
	if len(A) == 0 {
		return nil
	}
	y := make([]float64, len(A[0]))
	for i := range A {
		for j := range A[i] {
			y[j] += A[i][j] * x[i]
		}
	}
	return y
}

func cloneNumericVector(v []float64) []float64 {
	out := make([]float64, len(v))
	copy(out, v)
	return out
}

func formatNumericLinearIterativeResultString(res *numericLinearIterativeResult, decimalPlaces int) string {
	if res == nil {
		return "{}"
	}
	return fmt.Sprintf("{x = %s, r = %s, iterations = %d}",
		formatNonlinearVectorString(res.Solution, decimalPlaces),
		formatNonlinearVectorString(res.Residual, decimalPlaces),
		res.Iterations,
	)
}

func gaussianEliminationSolveVariant(A [][]float64, b []float64, pivotMode string) (*numericGaussianEliminationResult, error) {
	if len(A) == 0 {
		return nil, fmt.Errorf("matrix must not be empty")
	}
	if len(A) != len(b) {
		return nil, fmt.Errorf("dimension mismatch: matrix has %d rows, rhs has %d entries", len(A), len(b))
	}
	n := len(A)
	aug := make([][]float64, n)
	for i := 0; i < n; i++ {
		if len(A[i]) != n {
			return nil, fmt.Errorf("matrix must be square")
		}
		aug[i] = make([]float64, n+1)
		copy(aug[i], A[i])
		aug[i][n] = b[i]
	}
	perm := make([]int, n)
	scales := make([]float64, n)
	for i := 0; i < n; i++ {
		perm[i] = i
		if pivotMode == "scaled" {
			for j := 0; j < n; j++ {
				if v := math.Abs(aug[i][j]); v > scales[i] {
					scales[i] = v
				}
			}
			if scales[i] <= 1e-14 {
				return nil, fmt.Errorf("singular matrix")
			}
		}
	}

	for col := 0; col < n-1; col++ {
		pivot := col
		switch pivotMode {
		case "none":
			if math.Abs(aug[col][col]) <= 1e-14 {
				pivot = -1
				for row := col + 1; row < n; row++ {
					if math.Abs(aug[row][col]) > 1e-14 {
						pivot = row
						break
					}
				}
				if pivot == -1 {
					return nil, fmt.Errorf("no unique solution exists")
				}
			}
		case "partial":
			maxAbs := 0.0
			for row := col; row < n; row++ {
				if v := math.Abs(aug[row][col]); v > maxAbs+1e-14 {
					maxAbs = v
					pivot = row
				}
			}
			if maxAbs <= 1e-14 {
				return nil, fmt.Errorf("no unique solution exists")
			}
		case "scaled":
			maxRatio := 0.0
			for row := col; row < n; row++ {
				ratio := math.Abs(aug[row][col]) / scales[row]
				if ratio > maxRatio+1e-14 {
					maxRatio = ratio
					pivot = row
				}
			}
			if maxRatio <= 1e-14 {
				return nil, fmt.Errorf("no unique solution exists")
			}
		default:
			return nil, fmt.Errorf("unsupported pivoting mode %q", pivotMode)
		}
		if pivot != col {
			aug[col], aug[pivot] = aug[pivot], aug[col]
			perm[col], perm[pivot] = perm[pivot], perm[col]
			if pivotMode == "scaled" {
				scales[col], scales[pivot] = scales[pivot], scales[col]
			}
		}
		if math.Abs(aug[col][col]) <= 1e-14 {
			return nil, fmt.Errorf("no unique solution exists")
		}
		for row := col + 1; row < n; row++ {
			factor := aug[row][col] / aug[col][col]
			aug[row][col] = 0
			for j := col + 1; j <= n; j++ {
				aug[row][j] -= factor * aug[col][j]
			}
		}
	}
	if math.Abs(aug[n-1][n-1]) <= 1e-14 {
		return nil, fmt.Errorf("no unique solution exists")
	}
	x := make([]float64, n)
	for i := n - 1; i >= 0; i-- {
		sum := aug[i][n]
		for j := i + 1; j < n; j++ {
			sum -= aug[i][j] * x[j]
		}
		if math.Abs(aug[i][i]) <= 1e-14 {
			return nil, fmt.Errorf("no unique solution exists")
		}
		x[i] = sum / aug[i][i]
	}
	U := make([][]float64, n)
	for i := range U {
		U[i] = make([]float64, n)
		copy(U[i], aug[i][:n])
	}
	return &numericGaussianEliminationResult{Upper: U, Solution: x, Perm: perm}, nil
}

func luFactorizationSolve(A [][]float64, rhsArgs []string) (*numericLUResult, error) {
	n := len(A)
	if n == 0 {
		return nil, fmt.Errorf("matrix must not be empty")
	}
	L := make([][]float64, n)
	U := make([][]float64, n)
	for i := 0; i < n; i++ {
		if len(A[i]) != n {
			return nil, fmt.Errorf("matrix must be square")
		}
		L[i] = make([]float64, n)
		U[i] = make([]float64, n)
	}

	for i := 0; i < n; i++ {
		L[i][i] = 1
		for j := i; j < n; j++ {
			sum := A[i][j]
			for k := 0; k < i; k++ {
				sum -= L[i][k] * U[k][j]
			}
			U[i][j] = sum
		}
		if math.Abs(U[i][i]) <= 1e-14 {
			return nil, fmt.Errorf("singular matrix")
		}
		for j := i + 1; j < n; j++ {
			sum := A[j][i]
			for k := 0; k < i; k++ {
				sum -= L[j][k] * U[k][i]
			}
			L[j][i] = sum / U[i][i]
		}
	}

	res := &numericLUResult{L: L, U: U}
	if len(rhsArgs) == 0 {
		return res, nil
	}
	b, err := parseNumericVectorLiteral(rhsArgs[0])
	if err != nil {
		return nil, fmt.Errorf("invalid right-hand side vector: %w", err)
	}
	y, err := solveLowerUnitFloat(L, b)
	if err != nil {
		return nil, err
	}
	x, err := solveUpperFloat(U, y)
	if err != nil {
		return nil, err
	}
	res.Y = y
	res.Solution = x
	return res, nil
}

func ldltFactorizationSolve(A [][]float64, rhsArgs []string) (*numericLDLTResult, error) {
	n := len(A)
	if n == 0 {
		return nil, fmt.Errorf("matrix must not be empty")
	}
	if !isSymmetricNumericMatrix(A, 1e-12) {
		return nil, fmt.Errorf("ldlt_factorization requires a symmetric matrix")
	}
	L := make([][]float64, n)
	D := make([]float64, n)
	for i := 0; i < n; i++ {
		if len(A[i]) != n {
			return nil, fmt.Errorf("matrix must be square")
		}
		L[i] = make([]float64, n)
		L[i][i] = 1
	}

	for i := 0; i < n; i++ {
		v := make([]float64, i)
		for j := 0; j < i; j++ {
			v[j] = L[i][j] * D[j]
		}
		diag := A[i][i]
		for j := 0; j < i; j++ {
			diag -= L[i][j] * v[j]
		}
		if diag <= 1e-14 {
			return nil, fmt.Errorf("matrix is not positive definite")
		}
		D[i] = diag
		for j := i + 1; j < n; j++ {
			sum := A[j][i]
			for k := 0; k < i; k++ {
				sum -= L[j][k] * v[k]
			}
			L[j][i] = sum / D[i]
		}
	}

	res := &numericLDLTResult{L: L, D: D}
	if len(rhsArgs) == 0 {
		return res, nil
	}
	b, err := parseNumericVectorLiteral(rhsArgs[0])
	if err != nil {
		return nil, fmt.Errorf("invalid right-hand side vector: %w", err)
	}
	y, err := solveLowerUnitFloat(L, b)
	if err != nil {
		return nil, err
	}
	z := make([]float64, len(y))
	for i := range y {
		if math.Abs(D[i]) <= 1e-14 {
			return nil, fmt.Errorf("matrix is not positive definite")
		}
		z[i] = y[i] / D[i]
	}
	x, err := solveUpperFloat(transposeNumericMatrix(L), z)
	if err != nil {
		return nil, err
	}
	res.Y = y
	res.Z = z
	res.Solution = x
	return res, nil
}

func choleskyFactorizationSolve(A [][]float64, rhsArgs []string) (*numericCholeskyResult, error) {
	n := len(A)
	if n == 0 {
		return nil, fmt.Errorf("matrix must not be empty")
	}
	if !isSymmetricNumericMatrix(A, 1e-12) {
		return nil, fmt.Errorf("cholesky_factorization requires a symmetric matrix")
	}
	L := make([][]float64, n)
	for i := 0; i < n; i++ {
		if len(A[i]) != n {
			return nil, fmt.Errorf("matrix must be square")
		}
		L[i] = make([]float64, n)
	}

	for i := 0; i < n; i++ {
		sum := A[i][i]
		for k := 0; k < i; k++ {
			sum -= L[i][k] * L[i][k]
		}
		if sum <= 1e-14 {
			return nil, fmt.Errorf("matrix is not positive definite")
		}
		L[i][i] = math.Sqrt(sum)
		for j := i + 1; j < n; j++ {
			sum = A[j][i]
			for k := 0; k < i; k++ {
				sum -= L[j][k] * L[i][k]
			}
			L[j][i] = sum / L[i][i]
		}
	}

	res := &numericCholeskyResult{L: L}
	if len(rhsArgs) == 0 {
		return res, nil
	}
	b, err := parseNumericVectorLiteral(rhsArgs[0])
	if err != nil {
		return nil, fmt.Errorf("invalid right-hand side vector: %w", err)
	}
	y, err := solveLowerFloat(L, b)
	if err != nil {
		return nil, err
	}
	x, err := solveUpperFloat(transposeNumericMatrix(L), y)
	if err != nil {
		return nil, err
	}
	res.Y = y
	res.Solution = x
	return res, nil
}

func croutTridiagonalSolve(A [][]float64, b []float64) (*numericCroutTridiagonalResult, error) {
	diag, upper, lower, err := extractTridiagonalBands(A)
	if err != nil {
		return nil, err
	}
	if len(b) != len(diag) {
		return nil, fmt.Errorf("dimension mismatch: matrix has %d rows, rhs has %d entries", len(diag), len(b))
	}
	n := len(diag)
	if n == 0 {
		return nil, fmt.Errorf("matrix must not be empty")
	}

	lDiag := make([]float64, n)
	uSuper := make([]float64, maxInt(n-1, 0))
	z := make([]float64, n)
	lDiag[0] = diag[0]
	if math.Abs(lDiag[0]) <= 1e-14 {
		return nil, fmt.Errorf("singular tridiagonal system")
	}
	if n > 1 {
		uSuper[0] = upper[0] / lDiag[0]
	}
	z[0] = b[0] / lDiag[0]
	for i := 1; i <= n-2; i++ {
		lDiag[i] = diag[i] - lower[i-1]*uSuper[i-1]
		if math.Abs(lDiag[i]) <= 1e-14 {
			return nil, fmt.Errorf("singular tridiagonal system")
		}
		uSuper[i] = upper[i] / lDiag[i]
		z[i] = (b[i] - lower[i-1]*z[i-1]) / lDiag[i]
	}
	if n > 1 {
		lDiag[n-1] = diag[n-1] - lower[n-2]*uSuper[n-2]
		if math.Abs(lDiag[n-1]) <= 1e-14 {
			return nil, fmt.Errorf("singular tridiagonal system")
		}
		z[n-1] = (b[n-1] - lower[n-2]*z[n-2]) / lDiag[n-1]
	}

	x := make([]float64, n)
	x[n-1] = z[n-1]
	for i := n - 2; i >= 0; i-- {
		x[i] = z[i] - uSuper[i]*x[i+1]
	}

	L := make([][]float64, n)
	U := make([][]float64, n)
	for i := 0; i < n; i++ {
		L[i] = make([]float64, n)
		U[i] = make([]float64, n)
		L[i][i] = lDiag[i]
		U[i][i] = 1
		if i > 0 {
			L[i][i-1] = lower[i-1]
		}
		if i < n-1 {
			U[i][i+1] = uSuper[i]
		}
	}
	return &numericCroutTridiagonalResult{L: L, U: U, Z: z, Solution: x}, nil
}

func extractTridiagonalBands(A [][]float64) ([]float64, []float64, []float64, error) {
	n := len(A)
	if n == 0 {
		return nil, nil, nil, fmt.Errorf("matrix must not be empty")
	}
	diag := make([]float64, n)
	upper := make([]float64, maxInt(n-1, 0))
	lower := make([]float64, maxInt(n-1, 0))
	for i := 0; i < n; i++ {
		if len(A[i]) != n {
			return nil, nil, nil, fmt.Errorf("matrix must be square")
		}
		for j := 0; j < n; j++ {
			if math.Abs(A[i][j]) <= 1e-14 {
				continue
			}
			switch {
			case i == j:
				diag[i] = A[i][j]
			case j == i+1:
				upper[i] = A[i][j]
			case i == j+1:
				lower[j] = A[i][j]
			default:
				return nil, nil, nil, fmt.Errorf("matrix must be tridiagonal")
			}
		}
	}
	return diag, upper, lower, nil
}

func solveLowerUnitFloat(L [][]float64, b []float64) ([]float64, error) {
	n := len(L)
	if len(b) != n {
		return nil, fmt.Errorf("dimension mismatch")
	}
	y := make([]float64, n)
	for i := 0; i < n; i++ {
		sum := b[i]
		for j := 0; j < i; j++ {
			sum -= L[i][j] * y[j]
		}
		y[i] = sum
	}
	return y, nil
}

func solveLowerFloat(L [][]float64, b []float64) ([]float64, error) {
	n := len(L)
	if len(b) != n {
		return nil, fmt.Errorf("dimension mismatch")
	}
	y := make([]float64, n)
	for i := 0; i < n; i++ {
		sum := b[i]
		for j := 0; j < i; j++ {
			sum -= L[i][j] * y[j]
		}
		if math.Abs(L[i][i]) <= 1e-14 {
			return nil, fmt.Errorf("singular lower-triangular system")
		}
		y[i] = sum / L[i][i]
	}
	return y, nil
}

func solveUpperFloat(U [][]float64, b []float64) ([]float64, error) {
	n := len(U)
	if len(b) != n {
		return nil, fmt.Errorf("dimension mismatch")
	}
	x := make([]float64, n)
	for i := n - 1; i >= 0; i-- {
		sum := b[i]
		for j := i + 1; j < n; j++ {
			sum -= U[i][j] * x[j]
		}
		if math.Abs(U[i][i]) <= 1e-14 {
			return nil, fmt.Errorf("singular upper-triangular system")
		}
		x[i] = sum / U[i][i]
	}
	return x, nil
}

func transposeNumericMatrix(A [][]float64) [][]float64 {
	if len(A) == 0 {
		return nil
	}
	T := make([][]float64, len(A[0]))
	for i := range T {
		T[i] = make([]float64, len(A))
	}
	for i := range A {
		for j := range A[i] {
			T[j][i] = A[i][j]
		}
	}
	return T
}

func formatGaussianEliminationResultString(res *numericGaussianEliminationResult, decimalPlaces int, includePerm bool) string {
	if res == nil {
		return "{}"
	}
	if includePerm {
		return fmt.Sprintf("{NROW = %s, U = %s, x = %s}",
			formatPermutationString(res.Perm),
			formatNumericMatrixString(res.Upper, decimalPlaces),
			formatNumericVectorString(res.Solution, decimalPlaces))
	}
	return fmt.Sprintf("{U = %s, x = %s}",
		formatNumericMatrixString(res.Upper, decimalPlaces),
		formatNumericVectorString(res.Solution, decimalPlaces))
}

func formatLUResultString(res *numericLUResult, decimalPlaces int) string {
	if res == nil {
		return "{}"
	}
	if len(res.Solution) == 0 {
		return fmt.Sprintf("{L = %s, U = %s}",
			formatNumericMatrixString(res.L, decimalPlaces),
			formatNumericMatrixString(res.U, decimalPlaces))
	}
	return fmt.Sprintf("{L = %s, U = %s, y = %s, x = %s}",
		formatNumericMatrixString(res.L, decimalPlaces),
		formatNumericMatrixString(res.U, decimalPlaces),
		formatNumericVectorString(res.Y, decimalPlaces),
		formatNumericVectorString(res.Solution, decimalPlaces))
}

func formatLDLTResultString(res *numericLDLTResult, decimalPlaces int) string {
	if res == nil {
		return "{}"
	}
	if len(res.Solution) == 0 {
		return fmt.Sprintf("{L = %s, D = %s}",
			formatNumericMatrixString(res.L, decimalPlaces),
			formatNumericVectorString(res.D, decimalPlaces))
	}
	return fmt.Sprintf("{L = %s, D = %s, y = %s, z = %s, x = %s}",
		formatNumericMatrixString(res.L, decimalPlaces),
		formatNumericVectorString(res.D, decimalPlaces),
		formatNumericVectorString(res.Y, decimalPlaces),
		formatNumericVectorString(res.Z, decimalPlaces),
		formatNumericVectorString(res.Solution, decimalPlaces))
}

func formatCholeskyResultString(res *numericCholeskyResult, decimalPlaces int) string {
	if res == nil {
		return "{}"
	}
	if len(res.Solution) == 0 {
		return fmt.Sprintf("{L = %s}", formatNumericMatrixString(res.L, decimalPlaces))
	}
	return fmt.Sprintf("{L = %s, y = %s, x = %s}",
		formatNumericMatrixString(res.L, decimalPlaces),
		formatNumericVectorString(res.Y, decimalPlaces),
		formatNumericVectorString(res.Solution, decimalPlaces))
}

func formatCroutTridiagonalResultString(res *numericCroutTridiagonalResult, decimalPlaces int) string {
	if res == nil {
		return "{}"
	}
	return fmt.Sprintf("{L = %s, U = %s, z = %s, x = %s}",
		formatNumericMatrixString(res.L, decimalPlaces),
		formatNumericMatrixString(res.U, decimalPlaces),
		formatNumericVectorString(res.Z, decimalPlaces),
		formatNumericVectorString(res.Solution, decimalPlaces))
}

func formatPermutationString(perm []int) string {
	parts := make([]string, len(perm))
	for i, p := range perm {
		parts[i] = fmt.Sprintf("%d", p+1)
	}
	return "[" + strings.Join(parts, ", ") + "]"
}
