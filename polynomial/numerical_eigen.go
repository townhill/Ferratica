package polynomial

import (
	"fmt"
	"math"
	"math/big"
	"sort"
	"strconv"
	"strings"
)

type numericEigenResult struct {
	Eigenvalue            float64
	AcceleratedEigenvalue *float64
	Eigenvector           []float64
	Iterations            int
}

func PowerMethodString(matrixRaw, vectorRaw string, decimalPlaces int, optArgs ...string) (string, error) {
	A, err := parseNumericMatrixLiteral(matrixRaw)
	if err != nil {
		return "", err
	}
	x0, err := parseNumericVectorLiteral(vectorRaw)
	if err != nil {
		return "", err
	}
	tol, maxIter, err := parseNumericMethodOptions(decimalPlaces, optArgs...)
	if err != nil {
		return "", err
	}
	res, err := powerMethod(A, x0, tol, maxIter)
	if err != nil {
		return "", err
	}
	return formatEigenResultString(res, decimalPlaces), nil
}

func SymmetricPowerMethodString(matrixRaw, vectorRaw string, decimalPlaces int, optArgs ...string) (string, error) {
	A, err := parseNumericMatrixLiteral(matrixRaw)
	if err != nil {
		return "", err
	}
	x0, err := parseNumericVectorLiteral(vectorRaw)
	if err != nil {
		return "", err
	}
	if !isSymmetricNumericMatrix(A, 1e-12) {
		return "", fmt.Errorf("symmetric_power_method requires a symmetric matrix")
	}
	tol, maxIter, err := parseNumericMethodOptions(decimalPlaces, optArgs...)
	if err != nil {
		return "", err
	}
	res, err := symmetricPowerMethod(A, x0, tol, maxIter)
	if err != nil {
		return "", err
	}
	return formatEigenResultString(res, decimalPlaces), nil
}

func InversePowerMethodString(matrixRaw, vectorRaw string, decimalPlaces int, optArgs ...string) (string, error) {
	A, err := parseNumericMatrixLiteral(matrixRaw)
	if err != nil {
		return "", err
	}
	x0, err := parseNumericVectorLiteral(vectorRaw)
	if err != nil {
		return "", err
	}
	tol, maxIter, err := parseNumericMethodOptions(decimalPlaces, optArgs...)
	if err != nil {
		return "", err
	}
	res, err := inversePowerMethod(A, x0, tol, maxIter)
	if err != nil {
		return "", err
	}
	return formatEigenResultString(res, decimalPlaces), nil
}

func PowerMethodAitkenString(matrixRaw, vectorRaw string, decimalPlaces int, optArgs ...string) (string, error) {
	A, err := parseNumericMatrixLiteral(matrixRaw)
	if err != nil {
		return "", err
	}
	x0, err := parseNumericVectorLiteral(vectorRaw)
	if err != nil {
		return "", err
	}
	tol, maxIter, err := parseNumericMethodOptions(decimalPlaces, optArgs...)
	if err != nil {
		return "", err
	}
	res, err := powerMethodAitken(A, x0, tol, maxIter)
	if err != nil {
		return "", err
	}
	return formatEigenResultString(res, decimalPlaces), nil
}

func SymmetricPowerMethodAitkenString(matrixRaw, vectorRaw string, decimalPlaces int, optArgs ...string) (string, error) {
	A, err := parseNumericMatrixLiteral(matrixRaw)
	if err != nil {
		return "", err
	}
	x0, err := parseNumericVectorLiteral(vectorRaw)
	if err != nil {
		return "", err
	}
	if !isSymmetricNumericMatrix(A, 1e-12) {
		return "", fmt.Errorf("symmetric_power_method_aitken requires a symmetric matrix")
	}
	tol, maxIter, err := parseNumericMethodOptions(decimalPlaces, optArgs...)
	if err != nil {
		return "", err
	}
	res, err := symmetricPowerMethodAitken(A, x0, tol, maxIter)
	if err != nil {
		return "", err
	}
	return formatEigenResultString(res, decimalPlaces), nil
}

func parseNumericMethodOptions(decimalPlaces int, optArgs ...string) (float64, int, error) {
	if decimalPlaces < 1 {
		decimalPlaces = 10
	}
	defaultTol := math.Pow(10, -float64(minInt(decimalPlaces, 12)))
	defaultMaxIter := 100
	if len(optArgs) == 0 {
		return defaultTol, defaultMaxIter, nil
	}
	if len(optArgs) > 2 {
		return 0, 0, fmt.Errorf("too many optional arguments")
	}
	tol, err := parseStandalonePositiveFloat(optArgs[0])
	if err != nil {
		return 0, 0, fmt.Errorf("invalid tolerance: %w", err)
	}
	maxIter := defaultMaxIter
	if len(optArgs) == 2 {
		maxIter, err = parseStandalonePositiveInt(optArgs[1])
		if err != nil {
			return 0, 0, fmt.Errorf("invalid max iteration count: %w", err)
		}
	}
	return tol, maxIter, nil
}

func parseNumericMatrixLiteral(raw string) ([][]float64, error) {
	rows, err := parseNumericRectMatrixLiteral(raw)
	if err != nil {
		return nil, err
	}
	if len(rows) != len(rows[0]) {
		return nil, fmt.Errorf("matrix must be square")
	}
	return rows, nil
}

func parseNumericRectMatrixLiteral(raw string) ([][]float64, error) {
	raw = strings.TrimSpace(raw)
	if !strings.HasPrefix(raw, "[") || !strings.HasSuffix(raw, "]") {
		return nil, fmt.Errorf("matrix must use [[...], [...]] syntax")
	}
	inner := strings.TrimSpace(raw[1 : len(raw)-1])
	if inner == "" {
		return nil, fmt.Errorf("matrix must not be empty")
	}
	rowSpecs, err := splitNumericBracketArgs(inner)
	if err != nil {
		return nil, err
	}
	rows := make([][]float64, 0, len(rowSpecs))
	cols := -1
	for _, rowSpec := range rowSpecs {
		rowSpec = strings.TrimSpace(rowSpec)
		if !strings.HasPrefix(rowSpec, "[") || !strings.HasSuffix(rowSpec, "]") {
			return nil, fmt.Errorf("matrix rows must use [...] syntax")
		}
		entrySpecs, err := splitNumericBracketArgs(strings.TrimSpace(rowSpec[1 : len(rowSpec)-1]))
		if err != nil {
			return nil, err
		}
		if len(entrySpecs) == 0 {
			return nil, fmt.Errorf("matrix rows must not be empty")
		}
		if cols < 0 {
			cols = len(entrySpecs)
		} else if len(entrySpecs) != cols {
			return nil, fmt.Errorf("matrix rows must all have the same length")
		}
		row := make([]float64, len(entrySpecs))
		for i, entry := range entrySpecs {
			val, err := parseStandaloneRealFloat(strings.TrimSpace(entry))
			if err != nil {
				return nil, fmt.Errorf("matrix entry %d: %w", i+1, err)
			}
			row[i] = val
		}
		rows = append(rows, row)
	}
	return rows, nil
}

func parseNumericVectorLiteral(raw string) ([]float64, error) {
	raw = strings.TrimSpace(raw)
	if !strings.HasPrefix(raw, "[") || !strings.HasSuffix(raw, "]") {
		return nil, fmt.Errorf("vector must use [...] syntax")
	}
	inner := strings.TrimSpace(raw[1 : len(raw)-1])
	if inner == "" {
		return nil, fmt.Errorf("vector must not be empty")
	}
	parts, err := splitNumericBracketArgs(inner)
	if err != nil {
		return nil, err
	}
	vec := make([]float64, len(parts))
	for i, part := range parts {
		val, err := parseStandaloneRealFloat(strings.TrimSpace(part))
		if err != nil {
			return nil, fmt.Errorf("vector entry %d: %w", i+1, err)
		}
		vec[i] = val
	}
	return vec, nil
}

func splitNumericBracketArgs(s string) ([]string, error) {
	s = strings.TrimSpace(s)
	if s == "" {
		return nil, nil
	}
	parts := make([]string, 0, 4)
	start := 0
	depthParen := 0
	depthBrace := 0
	depthBracket := 0
	for i := 0; i < len(s); i++ {
		switch s[i] {
		case '(':
			depthParen++
		case ')':
			depthParen--
			if depthParen < 0 {
				return nil, fmt.Errorf("unbalanced parentheses")
			}
		case '{':
			depthBrace++
		case '}':
			depthBrace--
			if depthBrace < 0 {
				return nil, fmt.Errorf("unbalanced braces")
			}
		case '[':
			depthBracket++
		case ']':
			depthBracket--
			if depthBracket < 0 {
				return nil, fmt.Errorf("unbalanced brackets")
			}
		case ',':
			if depthParen == 0 && depthBrace == 0 && depthBracket == 0 {
				part := strings.TrimSpace(s[start:i])
				if part == "" {
					return nil, fmt.Errorf("empty list entry")
				}
				parts = append(parts, part)
				start = i + 1
			}
		}
	}
	if depthParen != 0 || depthBrace != 0 || depthBracket != 0 {
		return nil, fmt.Errorf("unbalanced grouping")
	}
	part := strings.TrimSpace(s[start:])
	if part == "" {
		return nil, fmt.Errorf("empty list entry")
	}
	parts = append(parts, part)
	return parts, nil
}

func parseStandaloneRealFloat(raw string) (float64, error) {
	raw = strings.TrimSpace(raw)
	if raw == "" {
		return 0, fmt.Errorf("empty numeric expression")
	}
	if v, err := strconv.ParseFloat(raw, 64); err == nil {
		if math.IsNaN(v) || math.IsInf(v, 0) {
			return 0, fmt.Errorf("numeric value is not finite")
		}
		return v, nil
	}
	parsed, err := parseStandaloneExpr(raw)
	if err != nil {
		return 0, err
	}
	parsed = normalizeStandaloneExpr(parsed, "x")
	cc, err := evalStandaloneComplexConstExpr(parsed)
	if err != nil {
		return 0, err
	}
	if sign, err := realExprSign(cc.Im); err != nil || sign != 0 {
		return 0, fmt.Errorf("expected a real numeric expression")
	}
	prec := decimalPrecisionBits(50)
	eps := epsilonForDecimalPlaces(30, prec)
	val, err := evalNumericExpr(cc.Re, prec, eps)
	if err != nil {
		return 0, err
	}
	out, _ := val.Float64()
	if math.IsNaN(out) || math.IsInf(out, 0) {
		return 0, fmt.Errorf("numeric value is not finite")
	}
	return out, nil
}

func parseStandalonePositiveFloat(raw string) (float64, error) {
	v, err := parseStandaloneRealFloat(raw)
	if err != nil {
		return 0, err
	}
	if !(v > 0) {
		return 0, fmt.Errorf("must be > 0")
	}
	return v, nil
}

func parseStandalonePositiveInt(raw string) (int, error) {
	raw = strings.TrimSpace(raw)
	parsed, err := parseStandaloneExpr(raw)
	if err != nil {
		return 0, err
	}
	parsed = normalizeStandaloneExpr(parsed, "x")
	rat, ok := evalNumericRat(parsed)
	if !ok || rat == nil || !rat.IsInt() {
		return 0, fmt.Errorf("must be an integer")
	}
	if rat.Sign() <= 0 {
		return 0, fmt.Errorf("must be > 0")
	}
	if !rat.Num().IsInt64() {
		return 0, fmt.Errorf("integer is too large")
	}
	return int(rat.Num().Int64()), nil
}

func powerMethod(A [][]float64, x []float64, tol float64, maxIter int) (*numericEigenResult, error) {
	if err := validateNumericMatrixVector(A, x); err != nil {
		return nil, err
	}
	p := firstInfNormIndex(x)
	if almostZero(x[p]) {
		return nil, fmt.Errorf("initial vector must be nonzero")
	}
	x = scaleVector(x, 1/x[p])
	for k := 1; k <= maxIter; k++ {
		y := matVecMul(A, x)
		mu := y[p]
		pNext := firstInfNormIndex(y)
		if almostZero(y[pNext]) {
			return nil, fmt.Errorf("matrix appears to have eigenvalue 0 for this start vector; choose a new initial vector")
		}
		xNext := scaleVector(y, 1/y[pNext])
		err := infNormDiff(x, xNext)
		x = xNext
		p = pNext
		if err < tol {
			return &numericEigenResult{Eigenvalue: mu, Eigenvector: x, Iterations: k}, nil
		}
	}
	return nil, fmt.Errorf("maximum number of iterations exceeded")
}

func symmetricPowerMethod(A [][]float64, x []float64, tol float64, maxIter int) (*numericEigenResult, error) {
	if err := validateNumericMatrixVector(A, x); err != nil {
		return nil, err
	}
	norm := l2Norm(x)
	if almostZero(norm) {
		return nil, fmt.Errorf("initial vector must be nonzero")
	}
	x = scaleVector(x, 1/norm)
	for k := 1; k <= maxIter; k++ {
		y := matVecMul(A, x)
		mu := dot(x, y)
		yNorm := l2Norm(y)
		if almostZero(yNorm) {
			return nil, fmt.Errorf("matrix appears to have eigenvalue 0 for this start vector; choose a new initial vector")
		}
		xNext := scaleVector(y, 1/yNorm)
		err := l2NormDiff(x, xNext)
		x = xNext
		if err < tol {
			return &numericEigenResult{Eigenvalue: mu, Eigenvector: x, Iterations: k}, nil
		}
	}
	return nil, fmt.Errorf("maximum number of iterations exceeded")
}

func inversePowerMethod(A [][]float64, x []float64, tol float64, maxIter int) (*numericEigenResult, error) {
	if err := validateNumericMatrixVector(A, x); err != nil {
		return nil, err
	}
	den := dot(x, x)
	if almostZero(den) {
		return nil, fmt.Errorf("initial vector must be nonzero")
	}
	q := dot(x, matVecMul(A, x)) / den
	p := firstInfNormIndex(x)
	if almostZero(x[p]) {
		return nil, fmt.Errorf("initial vector must be nonzero")
	}
	x = scaleVector(x, 1/x[p])
	shifted := shiftMatrix(A, q)
	for k := 1; k <= maxIter; k++ {
		y, err := solveLinearSystemFloat(shifted, x)
		if err != nil {
			return nil, fmt.Errorf("inverse power method: shift q = %s is effectively an eigenvalue or produced a singular system", formatEigenFloat(q, 12))
		}
		muComp := y[p]
		pNext := firstInfNormIndex(y)
		if almostZero(y[pNext]) || almostZero(muComp) {
			return nil, fmt.Errorf("inverse power method encountered a zero pivot component; choose a new initial vector")
		}
		xNext := scaleVector(y, 1/y[pNext])
		diff := infNormDiff(x, xNext)
		x = xNext
		p = pNext
		if diff < tol {
			return &numericEigenResult{Eigenvalue: (1 / muComp) + q, Eigenvector: x, Iterations: k}, nil
		}
	}
	return nil, fmt.Errorf("maximum number of iterations exceeded")
}

func powerMethodAitken(A [][]float64, x []float64, tol float64, maxIter int) (*numericEigenResult, error) {
	if err := validateNumericMatrixVector(A, x); err != nil {
		return nil, err
	}
	p := firstInfNormIndex(x)
	if almostZero(x[p]) {
		return nil, fmt.Errorf("initial vector must be nonzero")
	}
	x = scaleVector(x, 1/x[p])
	mu0 := 0.0
	mu1 := 0.0
	for k := 1; k <= maxIter; k++ {
		y := matVecMul(A, x)
		mu := y[p]
		pNext := firstInfNormIndex(y)
		if almostZero(y[pNext]) {
			return nil, fmt.Errorf("matrix appears to have eigenvalue 0 for this start vector; choose a new initial vector")
		}
		xNext := scaleVector(y, 1/y[pNext])
		diff := infNormDiff(x, xNext)
		x = xNext
		p = pNext
		var accelerated *float64
		if hat, ok := aitkenDeltaSquared(mu0, mu1, mu); ok {
			hatCopy := hat
			accelerated = &hatCopy
		}
		if diff < tol && k >= 4 && accelerated != nil {
			return &numericEigenResult{Eigenvalue: mu, AcceleratedEigenvalue: accelerated, Eigenvector: x, Iterations: k}, nil
		}
		mu0 = mu1
		mu1 = mu
	}
	return nil, fmt.Errorf("maximum number of iterations exceeded")
}

func symmetricPowerMethodAitken(A [][]float64, x []float64, tol float64, maxIter int) (*numericEigenResult, error) {
	if err := validateNumericMatrixVector(A, x); err != nil {
		return nil, err
	}
	norm := l2Norm(x)
	if almostZero(norm) {
		return nil, fmt.Errorf("initial vector must be nonzero")
	}
	x = scaleVector(x, 1/norm)
	mu0 := 0.0
	mu1 := 0.0
	for k := 1; k <= maxIter; k++ {
		y := matVecMul(A, x)
		mu := dot(x, y)
		yNorm := l2Norm(y)
		if almostZero(yNorm) {
			return nil, fmt.Errorf("matrix appears to have eigenvalue 0 for this start vector; choose a new initial vector")
		}
		xNext := scaleVector(y, 1/yNorm)
		diff := l2NormDiff(x, xNext)
		x = xNext
		var accelerated *float64
		if hat, ok := aitkenDeltaSquared(mu0, mu1, mu); ok {
			hatCopy := hat
			accelerated = &hatCopy
		}
		if diff < tol && k >= 4 && accelerated != nil {
			return &numericEigenResult{Eigenvalue: mu, AcceleratedEigenvalue: accelerated, Eigenvector: x, Iterations: k}, nil
		}
		mu0 = mu1
		mu1 = mu
	}
	return nil, fmt.Errorf("maximum number of iterations exceeded")
}

func aitkenDeltaSquared(mu0, mu1, mu float64) (float64, bool) {
	denom := mu - 2*mu1 + mu0
	if almostZero(denom) {
		return 0, false
	}
	return mu0 - ((mu1-mu0)*(mu1-mu0))/denom, true
}

func validateNumericMatrixVector(A [][]float64, x []float64) error {
	if len(A) == 0 {
		return fmt.Errorf("matrix must not be empty")
	}
	n := len(A)
	for i := range A {
		if len(A[i]) != n {
			return fmt.Errorf("matrix must be square")
		}
	}
	if len(x) != n {
		return fmt.Errorf("vector length must equal matrix dimension")
	}
	if infNorm(x) == 0 {
		return fmt.Errorf("initial vector must be nonzero")
	}
	return nil
}

func isSymmetricNumericMatrix(A [][]float64, tol float64) bool {
	for i := range A {
		for j := i + 1; j < len(A[i]); j++ {
			if math.Abs(A[i][j]-A[j][i]) > tol {
				return false
			}
		}
	}
	return true
}

func matVecMul(A [][]float64, x []float64) []float64 {
	y := make([]float64, len(A))
	for i := range A {
		sum := 0.0
		for j := range A[i] {
			sum += A[i][j] * x[j]
		}
		y[i] = sum
	}
	return y
}

func shiftMatrix(A [][]float64, q float64) [][]float64 {
	out := make([][]float64, len(A))
	for i := range A {
		out[i] = make([]float64, len(A[i]))
		copy(out[i], A[i])
		out[i][i] -= q
	}
	return out
}

func solveLinearSystemFloat(A [][]float64, b []float64) ([]float64, error) {
	n := len(A)
	aug := make([][]float64, n)
	for i := 0; i < n; i++ {
		aug[i] = make([]float64, n+1)
		copy(aug[i], A[i])
		aug[i][n] = b[i]
	}
	for col := 0; col < n; col++ {
		pivot := col
		maxAbs := math.Abs(aug[col][col])
		for row := col + 1; row < n; row++ {
			if v := math.Abs(aug[row][col]); v > maxAbs {
				maxAbs = v
				pivot = row
			}
		}
		if maxAbs <= 1e-14 {
			return nil, fmt.Errorf("singular matrix")
		}
		if pivot != col {
			aug[col], aug[pivot] = aug[pivot], aug[col]
		}
		for row := col + 1; row < n; row++ {
			factor := aug[row][col] / aug[col][col]
			if factor == 0 {
				continue
			}
			for j := col; j <= n; j++ {
				aug[row][j] -= factor * aug[col][j]
			}
		}
	}
	x := make([]float64, n)
	for i := n - 1; i >= 0; i-- {
		sum := aug[i][n]
		for j := i + 1; j < n; j++ {
			sum -= aug[i][j] * x[j]
		}
		if math.Abs(aug[i][i]) <= 1e-14 {
			return nil, fmt.Errorf("singular matrix")
		}
		x[i] = sum / aug[i][i]
	}
	return x, nil
}

func dot(a, b []float64) float64 {
	sum := 0.0
	for i := range a {
		sum += a[i] * b[i]
	}
	return sum
}

func infNorm(v []float64) float64 {
	max := 0.0
	for _, x := range v {
		if ax := math.Abs(x); ax > max {
			max = ax
		}
	}
	return max
}

func l2Norm(v []float64) float64 {
	return math.Sqrt(dot(v, v))
}

func firstInfNormIndex(v []float64) int {
	idx := 0
	max := math.Abs(v[0])
	for i := 1; i < len(v); i++ {
		if ax := math.Abs(v[i]); ax > max {
			max = ax
			idx = i
		}
	}
	return idx
}

func scaleVector(v []float64, s float64) []float64 {
	out := make([]float64, len(v))
	for i := range v {
		out[i] = v[i] * s
	}
	return out
}

func infNormDiff(a, b []float64) float64 {
	max := 0.0
	for i := range a {
		if d := math.Abs(a[i] - b[i]); d > max {
			max = d
		}
	}
	return max
}

func l2NormDiff(a, b []float64) float64 {
	sum := 0.0
	for i := range a {
		d := a[i] - b[i]
		sum += d * d
	}
	return math.Sqrt(sum)
}

func formatEigenResultString(res *numericEigenResult, decimalPlaces int) string {
	parts := make([]string, len(res.Eigenvector))
	for i, v := range res.Eigenvector {
		parts[i] = formatEigenFloat(v, decimalPlaces)
	}
	if res.AcceleratedEigenvalue != nil {
		return fmt.Sprintf("{mu = %s, mu_hat = %s, x = [%s], iterations = %d}",
			formatEigenFloat(res.Eigenvalue, decimalPlaces),
			formatEigenFloat(*res.AcceleratedEigenvalue, decimalPlaces),
			strings.Join(parts, ", "),
			res.Iterations)
	}
	return fmt.Sprintf("{mu = %s, x = [%s], iterations = %d}", formatEigenFloat(res.Eigenvalue, decimalPlaces), strings.Join(parts, ", "), res.Iterations)
}

func formatEigenFloat(v float64, decimalPlaces int) string {
	if decimalPlaces < 1 {
		decimalPlaces = 10
	}
	// The current numerical linear algebra layer is implemented in float64,
	// so printing more than ~15 decimal places would imply unsupported precision.
	decimalPlaces = minInt(decimalPlaces, 15)
	threshold := math.Pow(10, -float64(minInt(decimalPlaces, 12)))
	if math.Abs(v) < threshold {
		v = 0
	}
	bf := new(big.Float).SetFloat64(v)
	s := formatFloatDecimal(bf, decimalPlaces)
	if strings.Contains(s, ".") {
		s = strings.TrimRight(s, "0")
		s = strings.TrimRight(s, ".")
	}
	if s == "" || s == "-0" {
		return "0"
	}
	return s
}

func minInt(a, b int) int {
	if a < b {
		return a
	}
	return b
}

func almostZero(v float64) bool {
	return math.Abs(v) <= 1e-14
}

type numericSpectrumResult struct {
	Eigenvalues []float64
	Iterations  int
}

type numericSVDResult struct {
	SingularValues []float64
	U              [][]float64
	S              [][]float64
	Vt             [][]float64
}

func HouseholderTridiagonalString(matrixRaw string, decimalPlaces int) (string, error) {
	A, err := parseNumericMatrixLiteral(matrixRaw)
	if err != nil {
		return "", err
	}
	if !isSymmetricNumericMatrix(A, 1e-12) {
		return "", fmt.Errorf("householder_tridiagonal requires a symmetric matrix")
	}
	T, err := householderTridiagonalSymmetric(A)
	if err != nil {
		return "", err
	}
	return formatNumericMatrixString(T, decimalPlaces), nil
}

func QREigenvaluesString(matrixRaw string, decimalPlaces int, optArgs ...string) (string, error) {
	A, err := parseNumericMatrixLiteral(matrixRaw)
	if err != nil {
		return "", err
	}
	if !isSymmetricNumericMatrix(A, 1e-12) {
		return "", fmt.Errorf("qr_eigenvalues requires a symmetric matrix")
	}
	tol, maxIter, err := parseNumericMethodOptions(decimalPlaces, optArgs...)
	if err != nil {
		return "", err
	}
	res, err := qrEigenvaluesSymmetric(A, tol, maxIter)
	if err != nil {
		return "", err
	}
	return formatSpectrumResultString(res, decimalPlaces), nil
}

func SVDString(matrixRaw string, decimalPlaces int, optArgs ...string) (string, error) {
	A, err := parseNumericRectMatrixLiteral(matrixRaw)
	if err != nil {
		return "", err
	}
	tol, maxIter, err := parseNumericMethodOptions(decimalPlaces, optArgs...)
	if err != nil {
		return "", err
	}
	res, err := singularValueDecomposition(A, tol, maxIter)
	if err != nil {
		return "", err
	}
	return formatSVDResultString(res, decimalPlaces), nil
}

func householderTridiagonalSymmetric(A [][]float64) ([][]float64, error) {
	if len(A) == 0 {
		return nil, fmt.Errorf("matrix must not be empty")
	}
	if !isSymmetricNumericMatrix(A, 1e-12) {
		return nil, fmt.Errorf("matrix must be symmetric")
	}
	n := len(A)
	out := cloneNumericMatrix(A)
	if n <= 2 {
		return out, nil
	}
	v := make([]float64, n+1)
	u := make([]float64, n+1)
	z := make([]float64, n+1)
	for k := 1; k <= n-2; k++ {
		q := 0.0
		for j := k + 1; j <= n; j++ {
			val := out[j-1][k-1]
			q += val * val
		}
		if almostZero(q) {
			for j := k + 2; j <= n; j++ {
				out[k-1][j-1] = 0
				out[j-1][k-1] = 0
			}
			continue
		}
		alpha := -math.Sqrt(q)
		if !almostZero(out[k][k-1]) {
			alpha = -math.Sqrt(q) * out[k][k-1] / math.Abs(out[k][k-1])
		}
		rsq := alpha*alpha - alpha*out[k][k-1]
		if almostZero(rsq) {
			continue
		}
		for j := range v {
			v[j] = 0
			u[j] = 0
			z[j] = 0
		}
		v[k+1] = out[k][k-1] - alpha
		for j := k + 2; j <= n; j++ {
			v[j] = out[j-1][k-1]
		}
		for j := k; j <= n; j++ {
			sum := 0.0
			for i := k + 1; i <= n; i++ {
				sum += out[j-1][i-1] * v[i]
			}
			u[j] = sum / rsq
		}
		prod := 0.0
		for i := k + 1; i <= n; i++ {
			prod += v[i] * u[i]
		}
		for j := k; j <= n; j++ {
			z[j] = u[j] - (prod/(2*rsq))*v[j]
		}
		for l := k + 1; l <= n-1; l++ {
			for j := l + 1; j <= n; j++ {
				val := out[j-1][l-1] - v[l]*z[j] - v[j]*z[l]
				out[j-1][l-1] = val
				out[l-1][j-1] = val
			}
			out[l-1][l-1] = out[l-1][l-1] - 2*v[l]*z[l]
		}
		out[n-1][n-1] = out[n-1][n-1] - 2*v[n]*z[n]
		for j := k + 2; j <= n; j++ {
			out[k-1][j-1] = 0
			out[j-1][k-1] = 0
		}
		out[k][k-1] = out[k][k-1] - v[k+1]*z[k]
		out[k-1][k] = out[k][k-1]
	}
	zeroTinyNumericEntries(out, 1e-12)
	return out, nil
}

func qrEigenvaluesSymmetric(A [][]float64, tol float64, maxIter int) (*numericSpectrumResult, error) {
	if len(A) == 0 {
		return nil, fmt.Errorf("matrix must not be empty")
	}
	if !isSymmetricNumericMatrix(A, 1e-12) {
		return nil, fmt.Errorf("matrix must be symmetric")
	}
	T, err := householderTridiagonalSymmetric(A)
	if err != nil {
		return nil, err
	}
	a, b := numericTridiagonalEntries(T)
	eigs, iterations, err := qrEigenvaluesTridiagonal(a, b, len(T), 0, tol, maxIter)
	if err != nil {
		return nil, err
	}
	sort.Slice(eigs, func(i, j int) bool { return eigs[i] > eigs[j] })
	return &numericSpectrumResult{Eigenvalues: eigs, Iterations: iterations}, nil
}

func qrEigenvaluesTridiagonal(a, b []float64, n int, shift float64, tol float64, maxIter int) ([]float64, int, error) {
	if n == 0 {
		return nil, 0, nil
	}
	eigs := make([]float64, 0, n)
	totalIterations := 0
	for {
		if n == 0 {
			return eigs, totalIterations, nil
		}
		if n == 1 {
			eigs = append(eigs, a[1]+shift)
			return eigs, totalIterations, nil
		}
		if math.Abs(b[n]) <= tol {
			eigs = append(eigs, a[n]+shift)
			n--
			continue
		}
		if math.Abs(b[2]) <= tol {
			eigs = append(eigs, a[1]+shift)
			for j := 1; j <= n-1; j++ {
				a[j] = a[j+1]
			}
			for j := 2; j <= n-1; j++ {
				b[j] = b[j+1]
			}
			n--
			continue
		}
		split := 0
		for j := 3; j <= n-1; j++ {
			if math.Abs(b[j]) <= tol {
				split = j
				break
			}
		}
		if split != 0 {
			topA := make([]float64, split)
			topB := make([]float64, split)
			for j := 1; j <= split-1; j++ {
				topA[j] = a[j]
			}
			for j := 2; j <= split-1; j++ {
				topB[j] = b[j]
			}
			botN := n - split + 1
			botA := make([]float64, botN+1)
			botB := make([]float64, botN+1)
			for j := 1; j <= botN; j++ {
				botA[j] = a[split+j-1]
			}
			for j := 2; j <= botN; j++ {
				botB[j] = b[split+j-1]
			}
			topVals, topIter, err := qrEigenvaluesTridiagonal(topA, topB, split-1, shift, tol, maxIter)
			if err != nil {
				return nil, totalIterations + topIter, err
			}
			botVals, botIter, err := qrEigenvaluesTridiagonal(botA, botB, botN, shift, tol, maxIter)
			if err != nil {
				return nil, totalIterations + topIter + botIter, err
			}
			eigs = append(eigs, topVals...)
			eigs = append(eigs, botVals...)
			return eigs, totalIterations + topIter + botIter, nil
		}
		if totalIterations >= maxIter {
			return nil, totalIterations, fmt.Errorf("maximum number of iterations exceeded")
		}
		bcoef := -(a[n-1] + a[n])
		ccoef := a[n]*a[n-1] - b[n]*b[n]
		disc := bcoef*bcoef - 4*ccoef
		if disc < 0 && disc > -1e-12 {
			disc = 0
		}
		if disc < 0 {
			return nil, totalIterations, fmt.Errorf("qr_eigenvalues encountered a non-real shift discriminant")
		}
		d := math.Sqrt(disc)
		var mu1, mu2 float64
		if bcoef > 0 {
			mu1 = -2 * ccoef / (bcoef + d)
			mu2 = -(bcoef + d) / 2
		} else {
			mu1 = (d - bcoef) / 2
			mu2 = 2 * ccoef / (d - bcoef)
		}
		if n == 2 {
			eigs = append(eigs, mu1+shift, mu2+shift)
			return eigs, totalIterations, nil
		}
		sigma := mu1
		if math.Abs(mu2-a[n]) < math.Abs(mu1-a[n]) {
			sigma = mu2
		}
		shift += sigma
		dj := make([]float64, n+1)
		x := make([]float64, n+1)
		y := make([]float64, n+1)
		z := make([]float64, n+1)
		cj := make([]float64, n+1)
		sj := make([]float64, n+1)
		q := make([]float64, n+1)
		for j := 1; j <= n; j++ {
			dj[j] = a[j] - sigma
		}
		x[1] = dj[1]
		y[1] = b[2]
		for j := 2; j <= n; j++ {
			z[j-1] = math.Hypot(x[j-1], b[j])
			if almostZero(z[j-1]) {
				cj[j] = 1
				sj[j] = 0
			} else {
				cj[j] = x[j-1] / z[j-1]
				sj[j] = b[j] / z[j-1]
			}
			q[j-1] = cj[j]*y[j-1] + sj[j]*dj[j]
			x[j] = -sj[j]*y[j-1] + cj[j]*dj[j]
			if j != n {
				y[j] = cj[j] * b[j+1]
			}
		}
		z[n] = x[n]
		nextA := make([]float64, n+1)
		nextB := make([]float64, n+1)
		nextA[1] = sj[2]*q[1] + cj[2]*z[1]
		nextB[2] = sj[2] * z[2]
		for j := 2; j <= n-1; j++ {
			nextA[j] = sj[j+1]*q[j] + cj[j]*cj[j+1]*z[j]
			nextB[j+1] = sj[j+1] * z[j+1]
		}
		nextA[n] = cj[n] * z[n]
		a = nextA
		b = nextB
		totalIterations++
	}
}

func singularValueDecomposition(A [][]float64, tol float64, maxSweeps int) (*numericSVDResult, error) {
	if len(A) == 0 || len(A[0]) == 0 {
		return nil, fmt.Errorf("matrix must not be empty")
	}
	m := len(A)
	n := len(A[0])
	AtA := numericMatrixMul(numericTranspose(A), A)
	valsV, V, err := symmetricJacobiEigenDecomposition(AtA, tol, maxSweeps)
	if err != nil {
		return nil, err
	}
	orderEigenpairsDescending(valsV, V)
	singularValues := make([]float64, n)
	for i := 0; i < n; i++ {
		val := valsV[i]
		if val < 0 && math.Abs(val) <= tol {
			val = 0
		}
		if val < 0 {
			return nil, fmt.Errorf("svd encountered a negative eigenvalue in A^t A")
		}
		singularValues[i] = math.Sqrt(val)
	}
	U := make([][]float64, m)
	for i := range U {
		U[i] = make([]float64, m)
	}
	rank := 0
	for i := 0; i < n; i++ {
		if singularValues[i] <= tol {
			continue
		}
		vCol := numericMatrixColumn(V, i)
		uCol := matVecMul(A, vCol)
		uNorm := l2Norm(uCol)
		if almostZero(uNorm) {
			continue
		}
		uCol = scaleVector(uCol, 1/uNorm)
		setNumericMatrixColumn(U, rank, uCol)
		rank++
	}
	if err := completeOrthonormalColumns(U, rank, tol); err != nil {
		return nil, err
	}
	S := make([][]float64, m)
	for i := range S {
		S[i] = make([]float64, n)
	}
	for i := 0; i < m && i < n; i++ {
		S[i][i] = singularValues[i]
	}
	return &numericSVDResult{
		SingularValues: singularValues,
		U:              U,
		S:              S,
		Vt:             numericTranspose(V),
	}, nil
}

func symmetricJacobiEigenDecomposition(A [][]float64, tol float64, maxSweeps int) ([]float64, [][]float64, error) {
	if len(A) == 0 {
		return nil, nil, fmt.Errorf("matrix must not be empty")
	}
	if !isSymmetricNumericMatrix(A, 1e-12) {
		return nil, nil, fmt.Errorf("matrix must be symmetric")
	}
	n := len(A)
	M := cloneNumericMatrix(A)
	V := identityNumericMatrix(n)
	for sweep := 0; sweep < maxSweeps; sweep++ {
		p, q, off := largestOffDiagonalEntry(M)
		if off <= tol {
			vals := make([]float64, n)
			for i := 0; i < n; i++ {
				vals[i] = M[i][i]
			}
			zeroTinyNumericEntries(V, 1e-12)
			return vals, V, nil
		}
		if almostZero(M[p][q]) {
			continue
		}
		tau := (M[q][q] - M[p][p]) / (2 * M[p][q])
		t := 1 / (math.Abs(tau) + math.Sqrt(1+tau*tau))
		if tau < 0 {
			t = -t
		}
		c := 1 / math.Sqrt(1+t*t)
		s := t * c
		app := M[p][p]
		aqq := M[q][q]
		apq := M[p][q]
		M[p][p] = app - t*apq
		M[q][q] = aqq + t*apq
		M[p][q] = 0
		M[q][p] = 0
		for r := 0; r < n; r++ {
			if r == p || r == q {
				continue
			}
			arp := M[r][p]
			arq := M[r][q]
			M[r][p] = c*arp - s*arq
			M[p][r] = M[r][p]
			M[r][q] = s*arp + c*arq
			M[q][r] = M[r][q]
		}
		for r := 0; r < n; r++ {
			vrp := V[r][p]
			vrq := V[r][q]
			V[r][p] = c*vrp - s*vrq
			V[r][q] = s*vrp + c*vrq
		}
	}
	return nil, nil, fmt.Errorf("maximum number of iterations exceeded")
}

func largestOffDiagonalEntry(A [][]float64) (int, int, float64) {
	p, q := 0, 1
	maxVal := 0.0
	for i := 0; i < len(A); i++ {
		for j := i + 1; j < len(A[i]); j++ {
			if v := math.Abs(A[i][j]); v > maxVal {
				maxVal = v
				p, q = i, j
			}
		}
	}
	return p, q, maxVal
}

func orderEigenpairsDescending(vals []float64, vecs [][]float64) {
	order := make([]int, len(vals))
	for i := range order {
		order[i] = i
	}
	sort.Slice(order, func(i, j int) bool { return vals[order[i]] > vals[order[j]] })
	valCopy := append([]float64(nil), vals...)
	vecCopy := cloneNumericMatrix(vecs)
	for newIdx, oldIdx := range order {
		vals[newIdx] = valCopy[oldIdx]
		for row := range vecs {
			vecs[row][newIdx] = vecCopy[row][oldIdx]
		}
	}
}

func numericTridiagonalEntries(A [][]float64) ([]float64, []float64) {
	n := len(A)
	a := make([]float64, n+1)
	b := make([]float64, n+1)
	for i := 1; i <= n; i++ {
		a[i] = A[i-1][i-1]
		if i >= 2 {
			b[i] = A[i-1][i-2]
		}
	}
	return a, b
}

func cloneNumericMatrix(A [][]float64) [][]float64 {
	out := make([][]float64, len(A))
	for i := range A {
		out[i] = make([]float64, len(A[i]))
		copy(out[i], A[i])
	}
	return out
}

func identityNumericMatrix(n int) [][]float64 {
	I := make([][]float64, n)
	for i := range I {
		I[i] = make([]float64, n)
		I[i][i] = 1
	}
	return I
}

func zeroTinyNumericEntries(A [][]float64, tol float64) {
	for i := range A {
		for j := range A[i] {
			if math.Abs(A[i][j]) <= tol {
				A[i][j] = 0
			}
		}
	}
}

func numericTranspose(A [][]float64) [][]float64 {
	m := len(A)
	n := len(A[0])
	out := make([][]float64, n)
	for j := 0; j < n; j++ {
		out[j] = make([]float64, m)
		for i := 0; i < m; i++ {
			out[j][i] = A[i][j]
		}
	}
	return out
}

func numericMatrixMul(A, B [][]float64) [][]float64 {
	m := len(A)
	p := len(B[0])
	kdim := len(B)
	out := make([][]float64, m)
	for i := 0; i < m; i++ {
		out[i] = make([]float64, p)
		for j := 0; j < p; j++ {
			sum := 0.0
			for k := 0; k < kdim; k++ {
				sum += A[i][k] * B[k][j]
			}
			out[i][j] = sum
		}
	}
	return out
}

func numericMatrixColumn(A [][]float64, col int) []float64 {
	out := make([]float64, len(A))
	for i := range A {
		out[i] = A[i][col]
	}
	return out
}

func setNumericMatrixColumn(A [][]float64, col int, v []float64) {
	for i := range A {
		A[i][col] = v[i]
	}
}

func completeOrthonormalColumns(U [][]float64, used int, tol float64) error {
	m := len(U)
	col := used
	for basis := 0; basis < m && col < m; basis++ {
		v := make([]float64, m)
		v[basis] = 1
		for j := 0; j < col; j++ {
			uCol := numericMatrixColumn(U, j)
			proj := dot(v, uCol)
			for i := 0; i < m; i++ {
				v[i] -= proj * uCol[i]
			}
		}
		norm := l2Norm(v)
		if norm <= tol {
			continue
		}
		for i := range v {
			v[i] /= norm
		}
		setNumericMatrixColumn(U, col, v)
		col++
	}
	if col != m {
		return fmt.Errorf("svd could not complete an orthonormal basis for U")
	}
	return nil
}

func formatNumericMatrixString(A [][]float64, decimalPlaces int) string {
	rows := make([]string, len(A))
	for i := range A {
		entries := make([]string, len(A[i]))
		for j := range A[i] {
			entries[j] = formatEigenFloat(A[i][j], decimalPlaces)
		}
		rows[i] = "[" + strings.Join(entries, ", ") + "]"
	}
	return "[" + strings.Join(rows, ", ") + "]"
}

func formatSpectrumResultString(res *numericSpectrumResult, decimalPlaces int) string {
	parts := make([]string, len(res.Eigenvalues))
	for i, v := range res.Eigenvalues {
		parts[i] = formatEigenFloat(v, decimalPlaces)
	}
	return fmt.Sprintf("{eigenvalues = [%s], iterations = %d}", strings.Join(parts, ", "), res.Iterations)
}

func formatSVDResultString(res *numericSVDResult, decimalPlaces int) string {
	svals := make([]string, len(res.SingularValues))
	for i, v := range res.SingularValues {
		svals[i] = formatEigenFloat(v, decimalPlaces)
	}
	return fmt.Sprintf("{singular_values = [%s], U = %s, S = %s, Vt = %s}",
		strings.Join(svals, ", "),
		formatNumericMatrixString(res.U, decimalPlaces),
		formatNumericMatrixString(res.S, decimalPlaces),
		formatNumericMatrixString(res.Vt, decimalPlaces),
	)
}
