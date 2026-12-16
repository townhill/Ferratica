package polynomial

import (
	"fmt"
	"math/big"
	"strconv"
	"strings"
)

func HochschildHomologyString(constantsRaw string, maxDegree int) (string, error) {
	if maxDegree < 0 || maxDegree > 2 {
		return "", fmt.Errorf("hochschild_homology currently supports max_degree 0, 1, or 2")
	}
	constants, err := parseRationalMatrixListLiteral(constantsRaw)
	if err != nil {
		return "", err
	}
	dim, err := validateAssociativeAlgebraConstants(constants)
	if err != nil {
		return "", err
	}
	boundaries := make([][][]*big.Rat, maxDegree+2)
	ranks := make([]int, maxDegree+2)
	for n := 1; n <= maxDegree+1; n++ {
		boundaries[n] = hochschildBoundaryMatrix(constants, n)
		ranks[n] = rationalMatrixRank(boundaries[n])
	}
	for n := 1; n <= maxDegree; n++ {
		composite := multiplyRationalMatrices(boundaries[n], boundaries[n+1])
		if !rationalMatrixIsZero(composite) {
			return "", fmt.Errorf("Hochschild boundary check failed: b_%d*b_%d = %s", n, n+1, formatRationalMatrix(composite))
		}
	}
	hhDims := make([]int, maxDegree+1)
	for n := 0; n <= maxDegree; n++ {
		chainDim := intPow(dim, n+1)
		outRank := 0
		if n >= 1 {
			outRank = ranks[n]
		}
		inRank := ranks[n+1]
		hhDims[n] = chainDim - outRank - inRank
		if hhDims[n] < 0 {
			return "", fmt.Errorf("negative HH_%d dimension from ranks", n)
		}
	}
	parts := []string{
		fmt.Sprintf("algebra_dimension = %d", dim),
		"coefficients = Q",
		"associativity = verified",
		"b_squared = verified",
		"chain_dimensions = " + formatIntList(hochschildChainDimensions(dim, maxDegree)),
		"boundary_ranks = " + formatIntList(ranks[1:]),
		"homology_dimensions = " + formatIntList(hhDims),
	}
	for n, hh := range hhDims {
		parts = append(parts, fmt.Sprintf("HH_%d_dim = %d", n, hh))
	}
	if maxDegree >= 1 {
		parts = append(parts, "b1 = "+formatRationalMatrix(boundaries[1]))
	}
	if maxDegree >= 2 {
		parts = append(parts, "b2 = "+formatRationalMatrix(boundaries[2]))
	}
	return strings.Join(parts, "; "), nil
}

func CyclicOperatorDataString(constantsRaw, degreeRaw string) (string, error) {
	degree, err := strconv.Atoi(strings.TrimSpace(degreeRaw))
	if err != nil || degree < 0 || degree > 4 {
		return "", fmt.Errorf("cyclic_operator_data degree must be an integer in [0,4]")
	}
	constants, err := parseRationalMatrixListLiteral(constantsRaw)
	if err != nil {
		return "", err
	}
	dim, err := validateAssociativeAlgebraConstants(constants)
	if err != nil {
		return "", err
	}
	t := cyclicOperatorMatrix(dim, degree)
	power := identityRationalMatrix(len(t))
	for i := 0; i < degree+1; i++ {
		power = multiplyRationalMatrices(t, power)
	}
	if !rationalMatricesEqual(power, identityRationalMatrix(len(t))) {
		return "", fmt.Errorf("cyclic operator identity t_%d^(%d)=1 failed", degree, degree+1)
	}
	return fmt.Sprintf("algebra_dimension = %d; degree = %d; chain_dimension = %d; cyclic_operator = %s; t_power_identity = verified",
		dim, degree, intPow(dim, degree+1), formatRationalMatrix(t)), nil
}

func CyclicHomologyString(constantsRaw string, maxDegree int) (string, error) {
	if maxDegree < 0 || maxDegree > 3 {
		return "", fmt.Errorf("cyclic_homology currently supports max_degree 0, 1, 2, or 3")
	}
	constants, err := parseRationalMatrixListLiteral(constantsRaw)
	if err != nil {
		return "", err
	}
	dim, err := validateAssociativeAlgebraConstants(constants)
	if err != nil {
		return "", err
	}
	unit, err := associativeAlgebraUnitVector(constants)
	if err != nil {
		return "", err
	}

	totalDifferentials := make([][][]*big.Rat, maxDegree+2)
	totalRanks := make([]int, maxDegree+2)
	for n := 0; n <= maxDegree+1; n++ {
		totalDifferentials[n] = cyclicTotalDifferentialMatrix(constants, unit, n)
		totalRanks[n] = rationalMatrixRank(totalDifferentials[n])
	}
	for n := 0; n <= maxDegree; n++ {
		composite := multiplyRationalMatrices(totalDifferentials[n], totalDifferentials[n+1])
		if !rationalMatrixIsZero(composite) {
			return "", fmt.Errorf("cyclic total differential check failed: d_%d*d_%d = %s", n, n+1, formatRationalMatrix(composite))
		}
	}
	if err := verifyConnesBicomplexIdentities(constants, unit, maxDegree+1); err != nil {
		return "", err
	}

	hcDims := make([]int, maxDegree+1)
	totalDims := make([]int, maxDegree+1)
	for n := 0; n <= maxDegree; n++ {
		totalDims[n] = cyclicTotalChainDimension(dim, n)
		hcDims[n] = totalDims[n] - totalRanks[n] - totalRanks[n+1]
		if hcDims[n] < 0 {
			return "", fmt.Errorf("negative HC_%d dimension from ranks", n)
		}
	}

	parts := []string{
		fmt.Sprintf("algebra_dimension = %d", dim),
		"coefficients = Q",
		"associativity = verified",
		"unit = " + formatRationalVector(unit),
		"Connes_B = constructed",
		"b_squared = verified",
		"B_squared = verified",
		"bB_plus_Bb = verified",
		"total_d_squared = verified",
		"total_chain_dimensions = " + formatIntList(totalDims),
		"total_differential_ranks = " + formatIntList(totalRanks[0:maxDegree+1]),
		"cyclic_homology_dimensions = " + formatIntList(hcDims),
	}
	for n, hc := range hcDims {
		parts = append(parts, fmt.Sprintf("HC_%d_dim = %d", n, hc))
	}
	for n := 0; n <= maxDegree; n++ {
		parts = append(parts, fmt.Sprintf("B_%d = %s", n, formatRationalMatrix(connesBMatrix(constants, unit, n))))
	}
	return strings.Join(parts, "; "), nil
}

func validateAssociativeAlgebraConstants(constants [][][]*big.Rat) (int, error) {
	n := len(constants)
	if n == 0 {
		return 0, fmt.Errorf("algebra structure constants must contain one matrix per output basis vector")
	}
	for k, matrix := range constants {
		if len(matrix) != n {
			return 0, fmt.Errorf("constant matrix %d has %d rows but expected %d", k, len(matrix), n)
		}
		for i := range matrix {
			if len(matrix[i]) != n {
				return 0, fmt.Errorf("constant matrix %d row %d has %d columns but expected %d", k, i, len(matrix[i]), n)
			}
		}
	}
	for i := 0; i < n; i++ {
		for j := 0; j < n; j++ {
			for k := 0; k < n; k++ {
				left := multiplyAlgebraBasisProducts(constants, i, j, k, true)
				right := multiplyAlgebraBasisProducts(constants, i, j, k, false)
				for a := 0; a < n; a++ {
					if left[a].Cmp(right[a]) != 0 {
						return 0, fmt.Errorf("associativity fails at basis triple (%d,%d,%d), coefficient %d", i, j, k, a)
					}
				}
			}
		}
	}
	return n, nil
}

func associativeAlgebraUnitVector(c [][][]*big.Rat) ([]*big.Rat, error) {
	n := len(c)
	var M [][]*big.Rat
	var rhs []*big.Rat
	addEquation := func(row []*big.Rat, value *big.Rat) {
		M = append(M, row)
		rhs = append(rhs, new(big.Rat).Set(value))
	}
	for j := 0; j < n; j++ {
		for out := 0; out < n; out++ {
			left := make([]*big.Rat, n)
			right := make([]*big.Rat, n)
			for i := 0; i < n; i++ {
				left[i] = new(big.Rat).Set(c[out][i][j])
				right[i] = new(big.Rat).Set(c[out][j][i])
			}
			target := new(big.Rat)
			if out == j {
				target.SetInt64(1)
			}
			addEquation(left, target)
			addEquation(right, target)
		}
	}
	unit, err := SolveLinearSystemBigRat(M, rhs)
	if err != nil {
		return nil, fmt.Errorf("associative algebra has no verified two-sided unit: %w", err)
	}
	for j := 0; j < n; j++ {
		left := multiplyAlgebraVectorBasis(c, unit, j, true)
		right := multiplyAlgebraVectorBasis(c, unit, j, false)
		for out := 0; out < n; out++ {
			target := new(big.Rat)
			if out == j {
				target.SetInt64(1)
			}
			if left[out].Cmp(target) != 0 || right[out].Cmp(target) != 0 {
				return nil, fmt.Errorf("computed unit failed verification on basis element %d", j)
			}
		}
	}
	return unit, nil
}

func multiplyAlgebraVectorBasis(c [][][]*big.Rat, vec []*big.Rat, basis int, leftVector bool) []*big.Rat {
	n := len(c)
	out := make([]*big.Rat, n)
	for i := range out {
		out[i] = new(big.Rat)
	}
	for i, coeff := range vec {
		if coeff == nil || coeff.Sign() == 0 {
			continue
		}
		for k := 0; k < n; k++ {
			var productCoeff *big.Rat
			if leftVector {
				productCoeff = c[k][i][basis]
			} else {
				productCoeff = c[k][basis][i]
			}
			if productCoeff.Sign() == 0 {
				continue
			}
			out[k].Add(out[k], new(big.Rat).Mul(coeff, productCoeff))
		}
	}
	return out
}

func multiplyAlgebraBasisProducts(c [][][]*big.Rat, i, j, k int, leftAssociated bool) []*big.Rat {
	n := len(c)
	out := make([]*big.Rat, n)
	for a := range out {
		out[a] = new(big.Rat)
	}
	if leftAssociated {
		for mid := 0; mid < n; mid++ {
			coeff := c[mid][i][j]
			if coeff.Sign() == 0 {
				continue
			}
			for a := 0; a < n; a++ {
				out[a].Add(out[a], new(big.Rat).Mul(coeff, c[a][mid][k]))
			}
		}
		return out
	}
	for mid := 0; mid < n; mid++ {
		coeff := c[mid][j][k]
		if coeff.Sign() == 0 {
			continue
		}
		for a := 0; a < n; a++ {
			out[a].Add(out[a], new(big.Rat).Mul(coeff, c[a][i][mid]))
		}
	}
	return out
}

func hochschildBoundaryMatrix(c [][][]*big.Rat, degree int) [][]*big.Rat {
	dim := len(c)
	rows := intPow(dim, degree)
	cols := intPow(dim, degree+1)
	M := zeroRationalMatrix(rows, cols)
	for col := 0; col < cols; col++ {
		tuple := tensorIndexToTuple(col, dim, degree+1)
		for i := 0; i < degree; i++ {
			addHochschildFace(M, col, tuple, c, i, i+1, i%2 == 1)
		}
		addHochschildCyclicFace(M, col, tuple, c, degree%2 == 1)
	}
	return M
}

func addHochschildFace(M [][]*big.Rat, col int, tuple []int, c [][][]*big.Rat, left, right int, negative bool) {
	dim := len(c)
	for basis := 0; basis < dim; basis++ {
		coeff := c[basis][tuple[left]][tuple[right]]
		if coeff.Sign() == 0 {
			continue
		}
		next := make([]int, 0, len(tuple)-1)
		next = append(next, tuple[:left]...)
		next = append(next, basis)
		next = append(next, tuple[right+1:]...)
		row := tupleToTensorIndex(next, dim)
		term := new(big.Rat).Set(coeff)
		if negative {
			term.Neg(term)
		}
		M[row][col].Add(M[row][col], term)
	}
}

func addHochschildCyclicFace(M [][]*big.Rat, col int, tuple []int, c [][][]*big.Rat, negative bool) {
	dim := len(c)
	last := len(tuple) - 1
	for basis := 0; basis < dim; basis++ {
		coeff := c[basis][tuple[last]][tuple[0]]
		if coeff.Sign() == 0 {
			continue
		}
		next := make([]int, 0, len(tuple)-1)
		next = append(next, basis)
		next = append(next, tuple[1:last]...)
		row := tupleToTensorIndex(next, dim)
		term := new(big.Rat).Set(coeff)
		if negative {
			term.Neg(term)
		}
		M[row][col].Add(M[row][col], term)
	}
}

func cyclicOperatorMatrix(dim, degree int) [][]*big.Rat {
	size := intPow(dim, degree+1)
	M := zeroRationalMatrix(size, size)
	sign := int64(1)
	if degree%2 == 1 {
		sign = -1
	}
	for col := 0; col < size; col++ {
		tuple := tensorIndexToTuple(col, dim, degree+1)
		next := append([]int{tuple[len(tuple)-1]}, tuple[:len(tuple)-1]...)
		row := tupleToTensorIndex(next, dim)
		M[row][col] = big.NewRat(sign, 1)
	}
	return M
}

func connesBMatrix(c [][][]*big.Rat, unit []*big.Rat, degree int) [][]*big.Rat {
	dim := len(c)
	N := cyclicNormMatrix(dim, degree)
	s := extraDegeneracyMatrix(dim, unit, degree)
	tNext := cyclicOperatorMatrix(dim, degree+1)
	oneMinusT := matrixSubtract(identityRationalMatrix(len(tNext)), tNext)
	return multiplyRationalMatrices(oneMinusT, multiplyRationalMatrices(s, N))
}

func cyclicNormMatrix(dim, degree int) [][]*big.Rat {
	size := intPow(dim, degree+1)
	sum := zeroRationalMatrix(size, size)
	power := identityRationalMatrix(size)
	t := cyclicOperatorMatrix(dim, degree)
	for i := 0; i <= degree; i++ {
		sum = matrixAdd(sum, power)
		power = multiplyRationalMatrices(t, power)
	}
	return sum
}

func extraDegeneracyMatrix(dim int, unit []*big.Rat, degree int) [][]*big.Rat {
	rows := intPow(dim, degree+2)
	cols := intPow(dim, degree+1)
	M := zeroRationalMatrix(rows, cols)
	for col := 0; col < cols; col++ {
		tuple := tensorIndexToTuple(col, dim, degree+1)
		for basis, coeff := range unit {
			if coeff == nil || coeff.Sign() == 0 {
				continue
			}
			next := append([]int{basis}, tuple...)
			row := tupleToTensorIndex(next, dim)
			M[row][col].Add(M[row][col], coeff)
		}
	}
	return M
}

func cyclicTotalDifferentialMatrix(c [][][]*big.Rat, unit []*big.Rat, degree int) [][]*big.Rat {
	dim := len(c)
	domainDegrees := cyclicTotalComponents(degree)
	targetDegrees := cyclicTotalComponents(degree - 1)
	domainOffsets, domainDim := cyclicComponentOffsets(dim, domainDegrees)
	targetOffsets, targetDim := cyclicComponentOffsets(dim, targetDegrees)
	D := zeroRationalMatrix(targetDim, domainDim)
	targetIndex := make(map[int]int, len(targetDegrees))
	for i, d := range targetDegrees {
		targetIndex[d] = i
	}
	for domainComponent, chainDegree := range domainDegrees {
		colOffset := domainOffsets[domainComponent]
		if chainDegree >= 1 {
			if targetComponent, ok := targetIndex[chainDegree-1]; ok {
				insertRationalMatrixBlock(D, targetOffsets[targetComponent], colOffset, hochschildBoundaryMatrix(c, chainDegree))
			}
		}
		if targetComponent, ok := targetIndex[chainDegree+1]; ok {
			insertRationalMatrixBlock(D, targetOffsets[targetComponent], colOffset, connesBMatrix(c, unit, chainDegree))
		}
	}
	return D
}

func cyclicTotalComponents(totalDegree int) []int {
	if totalDegree < 0 {
		return nil
	}
	var out []int
	for d := totalDegree; d >= 0; d -= 2 {
		out = append(out, d)
	}
	return out
}

func cyclicComponentOffsets(dim int, degrees []int) ([]int, int) {
	offsets := make([]int, len(degrees))
	total := 0
	for i, degree := range degrees {
		offsets[i] = total
		total += intPow(dim, degree+1)
	}
	return offsets, total
}

func cyclicTotalChainDimension(dim, totalDegree int) int {
	_, total := cyclicComponentOffsets(dim, cyclicTotalComponents(totalDegree))
	return total
}

func insertRationalMatrixBlock(dst [][]*big.Rat, rowOffset, colOffset int, block [][]*big.Rat) {
	for i := range block {
		for j := range block[i] {
			dst[rowOffset+i][colOffset+j].Add(dst[rowOffset+i][colOffset+j], block[i][j])
		}
	}
}

func verifyConnesBicomplexIdentities(c [][][]*big.Rat, unit []*big.Rat, maxDegree int) error {
	for n := 0; n <= maxDegree; n++ {
		Bn := connesBMatrix(c, unit, n)
		Bnext := connesBMatrix(c, unit, n+1)
		if !rationalMatrixIsZero(multiplyRationalMatrices(Bnext, Bn)) {
			return fmt.Errorf("Connes identity B_%d*B_%d=0 failed", n+1, n)
		}
		if n >= 1 {
			left := multiplyRationalMatrices(hochschildBoundaryMatrix(c, n+1), Bn)
			right := multiplyRationalMatrices(connesBMatrix(c, unit, n-1), hochschildBoundaryMatrix(c, n))
			if !rationalMatrixIsZero(matrixAdd(left, right)) {
				return fmt.Errorf("Connes identity bB+Bb=0 failed in degree %d", n)
			}
		}
	}
	return nil
}

func matrixAdd(A, B [][]*big.Rat) [][]*big.Rat {
	if len(A) == 0 {
		return cloneRationalMatrix(B)
	}
	out := cloneRationalMatrix(A)
	for i := range out {
		for j := range out[i] {
			out[i][j].Add(out[i][j], B[i][j])
		}
	}
	return out
}

func matrixSubtract(A, B [][]*big.Rat) [][]*big.Rat {
	out := cloneRationalMatrix(A)
	for i := range out {
		for j := range out[i] {
			out[i][j].Sub(out[i][j], B[i][j])
		}
	}
	return out
}

func formatRationalVector(v []*big.Rat) string {
	parts := make([]string, len(v))
	for i, r := range v {
		if r == nil {
			parts[i] = "0"
		} else {
			parts[i] = r.RatString()
		}
	}
	return "[" + strings.Join(parts, ", ") + "]"
}

func tensorIndexToTuple(index, base, length int) []int {
	tuple := make([]int, length)
	for i := length - 1; i >= 0; i-- {
		tuple[i] = index % base
		index /= base
	}
	return tuple
}

func tupleToTensorIndex(tuple []int, base int) int {
	index := 0
	for _, value := range tuple {
		index = index*base + value
	}
	return index
}

func identityRationalMatrix(n int) [][]*big.Rat {
	M := zeroRationalMatrix(n, n)
	for i := 0; i < n; i++ {
		M[i][i] = big.NewRat(1, 1)
	}
	return M
}

func rationalMatricesEqual(A, B [][]*big.Rat) bool {
	if len(A) != len(B) {
		return false
	}
	for i := range A {
		if len(A[i]) != len(B[i]) {
			return false
		}
		for j := range A[i] {
			if A[i][j].Cmp(B[i][j]) != 0 {
				return false
			}
		}
	}
	return true
}

func hochschildChainDimensions(dim, maxDegree int) []int {
	out := make([]int, maxDegree+1)
	for n := 0; n <= maxDegree; n++ {
		out[n] = intPow(dim, n+1)
	}
	return out
}

func intPow(base, exp int) int {
	result := 1
	for i := 0; i < exp; i++ {
		result *= base
	}
	return result
}
