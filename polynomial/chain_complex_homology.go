package polynomial

import (
	"fmt"
	"math/big"
	"strings"
)

// ChainComplexHomologyResult is the exact homology summary for a finite free
// chain complex over Z with boundary maps d_k: C_k -> C_{k-1}.
type ChainComplexHomologyResult struct {
	ChainRanks          []int
	Groups              []AbelianGroupDecomposition
	BettiNumbers        []int
	EulerCharacteristic int
	Reduced             bool
}

// ChainComplexHomologyString computes H_k = ker(d_k)/im(d_{k+1}) for integer
// boundary matrices d_1, d_2, ... supplied in increasing degree order.
func ChainComplexHomologyString(boundaryRaws []string, reduced bool) (string, error) {
	if len(boundaryRaws) == 0 {
		return "", fmt.Errorf("chain_complex_homology requires at least d_1")
	}
	boundaries := make([][][]*big.Int, len(boundaryRaws))
	for i, raw := range boundaryRaws {
		B, err := parseIntegerMatrixLiteral(raw)
		if err != nil {
			return "", fmt.Errorf("d_%d: %w", i+1, err)
		}
		boundaries[i] = B
	}
	res, err := ChainComplexHomology(boundaries, reduced)
	if err != nil {
		return "", err
	}
	return formatChainComplexHomologyResult(res), nil
}

// ChainComplexHomology computes exact homology for finite-rank free chain
// groups. Matrix d_k must have rows rank(C_{k-1}) and columns rank(C_k).
func ChainComplexHomology(boundaries [][][]*big.Int, reduced bool) (*ChainComplexHomologyResult, error) {
	if len(boundaries) == 0 {
		return nil, fmt.Errorf("chain complex must include at least one boundary matrix")
	}
	ranks, err := chainRanksFromBoundaries(boundaries)
	if err != nil {
		return nil, err
	}
	return ChainComplexHomologyWithRanks(boundaries, ranks, reduced)
}

// ChainComplexHomologyWithRanks computes homology when zero-rank chain groups
// may make some boundary matrices empty. Matrix d_k has shape
// ranks[k-1] x ranks[k]; the ranks carry the dimensions that empty Go slices
// cannot encode.
func ChainComplexHomologyWithRanks(boundaries [][][]*big.Int, ranks []int, reduced bool) (*ChainComplexHomologyResult, error) {
	if len(ranks) == 0 {
		return nil, fmt.Errorf("chain ranks must not be empty")
	}
	if len(boundaries)+1 != len(ranks) {
		return nil, fmt.Errorf("got %d boundary matrices for %d chain ranks", len(boundaries), len(ranks))
	}
	for k, rank := range ranks {
		if rank < 0 {
			return nil, fmt.Errorf("C_%d has negative rank %d", k, rank)
		}
	}
	if err := validateBoundaryDimensions(boundaries, ranks); err != nil {
		return nil, err
	}
	if err := validateBoundaryCompositionsWithRanks(boundaries, ranks); err != nil {
		return nil, err
	}

	groups := make([]AbelianGroupDecomposition, len(ranks))
	for k := range ranks {
		group, err := chainHomologyGroupAtWithRanks(boundaries, ranks, k)
		if err != nil {
			return nil, fmt.Errorf("H_%d: %w", k, err)
		}
		groups[k] = group
	}
	if reduced && len(groups) > 0 && groups[0].FreeRank > 0 {
		groups[0].FreeRank--
	}

	betti := make([]int, len(groups))
	for i := range groups {
		betti[i] = groups[i].FreeRank
	}
	chi := 0
	for k, rank := range ranks {
		if k%2 == 0 {
			chi += rank
		} else {
			chi -= rank
		}
	}
	return &ChainComplexHomologyResult{
		ChainRanks:          ranks,
		Groups:              groups,
		BettiNumbers:        betti,
		EulerCharacteristic: chi,
		Reduced:             reduced,
	}, nil
}

func chainRanksFromBoundaries(boundaries [][][]*big.Int) ([]int, error) {
	for i, d := range boundaries {
		if err := validateIntegerMatrix(d); err != nil {
			return nil, fmt.Errorf("d_%d: %w", i+1, err)
		}
	}
	ranks := make([]int, len(boundaries)+1)
	ranks[0] = len(boundaries[0])
	ranks[1] = len(boundaries[0][0])
	for i := 1; i < len(boundaries); i++ {
		rows := len(boundaries[i])
		if rows != ranks[i] {
			return nil, fmt.Errorf("d_%d has %d rows but C_%d has rank %d", i+1, rows, i, ranks[i])
		}
		ranks[i+1] = len(boundaries[i][0])
	}
	return ranks, nil
}

func validateBoundaryDimensions(boundaries [][][]*big.Int, ranks []int) error {
	for k, d := range boundaries {
		rows, cols := ranks[k], ranks[k+1]
		if rows == 0 {
			if len(d) != 0 {
				return fmt.Errorf("d_%d has %d rows but C_%d has rank 0", k+1, len(d), k)
			}
			continue
		}
		if len(d) != rows {
			return fmt.Errorf("d_%d has %d rows but C_%d has rank %d", k+1, len(d), k, rows)
		}
		for i := range d {
			if len(d[i]) != cols {
				return fmt.Errorf("d_%d row %d has %d columns but C_%d has rank %d", k+1, i, len(d[i]), k+1, cols)
			}
			for j := range d[i] {
				if d[i][j] == nil {
					return fmt.Errorf("d_%d entry (%d,%d) is nil", k+1, i, j)
				}
			}
		}
	}
	return nil
}

func validateBoundaryCompositionsWithRanks(boundaries [][][]*big.Int, ranks []int) error {
	for i := 0; i+1 < len(boundaries); i++ {
		if ranks[i] == 0 || ranks[i+1] == 0 || ranks[i+2] == 0 {
			continue
		}
		product := multiplyBigIntMatrices(boundaries[i], boundaries[i+1])
		if product == nil {
			return fmt.Errorf("d_%d and d_%d dimensions do not compose", i+1, i+2)
		}
		if !bigIntMatrixIsZero(product) {
			return fmt.Errorf("boundary condition failed: d_%d*d_%d = %s, not zero", i+1, i+2, formatBigIntMatrix(product))
		}
	}
	return nil
}

func chainHomologyGroupAtWithRanks(boundaries [][][]*big.Int, ranks []int, degree int) (AbelianGroupDecomposition, error) {
	if degree < 0 || degree >= len(ranks) {
		return AbelianGroupDecomposition{}, fmt.Errorf("degree %d is outside chain complex", degree)
	}
	if ranks[degree] == 0 {
		return AbelianGroupDecomposition{}, nil
	}
	if degree == 0 {
		if len(boundaries) == 0 || ranks[1] == 0 {
			return AbelianGroupDecomposition{FreeRank: ranks[0]}, nil
		}
		snf, err := IntegerSmithNormalForm(boundaries[0])
		if err != nil {
			return AbelianGroupDecomposition{}, err
		}
		return snf.Cokernel, nil
	}

	dk := boundaries[degree-1]
	if ranks[degree-1] == 0 {
		if degree >= len(boundaries) || ranks[degree+1] == 0 {
			return AbelianGroupDecomposition{FreeRank: ranks[degree]}, nil
		}
		snf, err := IntegerSmithNormalForm(boundaries[degree])
		if err != nil {
			return AbelianGroupDecomposition{}, err
		}
		return snf.Cokernel, nil
	}
	snf, err := IntegerSmithNormalForm(dk)
	if err != nil {
		return AbelianGroupDecomposition{}, err
	}
	kernelRank := ranks[degree] - snf.Rank
	if kernelRank == 0 {
		return AbelianGroupDecomposition{}, nil
	}
	if degree >= len(boundaries) {
		return AbelianGroupDecomposition{FreeRank: kernelRank}, nil
	}
	if ranks[degree+1] == 0 {
		return AbelianGroupDecomposition{FreeRank: kernelRank}, nil
	}

	dNext := boundaries[degree]
	coords, err := imageCoordinatesInKernelBasis(snf, dNext)
	if err != nil {
		return AbelianGroupDecomposition{}, err
	}
	if len(coords) == 0 || len(coords[0]) == 0 {
		return AbelianGroupDecomposition{FreeRank: kernelRank}, nil
	}
	relSNF, err := IntegerSmithNormalForm(coords)
	if err != nil {
		return AbelianGroupDecomposition{}, err
	}
	return relSNF.Cokernel, nil
}

func imageCoordinatesInKernelBasis(snf *IntegerSmithNormalFormResult, image [][]*big.Int) ([][]*big.Int, error) {
	if snf == nil {
		return nil, fmt.Errorf("missing Smith normal form data")
	}
	if len(image) == 0 || len(image[0]) == 0 {
		return nil, nil
	}
	invV, err := invertUnimodularBigIntMatrix(snf.RightTransform)
	if err != nil {
		return nil, err
	}
	transformed := multiplyBigIntMatrices(invV, image)
	if transformed == nil {
		return nil, fmt.Errorf("image matrix has incompatible row dimension")
	}
	for i := 0; i < snf.Rank; i++ {
		for j := range transformed[i] {
			if transformed[i][j].Sign() != 0 {
				return nil, fmt.Errorf("image column is not in kernel basis coordinates; top coordinate (%d,%d) = %s", i, j, transformed[i][j])
			}
		}
	}
	coords := make([][]*big.Int, len(transformed)-snf.Rank)
	for i := range coords {
		coords[i] = cloneBigIntVector(transformed[snf.Rank+i])
	}
	return coords, nil
}

func invertUnimodularBigIntMatrix(A [][]*big.Int) ([][]*big.Int, error) {
	if err := validateIntegerMatrix(A); err != nil {
		return nil, err
	}
	n := len(A)
	if len(A[0]) != n {
		return nil, fmt.Errorf("unimodular inverse requires a square matrix")
	}
	M := make([][]*big.Rat, n)
	for i := 0; i < n; i++ {
		M[i] = make([]*big.Rat, 2*n)
		for j := 0; j < n; j++ {
			M[i][j] = new(big.Rat).SetInt(A[i][j])
		}
		for j := 0; j < n; j++ {
			M[i][n+j] = new(big.Rat)
			if i == j {
				M[i][n+j].SetInt64(1)
			}
		}
	}
	for col := 0; col < n; col++ {
		pivot := col
		for pivot < n && M[pivot][col].Sign() == 0 {
			pivot++
		}
		if pivot == n {
			return nil, fmt.Errorf("matrix is not invertible over Q")
		}
		if pivot != col {
			M[pivot], M[col] = M[col], M[pivot]
		}
		pivotVal := new(big.Rat).Set(M[col][col])
		for j := 0; j < 2*n; j++ {
			M[col][j] = new(big.Rat).Quo(M[col][j], pivotVal)
		}
		for i := 0; i < n; i++ {
			if i == col || M[i][col].Sign() == 0 {
				continue
			}
			factor := new(big.Rat).Set(M[i][col])
			for j := 0; j < 2*n; j++ {
				term := new(big.Rat).Mul(factor, M[col][j])
				M[i][j] = new(big.Rat).Sub(M[i][j], term)
			}
		}
	}
	inv := make([][]*big.Int, n)
	for i := 0; i < n; i++ {
		inv[i] = make([]*big.Int, n)
		for j := 0; j < n; j++ {
			entry := M[i][n+j]
			if !entry.IsInt() {
				return nil, fmt.Errorf("inverse entry (%d,%d) is not integral: %s", i, j, entry.RatString())
			}
			inv[i][j] = new(big.Int).Set(entry.Num())
		}
	}
	return inv, nil
}

func bigIntMatrixIsZero(A [][]*big.Int) bool {
	for i := range A {
		for j := range A[i] {
			if A[i][j].Sign() != 0 {
				return false
			}
		}
	}
	return true
}

func formatChainComplexHomologyResult(res *ChainComplexHomologyResult) string {
	parts := []string{
		"chain_ranks = " + formatIntList(res.ChainRanks),
		"betti = " + formatIntList(res.BettiNumbers),
		fmt.Sprintf("euler_characteristic = %d", res.EulerCharacteristic),
	}
	if res.Reduced {
		parts = append(parts, "reduced = true")
	}
	for k, group := range res.Groups {
		parts = append(parts, fmt.Sprintf("H_%d = %s", k, formatAbelianGroup(group)))
	}
	return strings.Join(parts, "; ")
}

func formatIntList(values []int) string {
	if len(values) == 0 {
		return "[]"
	}
	parts := make([]string, len(values))
	for i, v := range values {
		parts[i] = fmt.Sprintf("%d", v)
	}
	return "[" + strings.Join(parts, ", ") + "]"
}
