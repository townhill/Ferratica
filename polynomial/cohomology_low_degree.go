package polynomial

import (
	"fmt"
	"math/big"
	"strings"
)

func LieAlgebraCohomologyString(constantsRaw string, maxDegree int) (string, error) {
	if maxDegree < 0 || maxDegree > 2 {
		return "", fmt.Errorf("lie_algebra_cohomology currently supports max_degree 0, 1, or 2")
	}
	constants, err := parseRationalMatrixListLiteral(constantsRaw)
	if err != nil {
		return "", err
	}
	n, err := validateLieStructureConstants(constants)
	if err != nil {
		return "", err
	}
	d1 := chevalleyEilenbergD1(constants)
	d2 := chevalleyEilenbergD2(constants)
	if err := verifyLieJacobi(constants); err != nil {
		return "", err
	}
	rankD1 := rationalMatrixRank(d1)
	rankD2 := rationalMatrixRank(d2)
	c1 := n
	c2 := binomialInt(n, 2)
	dims := []int{1}
	if maxDegree >= 1 {
		dims = append(dims, c1-rankD1)
	}
	if maxDegree >= 2 {
		dims = append(dims, (c2-rankD2)-rankD1)
	}
	parts := []string{
		fmt.Sprintf("basis_dimension = %d", n),
		"coefficients = Q",
		"jacobi = verified",
		fmt.Sprintf("cochain_dimensions = %s", formatIntList(lieCochainDimensions(n, maxDegree))),
		"d1 = " + formatRationalMatrix(d1),
		"d2 = " + formatRationalMatrix(d2),
		fmt.Sprintf("rank_d1 = %d", rankD1),
		fmt.Sprintf("rank_d2 = %d", rankD2),
		"cohomology_dimensions = " + formatIntList(dims),
	}
	for i, dim := range dims {
		parts = append(parts, fmt.Sprintf("H^%d_dim = %d", i, dim))
	}
	return strings.Join(parts, "; "), nil
}

func GroupCohomologyString(tableRaw string, maxDegree int) (string, error) {
	if maxDegree < 0 || maxDegree > 2 {
		return "", fmt.Errorf("group_cohomology currently supports max_degree 0, 1, or 2")
	}
	table, err := parseIntegerTable(tableRaw)
	if err != nil {
		return "", err
	}
	identity, err := validateFiniteGroupTable(table)
	if err != nil {
		return "", err
	}
	d1 := finiteGroupCoboundaryD1(table)
	d2 := finiteGroupCoboundaryD2(table)
	rankD1 := rationalMatrixRank(d1)
	rankD2 := rationalMatrixRank(d2)
	c1 := len(table)
	c2 := len(table) * len(table)
	dims := []int{1}
	if maxDegree >= 1 {
		dims = append(dims, c1-rankD1)
	}
	if maxDegree >= 2 {
		dims = append(dims, (c2-rankD2)-rankD1)
	}
	parts := []string{
		fmt.Sprintf("group_order = %d", len(table)),
		fmt.Sprintf("identity = %d", identity),
		"coefficients = Q_trivial",
		"associativity = verified",
		fmt.Sprintf("cochain_dimensions = %s", formatIntList(groupCochainDimensions(len(table), maxDegree))),
		"d1 = " + formatRationalMatrix(d1),
		"d2 = " + formatRationalMatrix(d2),
		fmt.Sprintf("rank_d1 = %d", rankD1),
		fmt.Sprintf("rank_d2 = %d", rankD2),
		"cohomology_dimensions = " + formatIntList(dims),
	}
	for i, dim := range dims {
		parts = append(parts, fmt.Sprintf("H^%d_dim = %d", i, dim))
	}
	return strings.Join(parts, "; "), nil
}

func parseRationalMatrixListLiteral(raw string) ([][][]*big.Rat, error) {
	items, err := parseBracketCSVList(raw)
	if err != nil {
		return nil, fmt.Errorf("matrix list: %w", err)
	}
	out := make([][][]*big.Rat, len(items))
	for i, item := range items {
		matrix, err := parseRationalMatrixLiteral(item)
		if err != nil {
			return nil, fmt.Errorf("matrix list item %d: %w", i, err)
		}
		out[i] = matrix
	}
	return out, nil
}

func parseRationalMatrixLiteral(raw string) ([][]*big.Rat, error) {
	rows, err := parseSymbolicMatrix(raw)
	if err != nil {
		return nil, err
	}
	out := make([][]*big.Rat, len(rows))
	for i := range rows {
		out[i] = make([]*big.Rat, len(rows[i]))
		for j, entry := range rows[i] {
			expr, err := parseStandaloneExpr(entry)
			if err != nil {
				return nil, fmt.Errorf("rational matrix entry (%d,%d) is invalid: %w", i, j, err)
			}
			rat, ok := evalNumericRat(expr)
			if !ok || rat == nil {
				return nil, fmt.Errorf("rational matrix entry (%d,%d) must be an exact rational", i, j)
			}
			out[i][j] = new(big.Rat).Set(rat)
		}
	}
	return out, nil
}

func parseIntegerTable(raw string) ([][]int, error) {
	matrix, err := parseIntegerMatrixLiteral(raw)
	if err != nil {
		return nil, err
	}
	out := make([][]int, len(matrix))
	for i := range matrix {
		out[i] = make([]int, len(matrix[i]))
		for j := range matrix[i] {
			if !matrix[i][j].IsInt64() {
				return nil, fmt.Errorf("table entry (%d,%d) is too large", i, j)
			}
			out[i][j] = int(matrix[i][j].Int64())
		}
	}
	return out, nil
}

func validateLieStructureConstants(constants [][][]*big.Rat) (int, error) {
	n := len(constants)
	if n == 0 {
		return 0, fmt.Errorf("structure constants must contain one matrix per basis vector")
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
				sum := new(big.Rat).Add(constants[k][i][j], constants[k][j][i])
				if sum.Sign() != 0 {
					return 0, fmt.Errorf("bracket is not skew-symmetric at [%d,%d] coefficient %d", i, j, k)
				}
			}
		}
	}
	return n, nil
}

func verifyLieJacobi(c [][][]*big.Rat) error {
	n := len(c)
	for i := 0; i < n; i++ {
		for j := 0; j < n; j++ {
			for k := 0; k < n; k++ {
				for out := 0; out < n; out++ {
					sum := new(big.Rat)
					for a := 0; a < n; a++ {
						sum.Add(sum, new(big.Rat).Mul(c[a][i][j], c[out][a][k]))
						sum.Add(sum, new(big.Rat).Mul(c[a][j][k], c[out][a][i]))
						sum.Add(sum, new(big.Rat).Mul(c[a][k][i], c[out][a][j]))
					}
					if sum.Sign() != 0 {
						return fmt.Errorf("Jacobi identity fails for (%d,%d,%d) coefficient %d: %s", i, j, k, out, sum.RatString())
					}
				}
			}
		}
	}
	return nil
}

func chevalleyEilenbergD1(c [][][]*big.Rat) [][]*big.Rat {
	n := len(c)
	pairs := orderedPairs(n)
	M := zeroRationalMatrix(len(pairs), n)
	for row, pair := range pairs {
		i, j := pair[0], pair[1]
		for a := 0; a < n; a++ {
			M[row][a] = new(big.Rat).Neg(c[a][i][j])
		}
	}
	return M
}

func chevalleyEilenbergD2(c [][][]*big.Rat) [][]*big.Rat {
	n := len(c)
	pairs := orderedPairs(n)
	triples := orderedTriples(n)
	pairIndex := make(map[[2]int]int, len(pairs))
	for i, pair := range pairs {
		pairIndex[pair] = i
	}
	M := zeroRationalMatrix(len(triples), len(pairs))
	for row, triple := range triples {
		i, j, k := triple[0], triple[1], triple[2]
		addBracketPairContribution(M[row], pairIndex, c, i, j, k, -1)
		addBracketPairContribution(M[row], pairIndex, c, i, k, j, 1)
		addBracketPairContribution(M[row], pairIndex, c, j, k, i, -1)
	}
	return M
}

func addBracketPairContribution(row []*big.Rat, pairIndex map[[2]int]int, c [][][]*big.Rat, a, b, remaining, sign int) {
	aa, bb, rr := a, b, remaining
	for basis := range c {
		coeff := c[basis][aa][bb]
		if coeff.Sign() == 0 || basis == rr {
			continue
		}
		pair := [2]int{basis, rr}
		pairSign := int64(1)
		if pair[0] > pair[1] {
			pair[0], pair[1] = pair[1], pair[0]
			pairSign = -1
		}
		col := pairIndex[pair]
		term := new(big.Rat).Mul(coeff, big.NewRat(int64(sign)*pairSign, 1))
		row[col].Add(row[col], term)
	}
}

func finiteGroupCoboundaryD1(table [][]int) [][]*big.Rat {
	n := len(table)
	M := zeroRationalMatrix(n*n, n)
	for g := 0; g < n; g++ {
		for h := 0; h < n; h++ {
			row := g*n + h
			M[row][h].Add(M[row][h], big.NewRat(1, 1))
			M[row][table[g][h]].Sub(M[row][table[g][h]], big.NewRat(1, 1))
			M[row][g].Add(M[row][g], big.NewRat(1, 1))
		}
	}
	return M
}

func finiteGroupCoboundaryD2(table [][]int) [][]*big.Rat {
	n := len(table)
	M := zeroRationalMatrix(n*n*n, n*n)
	for g := 0; g < n; g++ {
		for h := 0; h < n; h++ {
			for k := 0; k < n; k++ {
				row := (g*n+h)*n + k
				M[row][h*n+k].Add(M[row][h*n+k], big.NewRat(1, 1))
				M[row][table[g][h]*n+k].Sub(M[row][table[g][h]*n+k], big.NewRat(1, 1))
				M[row][g*n+table[h][k]].Add(M[row][g*n+table[h][k]], big.NewRat(1, 1))
				M[row][g*n+h].Sub(M[row][g*n+h], big.NewRat(1, 1))
			}
		}
	}
	return M
}

func validateFiniteGroupTable(table [][]int) (int, error) {
	n := len(table)
	if n == 0 {
		return 0, fmt.Errorf("group table must not be empty")
	}
	for i := range table {
		if len(table[i]) != n {
			return 0, fmt.Errorf("group table must be square")
		}
		seen := make(map[int]bool, n)
		for j, value := range table[i] {
			if value < 0 || value >= n {
				return 0, fmt.Errorf("group table entry (%d,%d)=%d outside [0,%d)", i, j, value, n)
			}
			seen[value] = true
		}
		if len(seen) != n {
			return 0, fmt.Errorf("row %d is not a permutation", i)
		}
	}
	identity := -1
	for e := 0; e < n; e++ {
		ok := true
		for g := 0; g < n; g++ {
			if table[e][g] != g || table[g][e] != g {
				ok = false
				break
			}
		}
		if ok {
			identity = e
			break
		}
	}
	if identity < 0 {
		return 0, fmt.Errorf("group table has no two-sided identity")
	}
	for a := 0; a < n; a++ {
		for b := 0; b < n; b++ {
			for c := 0; c < n; c++ {
				if table[table[a][b]][c] != table[a][table[b][c]] {
					return 0, fmt.Errorf("associativity fails at (%d,%d,%d)", a, b, c)
				}
			}
		}
	}
	return identity, nil
}

func orderedPairs(n int) [][2]int {
	var pairs [][2]int
	for i := 0; i < n; i++ {
		for j := i + 1; j < n; j++ {
			pairs = append(pairs, [2]int{i, j})
		}
	}
	return pairs
}

func orderedTriples(n int) [][3]int {
	var triples [][3]int
	for i := 0; i < n; i++ {
		for j := i + 1; j < n; j++ {
			for k := j + 1; k < n; k++ {
				triples = append(triples, [3]int{i, j, k})
			}
		}
	}
	return triples
}

func zeroRationalMatrix(rows, cols int) [][]*big.Rat {
	M := make([][]*big.Rat, rows)
	for i := 0; i < rows; i++ {
		M[i] = make([]*big.Rat, cols)
		for j := 0; j < cols; j++ {
			M[i][j] = new(big.Rat)
		}
	}
	return M
}

func rationalMatrixRank(A [][]*big.Rat) int {
	if len(A) == 0 || len(A[0]) == 0 {
		return 0
	}
	M := cloneRationalMatrix(A)
	rows, cols := len(M), len(M[0])
	rank := 0
	lead := 0
	for rank < rows && lead < cols {
		pivot := rank
		for pivot < rows && M[pivot][lead].Sign() == 0 {
			pivot++
		}
		if pivot == rows {
			lead++
			continue
		}
		if pivot != rank {
			M[pivot], M[rank] = M[rank], M[pivot]
		}
		pivotVal := new(big.Rat).Set(M[rank][lead])
		for j := lead; j < cols; j++ {
			M[rank][j] = new(big.Rat).Quo(M[rank][j], pivotVal)
		}
		for i := 0; i < rows; i++ {
			if i == rank || M[i][lead].Sign() == 0 {
				continue
			}
			factor := new(big.Rat).Set(M[i][lead])
			for j := lead; j < cols; j++ {
				term := new(big.Rat).Mul(factor, M[rank][j])
				M[i][j] = new(big.Rat).Sub(M[i][j], term)
			}
		}
		rank++
		lead++
	}
	return rank
}

func cloneRationalMatrix(A [][]*big.Rat) [][]*big.Rat {
	out := make([][]*big.Rat, len(A))
	for i := range A {
		out[i] = make([]*big.Rat, len(A[i]))
		for j := range A[i] {
			out[i][j] = new(big.Rat).Set(A[i][j])
		}
	}
	return out
}

func formatRationalMatrix(A [][]*big.Rat) string {
	if len(A) == 0 {
		return "[]"
	}
	rows := make([]string, len(A))
	for i := range A {
		entries := make([]string, len(A[i]))
		for j := range A[i] {
			entries[j] = A[i][j].RatString()
		}
		rows[i] = "[" + strings.Join(entries, ", ") + "]"
	}
	return "[" + strings.Join(rows, ", ") + "]"
}

func lieCochainDimensions(n, maxDegree int) []int {
	dims := make([]int, maxDegree+1)
	for k := 0; k <= maxDegree; k++ {
		dims[k] = binomialInt(n, k)
	}
	return dims
}

func groupCochainDimensions(order, maxDegree int) []int {
	dims := make([]int, maxDegree+1)
	value := 1
	for k := 0; k <= maxDegree; k++ {
		if k == 0 {
			dims[k] = 1
			continue
		}
		value *= order
		dims[k] = value
	}
	return dims
}

func binomialInt(n, k int) int {
	if k < 0 || k > n {
		return 0
	}
	if k > n-k {
		k = n - k
	}
	result := 1
	for i := 1; i <= k; i++ {
		result = result * (n - k + i) / i
	}
	return result
}
