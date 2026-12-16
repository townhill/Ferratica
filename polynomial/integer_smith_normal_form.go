package polynomial

import (
	"fmt"
	"math/big"
	"strings"
)

// IntegerSmithNormalFormResult records D = U*A*V over Z, where U and V are
// unimodular and D is diagonal with d_i | d_{i+1}.
type IntegerSmithNormalFormResult struct {
	Original         [][]*big.Int
	DiagonalMatrix   [][]*big.Int
	LeftTransform    [][]*big.Int
	RightTransform   [][]*big.Int
	InvariantFactors []*big.Int
	Rank             int
	KernelBasis      [][]*big.Int
	Cokernel         AbelianGroupDecomposition
}

// AbelianGroupDecomposition describes a finitely generated abelian group as
// Z^r plus cyclic torsion factors Z/nZ with n > 1 and n_i | n_{i+1}.
type AbelianGroupDecomposition struct {
	FreeRank int
	Torsion  []*big.Int
}

// SmithNormalFormString computes the integer Smith normal form of matrixRaw.
func SmithNormalFormString(matrixRaw string) (string, error) {
	A, err := parseIntegerMatrixLiteral(matrixRaw)
	if err != nil {
		return "", err
	}
	res, err := IntegerSmithNormalForm(A)
	if err != nil {
		return "", err
	}
	return formatSmithNormalFormResult(res), nil
}

// AbelianGroupDecompositionString treats matrixRaw as a relation matrix for
// coker(A: Z^n -> Z^m), with rows indexing generators and columns relations.
func AbelianGroupDecompositionString(matrixRaw string) (string, error) {
	A, err := parseIntegerMatrixLiteral(matrixRaw)
	if err != nil {
		return "", err
	}
	res, err := IntegerSmithNormalForm(A)
	if err != nil {
		return "", err
	}
	return fmt.Sprintf("group = %s; free_rank = %d; torsion_invariants = %s; relation_snf = %s",
		formatAbelianGroup(res.Cokernel),
		res.Cokernel.FreeRank,
		formatBigIntList(res.Cokernel.Torsion),
		formatBigIntMatrix(res.DiagonalMatrix)), nil
}

// IntegerSmithNormalForm computes D = U*A*V using integral row and column
// operations. The returned diagonal entries are nonnegative and satisfy the
// invariant-factor divisibility chain.
func IntegerSmithNormalForm(A [][]*big.Int) (*IntegerSmithNormalFormResult, error) {
	if err := validateIntegerMatrix(A); err != nil {
		return nil, err
	}
	D := cloneBigIntMatrix(A)
	original := cloneBigIntMatrix(A)
	m := len(D)
	n := len(D[0])
	U := identityBigIntMatrix(m)
	V := identityBigIntMatrix(n)

	limit := 100000 + 1000*m*n
	steps := 0
	for k := 0; k < m && k < n; k++ {
		pivotRow, pivotCol := findSmallestNonzeroSubmatrixEntry(D, k)
		if pivotRow < 0 {
			break
		}
		if pivotRow != k {
			swapBigIntRows(D, pivotRow, k)
			swapBigIntRows(U, pivotRow, k)
		}
		if pivotCol != k {
			swapBigIntCols(D, pivotCol, k)
			swapBigIntCols(V, pivotCol, k)
		}

		for {
			steps++
			if steps > limit {
				return nil, fmt.Errorf("integer Smith normal form did not converge within %d elementary operations", limit)
			}

			for {
				changed := false
				for i := k + 1; i < m; i++ {
					if D[i][k].Sign() != 0 {
						euclideanReduceSmithRow(D, U, k, i)
						changed = true
					}
				}
				for j := k + 1; j < n; j++ {
					if D[k][j].Sign() != 0 {
						euclideanReduceSmithCol(D, V, k, j)
						changed = true
					}
				}
				if !changed {
					break
				}
			}

			if D[k][k].Sign() < 0 {
				negateBigIntRow(D, k)
				negateBigIntRow(U, k)
			}

			badRow, _ := findEntryNotDivisibleByPivot(D, k)
			if badRow >= 0 {
				addBigIntRowMultiple(D, k, badRow, big.NewInt(1))
				addBigIntRowMultiple(U, k, badRow, big.NewInt(1))
				continue
			}
			break
		}
		if D[k][k].Sign() < 0 {
			negateBigIntRow(D, k)
			negateBigIntRow(U, k)
		}
	}

	if !isSmithDiagonal(D) {
		return nil, fmt.Errorf("integer Smith normal form internal error: non-diagonal output %s", formatBigIntMatrix(D))
	}
	if !smithDiagonalDivides(D) {
		return nil, fmt.Errorf("integer Smith normal form internal error: invariant factors do not divide")
	}
	if !bigIntMatricesEqual(multiplyBigIntMatrices(multiplyBigIntMatrices(U, original), V), D) {
		return nil, fmt.Errorf("integer Smith normal form internal error: unimodular transform verification failed")
	}

	factors := smithInvariantFactors(D)
	rank := len(factors)
	kernel := smithKernelBasis(V, rank)
	cokernel := smithCokernel(D, rank)
	return &IntegerSmithNormalFormResult{
		Original:         original,
		DiagonalMatrix:   D,
		LeftTransform:    U,
		RightTransform:   V,
		InvariantFactors: factors,
		Rank:             rank,
		KernelBasis:      kernel,
		Cokernel:         cokernel,
	}, nil
}

func parseIntegerMatrixLiteral(raw string) ([][]*big.Int, error) {
	rows, err := parseSymbolicMatrix(raw)
	if err != nil {
		return nil, err
	}
	out := make([][]*big.Int, len(rows))
	for i := range rows {
		out[i] = make([]*big.Int, len(rows[i]))
		for j, entry := range rows[i] {
			expr, err := parseStandaloneExpr(entry)
			if err != nil {
				return nil, fmt.Errorf("integer matrix entry (%d,%d) is invalid: %w", i, j, err)
			}
			rat, ok := evalNumericRat(expr)
			if !ok || rat == nil || !rat.IsInt() {
				return nil, fmt.Errorf("integer matrix entry (%d,%d) must be an exact integer", i, j)
			}
			out[i][j] = new(big.Int).Set(rat.Num())
		}
	}
	return out, nil
}

func validateIntegerMatrix(A [][]*big.Int) error {
	if len(A) == 0 {
		return fmt.Errorf("integer matrix must not be empty")
	}
	width := -1
	for i := range A {
		if len(A[i]) == 0 {
			return fmt.Errorf("integer matrix row %d must not be empty", i)
		}
		if width < 0 {
			width = len(A[i])
		} else if len(A[i]) != width {
			return fmt.Errorf("integer matrix rows must have equal length")
		}
		for j := range A[i] {
			if A[i][j] == nil {
				return fmt.Errorf("integer matrix entry (%d,%d) is nil", i, j)
			}
		}
	}
	return nil
}

func findSmallestNonzeroSubmatrixEntry(A [][]*big.Int, start int) (int, int) {
	bestRow, bestCol := -1, -1
	var bestAbs *big.Int
	for i := start; i < len(A); i++ {
		for j := start; j < len(A[i]); j++ {
			if A[i][j].Sign() == 0 {
				continue
			}
			abs := new(big.Int).Abs(A[i][j])
			if bestAbs == nil || abs.Cmp(bestAbs) < 0 {
				bestAbs = abs
				bestRow, bestCol = i, j
			}
		}
	}
	return bestRow, bestCol
}

func euclideanReduceSmithRow(A, U [][]*big.Int, pivotRow, otherRow int) {
	if A[pivotRow][pivotRow].Sign() != 0 {
		q := new(big.Int).Quo(new(big.Int).Set(A[otherRow][pivotRow]), A[pivotRow][pivotRow])
		if q.Sign() != 0 {
			q.Neg(q)
			addBigIntRowMultiple(A, otherRow, pivotRow, q)
			addBigIntRowMultiple(U, otherRow, pivotRow, q)
		}
	}
	// Swap ONLY to continue the Euclidean descent on a NONZERO remainder
	// (Ferratica-g28a). The zero test is the whole fix: once the entry has been reduced
	// to 0 the pivot has done its job, but |0| < |pivot| holds, so the old condition swapped the
	// freshly-zeroed row INTO the pivot position. That left a zero pivot, the next pass swapped
	// the real pivot row back, and the two ping-ponged forever. D itself stayed tiny -- it was
	// the TRANSFORM matrix U that exploded, past 35000 bits, until a single multiplication
	// stopped returning and smith_normal_form HUNG on the 6x6 D6 Cartan matrix.
	if A[otherRow][pivotRow].Sign() != 0 &&
		(A[pivotRow][pivotRow].Sign() == 0 || absBigIntLess(A[otherRow][pivotRow], A[pivotRow][pivotRow])) {
		swapBigIntRows(A, pivotRow, otherRow)
		swapBigIntRows(U, pivotRow, otherRow)
	}
}

func euclideanReduceSmithCol(A, V [][]*big.Int, pivotCol, otherCol int) {
	if A[pivotCol][pivotCol].Sign() != 0 {
		q := new(big.Int).Quo(new(big.Int).Set(A[pivotCol][otherCol]), A[pivotCol][pivotCol])
		if q.Sign() != 0 {
			q.Neg(q)
			addBigIntColMultiple(A, otherCol, pivotCol, q)
			addBigIntColMultiple(V, otherCol, pivotCol, q)
		}
	}
	// Same fix as euclideanReduceSmithRow: never swap a zeroed column into the pivot position.
	if A[pivotCol][otherCol].Sign() != 0 &&
		(A[pivotCol][pivotCol].Sign() == 0 || absBigIntLess(A[pivotCol][otherCol], A[pivotCol][pivotCol])) {
		swapBigIntCols(A, pivotCol, otherCol)
		swapBigIntCols(V, pivotCol, otherCol)
	}
}

func findEntryNotDivisibleByPivot(A [][]*big.Int, k int) (int, int) {
	pivot := A[k][k]
	if pivot.Sign() == 0 {
		return -1, -1
	}
	modulus := new(big.Int).Abs(pivot)
	for i := k + 1; i < len(A); i++ {
		for j := k + 1; j < len(A[i]); j++ {
			if A[i][j].Sign() == 0 {
				continue
			}
			if new(big.Int).Mod(new(big.Int).Set(A[i][j]), modulus).Sign() != 0 {
				return i, j
			}
		}
	}
	return -1, -1
}

func isSmithDiagonal(A [][]*big.Int) bool {
	for i := range A {
		for j := range A[i] {
			if i != j && A[i][j].Sign() != 0 {
				return false
			}
			if i == j && A[i][j].Sign() < 0 {
				return false
			}
		}
	}
	return true
}

func smithDiagonalDivides(A [][]*big.Int) bool {
	prev := big.NewInt(0)
	for i := 0; i < len(A) && i < len(A[i]); i++ {
		d := A[i][i]
		if d.Sign() == 0 {
			continue
		}
		if prev.Sign() != 0 && new(big.Int).Mod(new(big.Int).Set(d), prev).Sign() != 0 {
			return false
		}
		prev = d
	}
	return true
}

func smithInvariantFactors(D [][]*big.Int) []*big.Int {
	out := make([]*big.Int, 0)
	for i := 0; i < len(D) && i < len(D[i]); i++ {
		if D[i][i].Sign() != 0 {
			out = append(out, new(big.Int).Set(D[i][i]))
		}
	}
	return out
}

func smithCokernel(D [][]*big.Int, rank int) AbelianGroupDecomposition {
	freeRank := len(D) - rank
	torsion := make([]*big.Int, 0, rank)
	one := big.NewInt(1)
	for _, d := range smithInvariantFactors(D) {
		if d.Cmp(one) > 0 {
			torsion = append(torsion, d)
		}
	}
	return AbelianGroupDecomposition{FreeRank: freeRank, Torsion: torsion}
}

func smithKernelBasis(V [][]*big.Int, rank int) [][]*big.Int {
	if len(V) == 0 || rank >= len(V[0]) {
		return nil
	}
	basis := make([][]*big.Int, 0, len(V[0])-rank)
	for col := rank; col < len(V[0]); col++ {
		vec := make([]*big.Int, len(V))
		for i := range V {
			vec[i] = new(big.Int).Set(V[i][col])
		}
		basis = append(basis, vec)
	}
	return basis
}

func cloneBigIntMatrix(A [][]*big.Int) [][]*big.Int {
	out := make([][]*big.Int, len(A))
	for i := range A {
		out[i] = make([]*big.Int, len(A[i]))
		for j := range A[i] {
			out[i][j] = new(big.Int).Set(A[i][j])
		}
	}
	return out
}

func identityBigIntMatrix(n int) [][]*big.Int {
	out := make([][]*big.Int, n)
	for i := 0; i < n; i++ {
		out[i] = make([]*big.Int, n)
		for j := 0; j < n; j++ {
			out[i][j] = big.NewInt(0)
		}
		out[i][i] = big.NewInt(1)
	}
	return out
}

func swapBigIntRows(A [][]*big.Int, i, j int) {
	A[i], A[j] = A[j], A[i]
}

func swapBigIntCols(A [][]*big.Int, i, j int) {
	for r := range A {
		A[r][i], A[r][j] = A[r][j], A[r][i]
	}
}

func negateBigIntRow(A [][]*big.Int, row int) {
	for j := range A[row] {
		A[row][j] = new(big.Int).Neg(A[row][j])
	}
}

func addBigIntRowMultiple(A [][]*big.Int, dst, src int, multiple *big.Int) {
	for j := range A[dst] {
		term := new(big.Int).Mul(multiple, A[src][j])
		A[dst][j] = new(big.Int).Add(A[dst][j], term)
	}
}

func addBigIntColMultiple(A [][]*big.Int, dst, src int, multiple *big.Int) {
	for i := range A {
		term := new(big.Int).Mul(multiple, A[i][src])
		A[i][dst] = new(big.Int).Add(A[i][dst], term)
	}
}

func absBigIntLess(a, b *big.Int) bool {
	return new(big.Int).Abs(a).Cmp(new(big.Int).Abs(b)) < 0
}

func cloneBigIntVector(v []*big.Int) []*big.Int {
	out := make([]*big.Int, len(v))
	for i := range v {
		out[i] = new(big.Int).Set(v[i])
	}
	return out
}

func multiplyBigIntMatrices(A, B [][]*big.Int) [][]*big.Int {
	if len(A) == 0 || len(B) == 0 || len(A[0]) != len(B) {
		return nil
	}
	out := make([][]*big.Int, len(A))
	for i := range A {
		out[i] = make([]*big.Int, len(B[0]))
		for j := range B[0] {
			sum := big.NewInt(0)
			for k := range B {
				sum.Add(sum, new(big.Int).Mul(A[i][k], B[k][j]))
			}
			out[i][j] = sum
		}
	}
	return out
}

func bigIntMatricesEqual(A, B [][]*big.Int) bool {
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

func formatSmithNormalFormResult(res *IntegerSmithNormalFormResult) string {
	return fmt.Sprintf("D = %s; U = %s; V = %s; invariant_factors = %s; rank = %d; kernel_basis = %s; cokernel = %s",
		formatBigIntMatrix(res.DiagonalMatrix),
		formatBigIntMatrix(res.LeftTransform),
		formatBigIntMatrix(res.RightTransform),
		formatBigIntList(res.InvariantFactors),
		res.Rank,
		formatBigIntMatrix(res.KernelBasis),
		formatAbelianGroup(res.Cokernel))
}

func formatAbelianGroup(group AbelianGroupDecomposition) string {
	parts := make([]string, 0, len(group.Torsion)+1)
	if group.FreeRank > 0 {
		if group.FreeRank == 1 {
			parts = append(parts, "Z")
		} else {
			parts = append(parts, fmt.Sprintf("Z^%d", group.FreeRank))
		}
	}
	for _, d := range group.Torsion {
		parts = append(parts, fmt.Sprintf("Z/%sZ", d.String()))
	}
	if len(parts) == 0 {
		return "0"
	}
	return strings.Join(parts, " + ")
}

func formatBigIntMatrix(A [][]*big.Int) string {
	if len(A) == 0 {
		return "[]"
	}
	rows := make([]string, len(A))
	for i := range A {
		entries := make([]string, len(A[i]))
		for j := range A[i] {
			entries[j] = A[i][j].String()
		}
		rows[i] = "[" + strings.Join(entries, ", ") + "]"
	}
	return "[" + strings.Join(rows, ", ") + "]"
}

func formatBigIntList(values []*big.Int) string {
	if len(values) == 0 {
		return "[]"
	}
	parts := make([]string, len(values))
	for i := range values {
		parts[i] = values[i].String()
	}
	return "[" + strings.Join(parts, ", ") + "]"
}
