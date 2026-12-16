package polynomial

import (
	"fmt"
	"math/big"
	"strings"
)

type lieAlgebraStructure struct {
	c [][][]*big.Rat
	n int
}

func LieAlgebraStructureString(constantsRaw string) (string, error) {
	g, err := parseLieAlgebraStructure(constantsRaw)
	if err != nil {
		return "", err
	}
	center := g.centerBasis()
	comm := g.commutatorIdealBasis()
	derived := g.derivedSeries()
	lower := g.lowerCentralSeries()
	killing := g.killingForm()
	killingRank := rationalMatrixRank(killing)
	parts := []string{
		fmt.Sprintf("basis_dimension = %d", g.n),
		"coefficients = Q",
		"skew_symmetric = verified",
		"jacobi = verified",
		"bracket_table = " + g.bracketTableString(),
		fmt.Sprintf("center_dim = %d", len(center)),
		"center_basis = " + formatRationalMatrix(center),
		fmt.Sprintf("commutator_ideal_dim = %d", len(comm)),
		"commutator_ideal_basis = " + formatRationalMatrix(comm),
		"derived_dimensions = " + formatIntList(lieSeriesDimensions(derived)),
		"lower_central_dimensions = " + formatIntList(lieSeriesDimensions(lower)),
		fmt.Sprintf("solvable = %t", lieSeriesTerminatesAtZero(derived)),
		fmt.Sprintf("nilpotent = %t", lieSeriesTerminatesAtZero(lower)),
		"adjoint_matrices = " + formatRationalMatrixList(g.adjointMatrices()),
		"killing_form = " + formatRationalMatrix(killing),
		fmt.Sprintf("killing_rank = %d", killingRank),
		fmt.Sprintf("killing_non_degenerate = %t", killingRank == g.n),
		fmt.Sprintf("semisimple_by_cartan_criterion = %t", killingRank == g.n),
		"low_dimensional_classification = " + g.lowDimensionalClassification(center, comm, derived, lower, killingRank),
		"source = Hall Definition 3.1/3.10 and Definitions 3.13-3.15",
	}
	return strings.Join(parts, "; "), nil
}

func LieAlgebraValidateString(constantsRaw string) (string, error) {
	g, err := parseLieAlgebraStructure(constantsRaw)
	if err != nil {
		return "", err
	}
	return fmt.Sprintf("basis_dimension = %d; skew_symmetric = verified; jacobi = verified; coefficients = Q", g.n), nil
}

func LieBracketTableString(constantsRaw string) (string, error) {
	g, err := parseLieAlgebraStructure(constantsRaw)
	if err != nil {
		return "", err
	}
	return g.bracketTableString(), nil
}

func LieBracketByConstantsString(constantsRaw, leftRaw, rightRaw string) (string, error) {
	g, err := parseLieAlgebraStructure(constantsRaw)
	if err != nil {
		return "", err
	}
	left, err := parseLieRationalVectorLiteral(leftRaw, g.n)
	if err != nil {
		return "", fmt.Errorf("left vector: %w", err)
	}
	right, err := parseLieRationalVectorLiteral(rightRaw, g.n)
	if err != nil {
		return "", fmt.Errorf("right vector: %w", err)
	}
	return formatRationalVector(g.bracket(left, right)), nil
}

func LieCenterString(constantsRaw string) (string, error) {
	g, err := parseLieAlgebraStructure(constantsRaw)
	if err != nil {
		return "", err
	}
	center := g.centerBasis()
	return fmt.Sprintf("center_dim = %d; center_basis = %s", len(center), formatRationalMatrix(center)), nil
}

func LieCommutatorIdealString(constantsRaw string) (string, error) {
	g, err := parseLieAlgebraStructure(constantsRaw)
	if err != nil {
		return "", err
	}
	comm := g.commutatorIdealBasis()
	return fmt.Sprintf("commutator_ideal_dim = %d; commutator_ideal_basis = %s", len(comm), formatRationalMatrix(comm)), nil
}

func LieDerivedSeriesString(constantsRaw string) (string, error) {
	g, err := parseLieAlgebraStructure(constantsRaw)
	if err != nil {
		return "", err
	}
	series := g.derivedSeries()
	return fmt.Sprintf("derived_dimensions = %s; derived_series = %s; solvable = %t", formatIntList(lieSeriesDimensions(series)), formatRationalMatrixList(series), lieSeriesTerminatesAtZero(series)), nil
}

func LieLowerCentralSeriesString(constantsRaw string) (string, error) {
	g, err := parseLieAlgebraStructure(constantsRaw)
	if err != nil {
		return "", err
	}
	series := g.lowerCentralSeries()
	return fmt.Sprintf("lower_central_dimensions = %s; lower_central_series = %s; nilpotent = %t", formatIntList(lieSeriesDimensions(series)), formatRationalMatrixList(series), lieSeriesTerminatesAtZero(series)), nil
}

func LieAdjointMatricesString(constantsRaw string) (string, error) {
	g, err := parseLieAlgebraStructure(constantsRaw)
	if err != nil {
		return "", err
	}
	return "adjoint_matrices = " + formatRationalMatrixList(g.adjointMatrices()), nil
}

func LieKillingFormString(constantsRaw string) (string, error) {
	g, err := parseLieAlgebraStructure(constantsRaw)
	if err != nil {
		return "", err
	}
	killing := g.killingForm()
	rank := rationalMatrixRank(killing)
	return fmt.Sprintf("killing_form = %s; killing_rank = %d; killing_non_degenerate = %t; semisimple_by_cartan_criterion = %t", formatRationalMatrix(killing), rank, rank == g.n, rank == g.n), nil
}

func LieLowDimensionalClassificationString(constantsRaw string) (string, error) {
	g, err := parseLieAlgebraStructure(constantsRaw)
	if err != nil {
		return "", err
	}
	return "low_dimensional_classification = " + g.lowDimensionalClassification(g.centerBasis(), g.commutatorIdealBasis(), g.derivedSeries(), g.lowerCentralSeries(), rationalMatrixRank(g.killingForm())), nil
}

func parseLieAlgebraStructure(constantsRaw string) (*lieAlgebraStructure, error) {
	constants, err := parseRationalMatrixListLiteral(constantsRaw)
	if err != nil {
		return nil, err
	}
	n, err := validateLieStructureConstants(constants)
	if err != nil {
		return nil, err
	}
	if err := verifyLieJacobi(constants); err != nil {
		return nil, err
	}
	return &lieAlgebraStructure{c: constants, n: n}, nil
}

func (g *lieAlgebraStructure) bracket(left, right []*big.Rat) []*big.Rat {
	out := lieZeroRatVector(g.n)
	for i := 0; i < g.n; i++ {
		if left[i].Sign() == 0 {
			continue
		}
		for j := 0; j < g.n; j++ {
			if right[j].Sign() == 0 {
				continue
			}
			scale := new(big.Rat).Mul(left[i], right[j])
			for k := 0; k < g.n; k++ {
				if g.c[k][i][j].Sign() == 0 {
					continue
				}
				out[k].Add(out[k], new(big.Rat).Mul(scale, g.c[k][i][j]))
			}
		}
	}
	return out
}

func (g *lieAlgebraStructure) bracketTableString() string {
	rows := make([]string, g.n)
	for i := 0; i < g.n; i++ {
		entries := make([]string, g.n)
		left := lieBasisVector(g.n, i)
		for j := 0; j < g.n; j++ {
			entries[j] = formatRationalVector(g.bracket(left, lieBasisVector(g.n, j)))
		}
		rows[i] = "[" + strings.Join(entries, ", ") + "]"
	}
	return "[" + strings.Join(rows, ", ") + "]"
}

func (g *lieAlgebraStructure) centerBasis() [][]*big.Rat {
	equations := zeroRationalMatrix(g.n*g.n, g.n)
	row := 0
	for j := 0; j < g.n; j++ {
		for k := 0; k < g.n; k++ {
			for i := 0; i < g.n; i++ {
				equations[row][i] = new(big.Rat).Set(g.c[k][i][j])
			}
			row++
		}
	}
	return lieRationalNullspaceBasis(equations)
}

func (g *lieAlgebraStructure) commutatorIdealBasis() [][]*big.Rat {
	return g.bracketSpan(lieWholeBasis(g.n), lieWholeBasis(g.n))
}

func (g *lieAlgebraStructure) derivedSeries() [][][]*big.Rat {
	series := [][][]*big.Rat{lieWholeBasis(g.n)}
	current := series[0]
	for steps := 0; steps <= g.n+1; steps++ {
		next := g.bracketSpan(current, current)
		series = append(series, next)
		if len(next) == 0 || lieSubspacesEqual(current, next) {
			break
		}
		current = next
	}
	return series
}

func (g *lieAlgebraStructure) lowerCentralSeries() [][][]*big.Rat {
	whole := lieWholeBasis(g.n)
	series := [][][]*big.Rat{whole}
	current := whole
	for steps := 0; steps <= g.n+1; steps++ {
		next := g.bracketSpan(whole, current)
		series = append(series, next)
		if len(next) == 0 || lieSubspacesEqual(current, next) {
			break
		}
		current = next
	}
	return series
}

func (g *lieAlgebraStructure) bracketSpan(left, right [][]*big.Rat) [][]*big.Rat {
	vectors := make([][]*big.Rat, 0, len(left)*len(right))
	for _, a := range left {
		for _, b := range right {
			vectors = append(vectors, g.bracket(a, b))
		}
	}
	return lieRowSpaceBasis(vectors)
}

func (g *lieAlgebraStructure) adjointMatrices() [][][]*big.Rat {
	mats := make([][][]*big.Rat, g.n)
	for i := 0; i < g.n; i++ {
		M := zeroRationalMatrix(g.n, g.n)
		for j := 0; j < g.n; j++ {
			for k := 0; k < g.n; k++ {
				M[k][j] = new(big.Rat).Set(g.c[k][i][j])
			}
		}
		mats[i] = M
	}
	return mats
}

func (g *lieAlgebraStructure) killingForm() [][]*big.Rat {
	ad := g.adjointMatrices()
	K := zeroRationalMatrix(g.n, g.n)
	for i := 0; i < g.n; i++ {
		for j := 0; j < g.n; j++ {
			sum := new(big.Rat)
			for r := 0; r < g.n; r++ {
				for s := 0; s < g.n; s++ {
					sum.Add(sum, new(big.Rat).Mul(ad[i][r][s], ad[j][s][r]))
				}
			}
			K[i][j] = sum
		}
	}
	return K
}

func (g *lieAlgebraStructure) lowDimensionalClassification(center, comm [][]*big.Rat, derived, lower [][][]*big.Rat, killingRank int) string {
	_ = center
	if len(comm) == 0 {
		if g.n == 1 {
			return "one-dimensional_abelian"
		}
		return fmt.Sprintf("%d-dimensional_abelian", g.n)
	}
	solvable := lieSeriesTerminatesAtZero(derived)
	nilpotent := lieSeriesTerminatesAtZero(lower)
	switch g.n {
	case 1:
		return "one-dimensional_abelian"
	case 2:
		if solvable && !nilpotent && len(comm) == 1 {
			return "two-dimensional_nonabelian_affine_line"
		}
	case 3:
		if nilpotent && len(comm) == 1 {
			return "three-dimensional_heisenberg"
		}
		if killingRank == 3 {
			return "three-dimensional_semisimple_form"
		}
		if solvable {
			return "three-dimensional_solvable"
		}
	}
	if killingRank == g.n {
		return "semisimple_by_cartan_criterion"
	}
	if nilpotent {
		return "nilpotent"
	}
	if solvable {
		return "solvable"
	}
	return "unclassified_by_low_dimensional_rules"
}

func parseLieRationalVectorLiteral(raw string, want int) ([]*big.Rat, error) {
	items, err := parseBracketCSVList(raw)
	if err != nil {
		return nil, err
	}
	if len(items) != want {
		return nil, fmt.Errorf("got vector length %d but expected %d", len(items), want)
	}
	out := make([]*big.Rat, want)
	for i, item := range items {
		expr, err := parseStandaloneExpr(item)
		if err != nil {
			return nil, fmt.Errorf("entry %d is invalid: %w", i, err)
		}
		rat, ok := evalNumericRat(expr)
		if !ok || rat == nil {
			return nil, fmt.Errorf("entry %d must be an exact rational", i)
		}
		out[i] = new(big.Rat).Set(rat)
	}
	return out, nil
}

func lieWholeBasis(n int) [][]*big.Rat {
	out := make([][]*big.Rat, n)
	for i := 0; i < n; i++ {
		out[i] = lieBasisVector(n, i)
	}
	return out
}

func lieBasisVector(n, idx int) []*big.Rat {
	v := lieZeroRatVector(n)
	v[idx].SetInt64(1)
	return v
}

func lieZeroRatVector(n int) []*big.Rat {
	v := make([]*big.Rat, n)
	for i := range v {
		v[i] = new(big.Rat)
	}
	return v
}

func lieRowSpaceBasis(vectors [][]*big.Rat) [][]*big.Rat {
	if len(vectors) == 0 {
		return nil
	}
	rref, _ := lieRREF(vectors)
	out := make([][]*big.Rat, 0, len(rref))
	for _, row := range rref {
		if !lieVectorIsZero(row) {
			out = append(out, row)
		}
	}
	return out
}

func lieRationalNullspaceBasis(A [][]*big.Rat) [][]*big.Rat {
	if len(A) == 0 {
		return nil
	}
	cols := len(A[0])
	if cols == 0 {
		return nil
	}
	rref, pivots := lieRREF(A)
	pivotRowByCol := make(map[int]int, len(pivots))
	pivotSet := make(map[int]bool, len(pivots))
	for row, col := range pivots {
		pivotRowByCol[col] = row
		pivotSet[col] = true
	}
	var basis [][]*big.Rat
	for free := 0; free < cols; free++ {
		if pivotSet[free] {
			continue
		}
		v := lieZeroRatVector(cols)
		v[free].SetInt64(1)
		for _, pivotCol := range pivots {
			row := pivotRowByCol[pivotCol]
			v[pivotCol] = new(big.Rat).Neg(rref[row][free])
		}
		basis = append(basis, v)
	}
	return basis
}

func lieRREF(A [][]*big.Rat) ([][]*big.Rat, []int) {
	M := cloneRationalMatrix(A)
	if len(M) == 0 {
		return M, nil
	}
	rows, cols := len(M), len(M[0])
	pivots := make([]int, 0, cols)
	pivotRow := 0
	for col := 0; col < cols && pivotRow < rows; col++ {
		pivot := -1
		for r := pivotRow; r < rows; r++ {
			if M[r][col].Sign() != 0 {
				pivot = r
				break
			}
		}
		if pivot < 0 {
			continue
		}
		if pivot != pivotRow {
			M[pivot], M[pivotRow] = M[pivotRow], M[pivot]
		}
		pv := new(big.Rat).Set(M[pivotRow][col])
		for c := col; c < cols; c++ {
			M[pivotRow][c] = new(big.Rat).Quo(M[pivotRow][c], pv)
		}
		for r := 0; r < rows; r++ {
			if r == pivotRow || M[r][col].Sign() == 0 {
				continue
			}
			factor := new(big.Rat).Set(M[r][col])
			for c := col; c < cols; c++ {
				M[r][c] = new(big.Rat).Sub(M[r][c], new(big.Rat).Mul(factor, M[pivotRow][c]))
			}
		}
		pivots = append(pivots, col)
		pivotRow++
	}
	return M, pivots
}

func lieVectorIsZero(v []*big.Rat) bool {
	for _, x := range v {
		if x != nil && x.Sign() != 0 {
			return false
		}
	}
	return true
}

func lieSubspacesEqual(a, b [][]*big.Rat) bool {
	if len(a) != len(b) {
		return false
	}
	aa := lieRowSpaceBasis(a)
	bb := lieRowSpaceBasis(b)
	if len(aa) != len(bb) {
		return false
	}
	for i := range aa {
		for j := range aa[i] {
			if aa[i][j].Cmp(bb[i][j]) != 0 {
				return false
			}
		}
	}
	return true
}

func lieSeriesDimensions(series [][][]*big.Rat) []int {
	out := make([]int, len(series))
	for i := range series {
		out[i] = len(series[i])
	}
	return out
}

func lieSeriesTerminatesAtZero(series [][][]*big.Rat) bool {
	return len(series) > 0 && len(series[len(series)-1]) == 0
}

func formatRationalMatrixList(mats [][][]*big.Rat) string {
	if len(mats) == 0 {
		return "[]"
	}
	parts := make([]string, len(mats))
	for i := range mats {
		parts[i] = formatRationalMatrix(mats[i])
	}
	return "[" + strings.Join(parts, ", ") + "]"
}
