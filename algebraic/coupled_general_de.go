package algebraic

import (
	"ferratica/polynomial"
	"fmt"
	"math/big"
)

// GeneralCoupledSystem represents D(H) = A·H + G for a general algebraic extension.
// A is the full coupling matrix obtained from derivatives of the basis {1, y, ..., y^{n-1}}.
type GeneralCoupledSystem struct {
	N       int                          // degree of the extension
	Ext     *AlgebraicExtension          // algebraic extension
	A       [][]*polynomial.RationalFunc // n×n coupling matrix
	G       []*polynomial.RationalFunc   // RHS coefficients
	D       *polynomial.DiffOperator     // derivation
	BaseVar string                       // base variable name
	Field   *polynomial.DifferentialField
}

// computeYPrime computes y' = -M_x / M_y for the minimal polynomial M(x,y).
func computeYPrime(ext *AlgebraicExtension, D *polynomial.DiffOperator) (*AlgebraicFunction, error) {
	if ext == nil || ext.MinimalPoly == nil {
		return nil, fmt.Errorf("computeYPrime: nil extension or minimal polynomial")
	}
	if D == nil {
		return nil, fmt.Errorf("computeYPrime: derivation operator is required")
	}

	Mx := partialDerivativePolyOverField(ext.MinimalPoly, ext.BaseVar, D)
	My := partialDerivativePolyOverField(ext.MinimalPoly, ext.ExtVar, D)

	// Build AlgebraicFunction representations
	MxAlg := NewAlgebraicFunction(Mx, ext)
	MyAlg := NewAlgebraicFunction(My, ext)

	invMy, err := MyAlg.Inv()
	if err != nil {
		return nil, fmt.Errorf("computeYPrime: My inverse failed: %w", err)
	}
	yPrime := MxAlg.Mul(invMy).Scale(polynomial.NewRationalConst(big.NewRat(-1, 1)))
	return yPrime, nil
}

// BuildMatrix constructs the full coupling matrix A for the system.
// Entry A[i][j] corresponds to the coefficient of y^i in D(y^j).
func (sys *GeneralCoupledSystem) BuildMatrix() error {
	if sys.Ext == nil || sys.Ext.MinimalPoly == nil {
		return fmt.Errorf("BuildMatrix: nil extension")
	}
	if sys.D == nil {
		return fmt.Errorf("BuildMatrix: derivation is nil")
	}

	n := sys.N
	if n <= 0 {
		return fmt.Errorf("BuildMatrix: invalid degree %d", n)
	}

	// Ensure a derivation for the base variable
	if sys.D == nil || sys.D.VarDeriv == nil {
		sys.D = &polynomial.DiffOperator{VarDeriv: map[string]*polynomial.RationalFunc{}}
	}
	if _, ok := sys.D.VarDeriv[sys.BaseVar]; !ok {
		sys.D.VarDeriv[sys.BaseVar] = polynomial.NewRationalOne()
	}

	// Initialize matrix
	sys.A = make([][]*polynomial.RationalFunc, n)
	for i := 0; i < n; i++ {
		sys.A[i] = make([]*polynomial.RationalFunc, n)
		for j := 0; j < n; j++ {
			sys.A[i][j] = polynomial.NewRationalZero()
		}
	}

	// Precompute y'
	yPrime, err := computeYPrime(sys.Ext, sys.D)
	if err != nil {
		return err
	}

	// Basis elements y^0 ... y^{n-1}
	for j := 0; j < n; j++ {
		// D(y^j) = j * y^{j-1} * y'
		if j == 0 {
			continue // D(1) = 0
		}
		coeff := polynomial.NewRationalConst(big.NewRat(int64(j), 1))
		yjm1 := NewAlgebraicFunction(polynomial.NewPolyOverFieldMonomial(sys.Ext.ExtVar, polynomial.NewRationalOne(), j-1), sys.Ext)
		Dyj := yjm1.Mul(yPrime).Scale(coeff)

		// Extract coefficients of 1, y, ..., y^{n-1}
		coeffs := extractAlgebraicCoeffs(Dyj, n)
		for i := 0; i < n; i++ {
			sys.A[i][j] = coeffs[i]
		}
	}

	return nil
}

// Solve attempts to resolve the coupled system. Currently supports diagonal and upper-triangular matrices
// via simple back-substitution; other cases return an error.
func (sys *GeneralCoupledSystem) Solve() ([]*polynomial.RationalFunc, error) {
	n := sys.N
	if n <= 0 {
		return nil, fmt.Errorf("GeneralCoupledSystem: invalid degree")
	}
	if sys.A == nil {
		if err := sys.BuildMatrix(); err != nil {
			return nil, err
		}
	}

	// Check diagonal
	isDiag := true
	for i := 0; i < n; i++ {
		for j := 0; j < n; j++ {
			if i != j && sys.A[i][j] != nil && !sys.A[i][j].IsZero() {
				isDiag = false
				break
			}
		}
		if !isDiag {
			break
		}
	}
	if isDiag {
		return solveDiagonalSystem(sys)
	}

	// Check upper-triangular
	isUpper := true
	for i := 0; i < n; i++ {
		for j := 0; j < i; j++ {
			if sys.A[i][j] != nil && !sys.A[i][j].IsZero() {
				isUpper = false
				break
			}
		}
		if !isUpper {
			break
		}
	}
	if isUpper {
		return solveUpperTriangularSystem(sys)
	}

	// Check lower-triangular (entries above diagonal are zero)
	isLower := true
	for i := 0; i < n; i++ {
		for j := i + 1; j < n; j++ {
			if sys.A[i][j] != nil && !sys.A[i][j].IsZero() {
				isLower = false
				break
			}
		}
		if !isLower {
			break
		}
	}
	if isLower {
		return solveLowerTriangularSystem(sys)
	}

	return solveFullSystem(sys)
}

// solveLowerTriangularSystem solves using forward substitution, assuming A is lower-triangular.
// For row i: D(h_i) + a_ii*h_i + Σ_{j<i} A[i][j]*h_j = g_i
func solveLowerTriangularSystem(sys *GeneralCoupledSystem) ([]*polynomial.RationalFunc, error) {
	n := sys.N
	H := make([]*polynomial.RationalFunc, n)
	for idx := 0; idx < n; idx++ {
		// Compute effective RHS: g_i - sum_{j<i} A[i][j] * H[j]
		rhs := polynomial.NewRationalZero()
		if sys.G != nil && idx < len(sys.G) && sys.G[idx] != nil {
			rhs = sys.G[idx]
		}
		for j := 0; j < idx; j++ {
			if sys.A[idx][j] != nil && !polynomial.IsZeroInField(sys.A[idx][j], sys.Field) && H[j] != nil {
				rhs = rhs.Sub(sys.A[idx][j].Mul(H[j]))
			}
		}
		a := polynomial.NewRationalZero()
		if sys.A[idx][idx] != nil {
			a = sys.A[idx][idx]
		}

		// When diagonal is zero, we just need to integrate the RHS
		if polynomial.IsZeroInField(a, sys.Field) {
			integrated, err := integrateRHS(rhs, sys.D, sys.BaseVar, sys.Field)
			if err != nil {
				return nil, fmt.Errorf("lower triangular system: integration failed for index %d: %w", idx, err)
			}
			H[idx] = integrated
			continue
		}

		// Non-zero diagonal: solve the full RDE
		res, err := polynomial.RischDEGeneral(a, rhs, sys.D, sys.Field, sys.BaseVar)
		if err != nil {
			return nil, err
		}
		if res == nil || !res.HasSolution {
			return nil, fmt.Errorf("lower triangular system: no solution for index %d", idx)
		}
		H[idx] = res.Y
	}
	return H, nil

}

// solveDiagonalSystem solves D(h_i) - a_ii h_i = g_i independently.
func solveDiagonalSystem(sys *GeneralCoupledSystem) ([]*polynomial.RationalFunc, error) {
	n := sys.N
	H := make([]*polynomial.RationalFunc, n)
	for i := 0; i < n; i++ {
		var g *polynomial.RationalFunc
		if sys.G != nil && i < len(sys.G) {
			g = sys.G[i]
		} else {
			g = polynomial.NewRationalZero()
		}
		a := polynomial.NewRationalZero()
		if sys.A != nil && i < len(sys.A) && i < len(sys.A[i]) && sys.A[i][i] != nil {
			a = sys.A[i][i]
		}
		if polynomial.IsZeroInField(a, sys.Field) {
			integrated, err := integrateRHS(g, sys.D, sys.BaseVar, sys.Field)
			if err != nil {
				return nil, fmt.Errorf("diagonal system: integration failed for index %d: %w", i, err)
			}
			H[i] = integrated
			continue
		}
		res, err := polynomial.RischDEGeneral(a, g, sys.D, sys.Field, sys.BaseVar)
		if err != nil {
			return nil, err
		}
		if res == nil || !res.HasSolution {
			return nil, fmt.Errorf("diagonal system: no solution for index %d", i)
		}
		H[i] = res.Y
	}
	return H, nil
}

// solveUpperTriangularSystem solves using back-substitution, assuming A is upper-triangular.
func solveUpperTriangularSystem(sys *GeneralCoupledSystem) ([]*polynomial.RationalFunc, error) {
	n := sys.N
	H := make([]*polynomial.RationalFunc, n)
	for idx := n - 1; idx >= 0; idx-- {
		// Compute effective RHS: g_i - sum_{j>i} A[i][j] * H[j]
		rhs := polynomial.NewRationalZero()
		if sys.G != nil && idx < len(sys.G) && sys.G[idx] != nil {
			rhs = sys.G[idx]
		}
		for j := idx + 1; j < n; j++ {
			if sys.A[idx][j] != nil && !polynomial.IsZeroInField(sys.A[idx][j], sys.Field) && H[j] != nil {
				rhs = rhs.Sub(sys.A[idx][j].Mul(H[j]))
			}
		}
		a := polynomial.NewRationalZero()
		if sys.A[idx][idx] != nil {
			a = sys.A[idx][idx]
		}
		if polynomial.IsZeroInField(a, sys.Field) {
			integrated, err := integrateRHS(rhs, sys.D, sys.BaseVar, sys.Field)
			if err != nil {
				return nil, fmt.Errorf("upper triangular system: integration failed for index %d: %w", idx, err)
			}
			H[idx] = integrated
			continue
		}
		res, err := polynomial.RischDEGeneral(a, rhs, sys.D, sys.Field, sys.BaseVar)
		if err != nil {
			return nil, err
		}
		if res == nil || !res.HasSolution {
			return nil, fmt.Errorf("upper triangular system: no solution for index %d", idx)
		}
		H[idx] = res.Y
	}
	return H, nil
}

// --- Full (Non-Triangular) Solver ---

type eliminationTransform struct {
	kind string
	i    int
	j    int
	m    *polynomial.RationalFunc
}

// solveFullSystem performs differential-aware Gaussian elimination followed by back substitution.
func solveFullSystem(sys *GeneralCoupledSystem) ([]*polynomial.RationalFunc, error) {
	n := sys.N
	A := copyMatrix(sys.A)
	G := copyVector(sys.G, n)

	// Ensure derivation is present and has a base variable derivative.
	if sys.D == nil || sys.D.VarDeriv == nil {
		sys.D = &polynomial.DiffOperator{VarDeriv: map[string]*polynomial.RationalFunc{}}
	}
	if _, ok := sys.D.VarDeriv[sys.BaseVar]; !ok {
		sys.D.VarDeriv[sys.BaseVar] = polynomial.NewRationalOne()
	}

	transforms, err := gaussianEliminateDiff(A, G, sys)
	if err != nil {
		return nil, err
	}

	upperSolution, err := solveUpperFromMatrix(A, G, sys.D, sys.BaseVar, sys.Field)
	if err != nil {
		return nil, err
	}

	// Undo transformations in reverse order to recover the original basis.
	for tIdx := len(transforms) - 1; tIdx >= 0; tIdx-- {
		upperSolution = applyTransform(upperSolution, transforms[tIdx])
	}
	return upperSolution, nil
}

// gaussianEliminateDiff performs forward elimination using differential-aware multipliers.
// It records the transformations so that the final solution can be mapped back.
func gaussianEliminateDiff(A [][]*polynomial.RationalFunc, G []*polynomial.RationalFunc, sys *GeneralCoupledSystem) ([]eliminationTransform, error) {
	n := len(A)
	var transforms []eliminationTransform

	for col := 0; col < n; col++ {
		// Find the best pivot in column col (from row col onwards)
		pivotRow := selectBestPivot(A, col, n, sys.Field)

		if pivotRow < 0 {
			// All entries in this column are zero - column is already eliminated
			// This indicates a free variable; we continue without error
			continue
		}

		// Swap rows if needed for better stability
		if pivotRow != col {
			A[col], A[pivotRow] = A[pivotRow], A[col]
			G[col], G[pivotRow] = G[pivotRow], G[col]
			transforms = append(transforms, eliminationTransform{kind: "swap", i: col, j: pivotRow, m: nil})
		}

		for row := col + 1; row < n; row++ {
			if A[row][col] == nil || polynomial.IsZeroInField(A[row][col], sys.Field) {
				continue
			}

			m, err := solveEliminationMultiplier(A, col, row, sys)
			if err != nil {
				return nil, err
			}

			applyGaugeTransform(A, G, col, row, m, sys.D)
			// Explicitly zero out the eliminated position to keep the matrix clean.
			A[row][col] = polynomial.NewRationalZero()
			transforms = append(transforms, eliminationTransform{kind: "gauge", i: row, j: col, m: m})
		}
	}

	return transforms, nil
}

// selectBestPivot finds the best pivot row for column col.
// Prefers entries with:
// 1. Non-zero values
// 2. Simpler rational functions (lower total degree)
// 3. Constant entries if possible
// Returns -1 if all entries in the column (from col onwards) are zero.
func selectBestPivot(A [][]*polynomial.RationalFunc, col, n int, field *polynomial.DifferentialField) int {
	bestRow := -1
	bestScore := -1

	for row := col; row < n; row++ {
		entry := A[row][col]
		if entry == nil || polynomial.IsZeroInField(entry, field) {
			continue
		}

		score := pivotScore(entry, field)
		if bestRow < 0 || score > bestScore {
			bestRow = row
			bestScore = score
		}
	}

	return bestRow
}

// pivotScore assigns a score to a pivot entry. Higher is better.
// Constants get highest score, then low-degree polynomials.
func pivotScore(r *polynomial.RationalFunc, field *polynomial.DifferentialField) int {
	if r == nil || polynomial.IsZeroInField(r, field) {
		return -1
	}

	// Constants are best (score 1000)
	if polynomial.IsConstantInField(r, field) {
		return 1000
	}

	// Score inversely proportional to total degree
	numDeg := 0
	denDeg := 0
	if r.Num != nil {
		numDeg = r.Num.Degree()
	}
	if r.Den != nil {
		denDeg = r.Den.Degree()
	}
	totalDeg := numDeg + denDeg

	// Higher score for lower degree (max reasonable degree is ~20)
	return 100 - totalDeg
}

// solveEliminationMultiplier solves D(m) + (a_kk - a_jj) m = -a_kj for the elimination multiplier.
func solveEliminationMultiplier(A [][]*polynomial.RationalFunc, pivot, row int, sys *GeneralCoupledSystem) (*polynomial.RationalFunc, error) {
	aDiagPivot := valueOrZero(A[pivot][pivot])
	aDiagRow := valueOrZero(A[row][row])
	f := aDiagRow.Sub(aDiagPivot) // a_kk - a_jj
	g := valueOrZero(A[row][pivot]).Neg()

	m, ok, err := polynomial.RischDEGeneralFromRF(f, g, sys.D, sys.Field, sys.BaseVar)
	if err != nil {
		if polynomial.IsZeroInField(f, sys.Field) {
			return integrateRHS(g, sys.D, sys.BaseVar, sys.Field)
		}
		return nil, err
	}

	if !ok || m == nil {
		// Fallback to algebraic elimination (Phase 1) when the differential equation has no solution.
		pivotCoeff := valueOrZero(A[pivot][pivot])
		if polynomial.IsZeroInField(pivotCoeff, sys.Field) {
			if polynomial.IsZeroInField(f, sys.Field) {
				return integrateRHS(g, sys.D, sys.BaseVar, sys.Field)
			}
			return nil, fmt.Errorf("GeneralCoupledSystem: unable to eliminate entry (%d,%d); zero pivot and no differential multiplier", row, pivot)
		}
		m = valueOrZero(A[row][pivot]).Div(pivotCoeff)
	}

	return m, nil
}

// applyGaugeTransform applies S = I + m E_{k,j} to the system (basis change).
// For the equation D(H) + A H = G, the transformed matrix is:
// A' = S^{-1}(A S + D(S)), G' = S^{-1} G, with S^{-1} = I - m E.
func applyGaugeTransform(A [][]*polynomial.RationalFunc, G []*polynomial.RationalFunc, j, k int, m *polynomial.RationalFunc, D *polynomial.DiffOperator) {
	n := len(A)
	if m == nil || m.IsZero() {
		return
	}

	// A S: column j gains m * column k.
	for r := 0; r < n; r++ {
		colK := valueOrZero(A[r][k])
		if colK.IsZero() {
			continue
		}
		A[r][j] = valueOrZero(A[r][j]).Add(m.Mul(colK))
	}

	// + D(S): only affects position (k, j).
	dm := D.DerivRationalFunc(m)
	if dm != nil && !dm.IsZero() {
		A[k][j] = valueOrZero(A[k][j]).Add(dm)
	}

	// Left multiply by S^{-1}: row k = row k - m * row j.
	for c := 0; c < n; c++ {
		rowVal := valueOrZero(A[k][c])
		rowJ := valueOrZero(A[j][c])
		A[k][c] = rowVal.Sub(m.Mul(rowJ))
	}

	// Transform RHS: G' = G - m * e_k(e_j^T G) = G - m * G_j at row k.
	if j < len(G) && k < len(G) {
		G[k] = valueOrZero(G[k]).Sub(m.Mul(valueOrZero(G[j])))
	}
}

// solveUpperFromMatrix mirrors solveUpperTriangularSystem but operates on a matrix/vector pair.
func solveUpperFromMatrix(A [][]*polynomial.RationalFunc, G []*polynomial.RationalFunc, D *polynomial.DiffOperator, baseVar string, field *polynomial.DifferentialField) ([]*polynomial.RationalFunc, error) {
	n := len(A)
	sol := make([]*polynomial.RationalFunc, n)

	for idx := n - 1; idx >= 0; idx-- {
		rhs := polynomial.NewRationalZero()
		if idx < len(G) && G[idx] != nil {
			rhs = G[idx]
		}
		for j := idx + 1; j < n; j++ {
			if A[idx][j] != nil && !polynomial.IsZeroInField(A[idx][j], field) && sol[j] != nil {
				rhs = rhs.Sub(A[idx][j].Mul(sol[j]))
			}
		}

		a := valueOrZero(A[idx][idx])
		res, ok, err := polynomial.RischDEGeneralFromRF(a, rhs, D, field, baseVar)
		if err != nil {
			if polynomial.IsZeroInField(a, field) {
				integrated, intErr := integrateRHS(rhs, D, baseVar, field)
				if intErr != nil {
					return nil, fmt.Errorf("GeneralCoupledSystem: integration fallback failed for index %d: %w", idx, intErr)
				}
				sol[idx] = integrated
				continue
			}
			return nil, err
		}
		if !ok || res == nil {
			if polynomial.IsZeroInField(a, field) {
				integrated, intErr := integrateRHS(rhs, D, baseVar, field)
				if intErr != nil {
					return nil, fmt.Errorf("GeneralCoupledSystem: integration fallback failed for index %d: %w", idx, intErr)
				}
				sol[idx] = integrated
				continue
			}
			return nil, fmt.Errorf("GeneralCoupledSystem: no solution for index %d during back substitution", idx)
		}
		sol[idx] = res
	}

	return sol, nil
}

// integrateRHS solves D(y) = rhs using the provided derivation.
func integrateRHS(rhs *polynomial.RationalFunc, D *polynomial.DiffOperator, baseVar string, field *polynomial.DifferentialField) (*polynomial.RationalFunc, error) {
	num := polynomial.RationalFuncToPolyOverField(rhs, baseVar)
	den := polynomial.NewPolyOverFieldConst(polynomial.NewRationalOne())

	if field == nil {
		field = polynomial.NewDifferentialField(baseVar)
		for v, dv := range D.VarDeriv {
			field.DerivOp.VarDeriv[v] = dv
		}
	}

	res, err := polynomial.Integrate(num, den, field)
	if err != nil {
		return nil, err
	}
	if res.RationalPartDen != nil && !res.RationalPartDen.IsOne() {
		return nil, fmt.Errorf("non-polynomial denominator in integration result")
	}
	return polynomial.NewRationalFunc(res.RationalPartNum.ToPolyMV(), res.RationalPartDen.ToPolyMV()), nil
}

// applyTransform maps a solution vector through a recorded elimination transform.
func applyTransform(vec []*polynomial.RationalFunc, t eliminationTransform) []*polynomial.RationalFunc {
	switch t.kind {
	case "swap":
		if t.i < len(vec) && t.j < len(vec) {
			vec[t.i], vec[t.j] = vec[t.j], vec[t.i]
		}
	case "gauge":
		if t.i < len(vec) && t.j < len(vec) {
			m := valueOrZero(t.m)
			vec[t.i] = valueOrZero(vec[t.i]).Add(m.Mul(valueOrZero(vec[t.j])))
		}
	}
	return vec
}

// Utility helpers
func valueOrZero(r *polynomial.RationalFunc) *polynomial.RationalFunc {
	if r == nil {
		return polynomial.NewRationalZero()
	}
	return r
}

func copyMatrix(A [][]*polynomial.RationalFunc) [][]*polynomial.RationalFunc {
	if A == nil {
		return nil
	}
	out := make([][]*polynomial.RationalFunc, len(A))
	for i := range A {
		out[i] = make([]*polynomial.RationalFunc, len(A[i]))
		copy(out[i], A[i])
	}
	return out
}

func copyVector(G []*polynomial.RationalFunc, n int) []*polynomial.RationalFunc {
	out := make([]*polynomial.RationalFunc, n)
	for i := 0; i < n; i++ {
		if G != nil && i < len(G) && G[i] != nil {
			out[i] = G[i]
		} else {
			out[i] = polynomial.NewRationalZero()
		}
	}
	return out
}

// partialDerivativePolyOverField computes ∂p/∂variable, applying the DiffOperator
// to coefficient rational functions. Supports the cases p.Var == variable (monomial
// derivative) and p.Var != variable (differentiate coefficients only).
func partialDerivativePolyOverField(p *polynomial.PolyOverField, variable string, D *polynomial.DiffOperator) *polynomial.PolyOverField {
	if p == nil || p.IsZero() {
		return polynomial.NewPolyOverFieldZero()
	}
	if D == nil {
		D = &polynomial.DiffOperator{VarDeriv: map[string]*polynomial.RationalFunc{}}
	}

	res := polynomial.NewPolyOverFieldZero()
	// Differentiate coefficients only when the partial variable is not the polynomial variable.
	// For ∂/∂p.Var, coefficients are treated as constants.
	if p.Var != variable {
		if p.Const != nil {
			dc := D.DerivRationalFunc(p.Const)
			if dc != nil && !dc.IsZero() {
				res = res.Add(polynomial.NewPolyOverFieldConst(dc))
			}
		}
		for t := p.Head; t != nil; t = t.Next {
			dc := D.DerivRationalFunc(t.Coeff)
			if dc != nil && !dc.IsZero() {
				res = res.Add(polynomial.NewPolyOverFieldMonomial(p.Var, dc, t.Exp))
			}
		}
	}
	if p.Var == variable {
		for t := p.Head; t != nil; t = t.Next {
			if t.Exp > 0 && t.Coeff != nil && !t.Coeff.IsZero() {
				expRat := big.NewRat(int64(t.Exp), 1)
				coef := t.Coeff.Mul(polynomial.NewRationalConst(expRat))
				res = res.Add(polynomial.NewPolyOverFieldMonomial(p.Var, coef, t.Exp-1))
			}
		}
	}
	return res
}
