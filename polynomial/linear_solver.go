package polynomial

import (
	"errors"
	"fmt"
	"math/big"
)

// errBigRatSystemInconsistent is what SolveLinearSystemBigRat returns when the system has no
// solution. It is a sentinel (same text as before) so a caller can tell "proved inconsistent"
// from a malformed-input error with errors.Is instead of matching message text.
var errBigRatSystemInconsistent = errors.New("inconsistent system (no solution)")

// RFMatrix represents a matrix with entries that are RationalFunc values.
// Used for solving linear systems in the parametric Risch DE algorithm.
type RFMatrix struct {
	Rows int
	Cols int
	Data [][]*RationalFunc
}

// NewRFMatrix creates a new zero matrix of size rows x cols.
func NewRFMatrix(rows, cols int) *RFMatrix {
	if rows <= 0 || cols <= 0 {
		return &RFMatrix{Rows: 0, Cols: 0, Data: nil}
	}
	data := make([][]*RationalFunc, rows)
	for i := range data {
		data[i] = make([]*RationalFunc, cols)
		for j := range data[i] {
			data[i][j] = rationalZero
		}
	}
	return &RFMatrix{
		Rows: rows,
		Cols: cols,
		Data: data,
	}
}

// Set sets the element at (i, j).
func (m *RFMatrix) Set(i, j int, val *RationalFunc) {
	if i < 0 || i >= m.Rows || j < 0 || j >= m.Cols {
		panic(fmt.Sprintf("RFMatrix: index (%d, %d) out of bounds for %dx%d matrix", i, j, m.Rows, m.Cols))
	}
	if val == nil {
		val = rationalZero
	}
	m.Data[i][j] = val
}

// Get returns the element at (i, j).
func (m *RFMatrix) Get(i, j int) *RationalFunc {
	if i < 0 || i >= m.Rows || j < 0 || j >= m.Cols {
		panic(fmt.Sprintf("RFMatrix: index (%d, %d) out of bounds for %dx%d matrix", i, j, m.Rows, m.Cols))
	}
	if m.Data[i][j] == nil {
		return rationalZero
	}
	return m.Data[i][j]
}

// Clone creates a deep copy of the matrix.
func (m *RFMatrix) Clone() *RFMatrix {
	clone := NewRFMatrix(m.Rows, m.Cols)
	for i := 0; i < m.Rows; i++ {
		for j := 0; j < m.Cols; j++ {
			clone.Data[i][j] = m.Data[i][j]
		}
	}
	return clone
}

// SwapRows swaps rows i and j.
func (m *RFMatrix) SwapRows(i, j int) {
	if i < 0 || i >= m.Rows || j < 0 || j >= m.Rows {
		panic("RFMatrix: row index out of bounds")
	}
	m.Data[i], m.Data[j] = m.Data[j], m.Data[i]
}

// ScaleRow multiplies row i by scalar s.
func (m *RFMatrix) ScaleRow(i int, s *RationalFunc) {
	if i < 0 || i >= m.Rows {
		panic("RFMatrix: row index out of bounds")
	}
	for j := 0; j < m.Cols; j++ {
		m.Data[i][j] = m.Data[i][j].Mul(s)
	}
}

// AddScaledRow adds s * row[source] to row[target].
func (m *RFMatrix) AddScaledRow(target, source int, s *RationalFunc) {
	if target < 0 || target >= m.Rows || source < 0 || source >= m.Rows {
		panic("RFMatrix: row index out of bounds")
	}
	for j := 0; j < m.Cols; j++ {
		term := m.Data[source][j].Mul(s)
		m.Data[target][j] = m.Data[target][j].Add(term)
	}
}

// String returns a string representation of the matrix.
func (m *RFMatrix) String() string {
	s := ""
	for i := 0; i < m.Rows; i++ {
		s += "[ "
		for j := 0; j < m.Cols; j++ {
			entry := m.Data[i][j]
			if entry == nil || entry.IsZero() {
				s += "0 "
			} else {
				s += fmt.Sprintf("%s ", entry.String())
			}
		}
		s += "]\n"
	}
	return s
}

// SolveLinearSystemAugmented solves the linear system represented by an augmented matrix [M | b].
// The matrix has dimensions m rows × (n+1) cols, where M is m×n and b is m×1.
// Returns the solution vector x of length n such that M*x = b.
//
// The algorithm uses Gauss-Jordan elimination to reduce to row-echelon form.
// It handles:
//   - Square systems (m = n)
//   - Over-determined systems (m > n): returns error if inconsistent
//   - Under-determined systems (m < n): finds a particular solution if one exists
//
// Returns (nil, error) if no solution exists.
func SolveLinearSystemAugmented(aug *RFMatrix) ([]*RationalFunc, error) {
	if aug == nil || aug.Rows == 0 || aug.Cols < 2 {
		return nil, fmt.Errorf("SolveLinearSystem: invalid augmented matrix")
	}

	m := aug.Rows     // number of equations
	n := aug.Cols - 1 // number of unknowns

	// Work on a copy to avoid modifying the input
	work := aug.Clone()

	// Forward elimination: reduce to row-echelon form
	pivotRow := 0
	pivotCols := make([]int, n) // track which column is the pivot for each row
	for i := range pivotCols {
		pivotCols[i] = -1
	}

	for col := 0; col < n && pivotRow < m; col++ {
		// Find a non-zero pivot in this column
		pivotIdx := -1
		for i := pivotRow; i < m; i++ {
			if !work.Get(i, col).IsZero() {
				pivotIdx = i
				break
			}
		}

		if pivotIdx == -1 {
			// No pivot in this column, continue to next
			continue
		}

		// Swap to bring pivot to current row
		if pivotIdx != pivotRow {
			work.SwapRows(pivotRow, pivotIdx)
		}

		// Scale pivot row so pivot = 1
		pivotVal := work.Get(pivotRow, col)
		pivotInv := pivotVal.Inv()
		work.ScaleRow(pivotRow, pivotInv)

		// Eliminate this column in all other rows
		for i := 0; i < m; i++ {
			if i != pivotRow && !work.Get(i, col).IsZero() {
				factor := work.Get(i, col).Neg()
				work.AddScaledRow(i, pivotRow, factor)
			}
		}

		pivotCols[col] = pivotRow
		pivotRow++
	}

	// Check for inconsistency: any row of the form [0 0 ... 0 | c] with c != 0
	for i := 0; i < m; i++ {
		allZero := true
		for j := 0; j < n; j++ {
			if !work.Get(i, j).IsZero() {
				allZero = false
				break
			}
		}
		if allZero && !work.Get(i, n).IsZero() {
			return nil, fmt.Errorf("SolveLinearSystem: inconsistent system (no solution)")
		}
	}

	// Extract solution: for pivot columns, use the RHS; for free variables, use 0
	solution := make([]*RationalFunc, n)
	for j := 0; j < n; j++ {
		solution[j] = rationalZero
	}

	// Go through each column and extract the value from the corresponding pivot row
	for col := 0; col < n; col++ {
		pivRow := pivotCols[col]
		if pivRow >= 0 {
			solution[col] = work.Get(pivRow, n)
		}
		// else: free variable, left as 0
	}

	return solution, nil
}

// SolveLinearSystemAugmentedBareiss solves a square augmented system [A | b] over
// RationalFunc using fraction-free Bareiss elimination followed by back substitution.
//
// Ordinary Gauss-Jordan elimination divides by every pivot immediately. For polynomial
// rational functions that repeatedly cross-multiplies pivot denominators and creates
// removable factors long before the final simplification. Bareiss instead uses
//
//	a'_{ij} = (p*a_{ij} - a_{ik}*a_{kj}) / p_prev,
//
// where Sylvester's identity guarantees exact division by the previous pivot. Thus each
// intermediate is a minor of the original augmented matrix and its degree grows
// additively. This is the appropriate exact solver for multiplication matrices over Q(x).
// RFNormalizer canonicalizes a coefficient. A nil normalizer means the identity.
//
// It exists so that fraction-free elimination can be run over a coefficient ring with algebraic
// relations. Bareiss keeps entries polynomial, but it cannot know that a generator like c1 is
// ALGEBRAIC: powers c1^2, c1^3, ... accumulate where c1^2 = 3 should collapse them, so entry size
// grows without bound even though the true values stay small. Reducing each entry through the
// coefficient field's normal form after every update is a REPRESENTATION bound and a no-op on
// values.
type RFNormalizer func(*RationalFunc) *RationalFunc

// SolveLinearSystemAugmentedBareiss is the unnormalized form. For a system of polynomials it takes
// the exact-division path described in SolveLinearSystemAugmentedBareissNormalized
// (Ferratica-32hws); the values are those of the historical loop, which remains the
// fallback, and only the REPRESENTATION of a result that used to hit the PolyMVGCD size bailout
// differs (it is now bounded by Cramer's rule).
func SolveLinearSystemAugmentedBareiss(aug *RFMatrix) ([]*RationalFunc, error) {
	return SolveLinearSystemAugmentedBareissNormalized(aug, nil)
}

// SolveLinearSystemAugmentedBareissNormalized is Bareiss elimination with every intermediate
// pushed through norm. Passing nil reproduces SolveLinearSystemAugmentedBareiss byte for byte.
func SolveLinearSystemAugmentedBareissNormalized(aug *RFMatrix, norm RFNormalizer) ([]*RationalFunc, error) {
	return solveLinearSystemAugmentedBareissMetered(aug, norm, nil)
}

// solveLinearSystemAugmentedBareissMetered charges every eliminated entry, every back-substituted
// solution and every residual to meter and stops at the first overrun with
// errPolynomialCoefficientWorkBudget (Ferratica-nsczg). A nil meter is the unmetered solve.
func solveLinearSystemAugmentedBareissMetered(aug *RFMatrix, norm RFNormalizer, meter *fieldWorkMeter) ([]*RationalFunc, error) {
	if aug == nil || aug.Rows <= 0 || aug.Cols != aug.Rows+1 {
		return nil, fmt.Errorf("SolveLinearSystemAugmentedBareiss: expected an n x (n+1) matrix")
	}
	n := aug.Rows
	a := aug.Clone()
	prevPivot := NewRationalOne()

	for k := 0; k < n-1; k++ {
		pivotRow := -1
		for i := k; i < n; i++ {
			entry := a.Get(i, k)
			if entry != nil && !entry.Simplify().IsZero() {
				pivotRow = i
				break
			}
		}
		if pivotRow < 0 {
			return nil, fmt.Errorf("SolveLinearSystemAugmentedBareiss: singular matrix at column %d", k)
		}
		if pivotRow != k {
			a.SwapRows(k, pivotRow)
			// Compensate the row-swap sign so the Bareiss minor identity and exact
			// division by prevPivot remain valid.
			a.ScaleRow(k, NewRationalConst(big.NewRat(-1, 1)))
		}

		pivot := applyRFNorm(norm, a.Get(k, k).Simplify())
		if pivot.IsZero() {
			return nil, fmt.Errorf("SolveLinearSystemAugmentedBareiss: zero pivot at column %d", k)
		}
		for i := k + 1; i < n; i++ {
			aik := a.Get(i, k)
			for j := k + 1; j <= n; j++ {
				if err := meter.chargeBareissUpdate(pivot, a.Get(i, j), aik, a.Get(k, j)); err != nil {
					return nil, err
				}
				combined := pivot.Mul(a.Get(i, j)).Sub(aik.Mul(a.Get(k, j)))
				next := combined
				if k > 0 {
					// Sylvester's identity makes this division exact, so when both operands are
					// polynomials it is done as one (Ferratica-32hws). The Div + Simplify
					// below leans on PolyMVGCD, which answers 1 above maxGCDTermSize counted
					// terms, and the division is then silently NOT performed. Only without a
					// normalizer: with one the entries live modulo algebraic relations and the
					// identity does not hold in the free polynomial ring.
					exact := false
					if norm == nil {
						if quotient, ok := bareissExactQuotient(combined, prevPivot); ok {
							next, exact = quotient, true
						}
					}
					if !exact {
						next = next.Div(prevPivot)
					}
				}
				simplified := next.Simplify()
				a.Set(i, j, applyRFNorm(norm, simplified))
				if err := meter.chargeRF(simplified); err != nil {
					return nil, err
				}
			}
			a.Set(i, k, NewRationalZero())
		}
		prevPivot = pivot
	}

	// Fraction-free back-substitution (Ferratica-32hws), tried BEFORE the loop below, which
	// stays exactly as it was and is the fallback.
	//
	// MEASURED FAILURE. Measured on a 6x6 system with degree-24 polynomial entries, the Bareiss
	// update above came back as a fraction instead of a polynomial: the pivot of step k = 4 was
	// degree 192 over degree 72, and the back-substituted solutions had x-degrees 528/552, 792/816,
	// 1440/1464, 2880/2904 and 5760/5784, where Cramer's rule bounds every numerator and the
	// denominator by 6*24 = 144. The cause is that the division by the previous pivot, which is
	// exact, was performed as Div + Simplify, and Simplify relies on PolyMVGCD, which returns 1 when
	// the two operands together exceed maxGCDTermSize (500) counted terms. Past that size the
	// division is silently NOT done, the matrix stops being polynomial, and back-substitution
	// cross-multiplies denominators at every step.
	//
	// WHY THE DIVISION IS EXACT. Sylvester's identity, quoted in the doc comment of this function:
	// every entry after step k is a (k+2)x(k+2) minor of the original augmented matrix, and the
	// update divides a combination of two minors by the previous pivot, itself a minor. So with
	// polynomial entries every division is a division of polynomials with remainder zero, and
	// PolyMVExactDiv (a real long division, with no term-count bailout, that reports an error when
	// the division is not exact) does it. The forward loop above takes that route whenever both
	// operands are polynomials and there is no normalizer.
	//
	// WHY A COMMON DENOMINATOR. The last pivot is det A, and by Cramer's rule u_i * det A is the
	// determinant of A with column i replaced by b, a polynomial. So with N_i = u_i * det A
	// back-substitution runs entirely in the polynomial ring: N_{n-1} is the last augmented entry,
	// and N_i = (c_i * det A - sum_{j>i} U_ij N_j) / U_ii, an exact division for the same reason.
	// The same common denominator turns the residual check into a POLYNOMIAL identity on the
	// original system, sum_j A_ij N_j = b_i det A, which needs no Simplify and no gcd and so cannot
	// be defeated by the same size bailout.
	//
	// Only without a normalizer: with one the entries live modulo algebraic relations and none of
	// this is an identity in the free polynomial ring. Any failure (a non-polynomial entry, a zero
	// determinant or pivot, an inexact division, a nonzero residual) abandons this path silently, so
	// every error message and behaviour of the loop below is preserved.
	if norm == nil {
		if exact, ok := bareissFractionFreeSolve(aug, a); ok {
			return exact, nil
		}
	}

	solution := make([]*RationalFunc, n)
	for i := n - 1; i >= 0; i-- {
		rhs := a.Get(i, n)
		for j := i + 1; j < n; j++ {
			aij := a.Get(i, j)
			prod := aij.Mul(solution[j])
			next := rhs.Sub(prod)
			rhs = next
		}
		pivot := applyRFNorm(norm, a.Get(i, i).Simplify())
		if pivot.IsZero() {
			return nil, fmt.Errorf("SolveLinearSystemAugmentedBareiss: singular matrix at row %d", i)
		}
		quotient := rhs.Div(pivot)
		simplified := quotient.Simplify()
		solution[i] = applyRFNorm(norm, simplified)
		if err := meter.chargeRF(solution[i]); err != nil {
			return nil, err
		}
	}

	// A fraction-free recurrence is exact only when every division invariant held.
	// Verify against the caller's original matrix before returning a solution.
	for i := 0; i < n; i++ {
		sum := NewRationalZero()
		for j := 0; j < n; j++ {
			sum = sum.Add(aug.Get(i, j).Mul(solution[j]))
		}
		resid := sum.Sub(aug.Get(i, n)).Simplify()
		if err := meter.chargeRF(resid); err != nil {
			return nil, err
		}
		if !applyRFNorm(norm, resid).IsZero() {
			return nil, fmt.Errorf("SolveLinearSystemAugmentedBareiss: residual is nonzero at row %d", i)
		}
	}
	return solution, nil
}

// bareissExactQuotient is the Bareiss update's division by the previous pivot done as an exact
// POLYNOMIAL division, for operands that are both polynomials (denominator exactly 1). It reports
// ok = false, and the caller falls back to RationalFunc division, when either operand has a
// denominator or the division is not exact. The quotient is built without Simplify: it is a
// polynomial, so its denominator is the canonical one (Ferratica-32hws).
func bareissExactQuotient(combined, prevPivot *RationalFunc) (*RationalFunc, bool) {
	if combined == nil || prevPivot == nil || !combined.Den.IsOne() || !prevPivot.Den.IsOne() {
		return nil, false
	}
	quotient, err := PolyMVExactDiv(combined.Num, prevPivot.Num)
	if err != nil {
		return nil, false
	}
	if quotient.IsZero() {
		return rationalZero, true
	}
	return &RationalFunc{Num: quotient, Den: newPolyOneDetached()}, true
}

// bareissFractionFreeSolve back-substitutes the Bareiss-eliminated matrix a over the common
// denominator det = a[n-1][n-1] and verifies the result on the ORIGINAL system aug, entirely in the
// polynomial ring (Ferratica-32hws; the reasoning is at its call site). With N_i = u_i det:
//
//	N[n-1] = a[n-1][n],
//	N[i]   = ( a[i][n] det - sum_{j>i} a[i][j] N[j] ) / a[i][i]      (exact division),
//
// and the check is sum_j aug[i][j] N[j] = aug[i][n] det for every row. It returns ok = false, with
// no side effect, unless every entry of aug and every entry a[i][j] with j >= i is a polynomial
// (denominator exactly 1), det and every pivot are nonzero, every division is exact and every row
// of the check is zero. On success it returns u_i = N_i / det.
func bareissFractionFreeSolve(aug, a *RFMatrix) ([]*RationalFunc, bool) {
	n := aug.Rows
	for i := 0; i < n; i++ {
		for j := 0; j <= n; j++ {
			if !aug.Get(i, j).Den.IsOne() {
				return nil, false
			}
		}
	}
	for i := 0; i < n; i++ {
		for j := i; j <= n; j++ {
			if !a.Get(i, j).Den.IsOne() {
				return nil, false
			}
		}
	}
	det := a.Get(n-1, n-1).Num
	if det.IsZero() {
		return nil, false
	}
	numerators := make([]*PolyMV, n)
	numerators[n-1] = a.Get(n-1, n).Num
	for i := n - 2; i >= 0; i-- {
		pivot := a.Get(i, i).Num
		if pivot.IsZero() {
			return nil, false
		}
		acc := a.Get(i, n).Num.Mul(det)
		for j := i + 1; j < n; j++ {
			acc = acc.Sub(a.Get(i, j).Num.Mul(numerators[j]))
		}
		quotient, err := PolyMVExactDiv(acc, pivot)
		if err != nil {
			return nil, false
		}
		numerators[i] = quotient
	}
	for i := 0; i < n; i++ {
		sum := NewPolyZero()
		for j := 0; j < n; j++ {
			sum = sum.Add(aug.Get(i, j).Num.Mul(numerators[j]))
		}
		if !sum.Sub(aug.Get(i, n).Num.Mul(det)).IsZero() {
			return nil, false
		}
	}
	solution := make([]*RationalFunc, n)
	for i := range solution {
		solution[i] = NewRationalFunc(numerators[i], det)
	}
	return solution, true
}

// SolveLinearSystemAugmentedWithField solves an augmented system using constant-field
// reductions when a DifferentialField is provided. This is required when algebraic
// relations in the constant field can collapse pivots to zero.
//
// Performance: Uses lazy normalization - intermediate values are not simplified during
// elimination to avoid O(n³) expensive GCD operations. Only the final solution is normalized.
func SolveLinearSystemAugmentedWithField(aug *RFMatrix, field *DifferentialField) ([]*RationalFunc, error) {
	return solveLinearSystemAugmentedWithFieldOpt(aug, field, false, nil)
}

// solveLinearSystemAugmentedWithFieldReduced is SolveLinearSystemAugmentedWithField with every
// updated entry reduced modulo the minimal polynomials of the field and the elimination charged to
// meter (Ferratica-6kmsn). Phase 4 of the parallel Risch heuristic is its caller.
//
// Why reduce. The plain elimination does not normalize, so an entry over K = Q(params)(alpha)
// keeps every power of alpha it accumulates, and every zero test re-reduces the whole entry. On the
// 221 x 198 phase-4 system of x^3*(a+i*a*sinh(c+d*x))^(5/2) over Q(a, d)(i), whose entries have at
// most four terms, the entries grew without bound and the solve ran for minutes; reduced, it
// finishes in seconds with entries of at most five terms. Reducing numerator and denominator
// modulo the minimal polynomials (no inversion) changes the representation of an entry, never its
// value in K, so every zero test, and with it every pivot, is the one of the plain elimination.
//
// Why meter. Even reduced, the cost has no bound in the system's size: the entries are rational
// functions of the parameters, and every update cancels a multivariate gcd. The meter is charged
// with the product estimate of every update (chargeRFProduct) before it is formed, the size of
// every entry it produces, the size of every entry it zero-tests, before the test, and the field
// reductions. An overrun is errPolynomialCoefficientWorkBudget, "not decided here", never a
// statement about the system: once the meter has tripped the zero test answers "zero" without
// testing, the loops run out without further work, and the overrun is reported before any
// inconsistency could be. A nil meter accounts nothing and never declines.
func solveLinearSystemAugmentedWithFieldReduced(aug *RFMatrix, field *DifferentialField, meter *fieldWorkMeter) ([]*RationalFunc, error) {
	return solveLinearSystemAugmentedWithFieldOpt(aug, field, true, meter)
}

// solveLinearSystemAugmentedWithFieldOpt is the shared body; reduceEntries = false with a nil meter
// is the historical elimination.
func solveLinearSystemAugmentedWithFieldOpt(aug *RFMatrix, field *DifferentialField, reduceEntries bool, meter *fieldWorkMeter) ([]*RationalFunc, error) {
	if field == nil {
		return SolveLinearSystemAugmented(aug)
	}
	if aug == nil || aug.Rows == 0 || aug.Cols < 2 {
		return nil, fmt.Errorf("SolveLinearSystem: invalid augmented matrix")
	}

	m := aug.Rows     // number of equations
	n := aug.Cols - 1 // number of unknowns

	// normalize is only used for the final solution, not during elimination
	normalize := func(r *RationalFunc) *RationalFunc {
		if r == nil {
			return rationalZero
		}
		// First simplify, then reduce modulo algebraic relations
		simplified := r.Simplify()
		if reduced, err := reduceRationalFuncModuloFieldOpt(simplified, field, false, meter); err == nil && reduced != nil {
			return reduced
		}
		return simplified
	}

	// isZero checks zero modulo field relations - this is cheap compared to full normalization.
	// Once the meter has tripped it answers "zero" without testing, so the loops below run out
	// without further work and the overrun is reported after them.
	isZero := func(r *RationalFunc) bool {
		if meter != nil {
			if meter.chargeRF(r) != nil {
				return true
			}
			return certifyZeroInFieldMetered(r, field, meter)
		}
		return IsZeroInField(r, field)
	}

	// reduce rewrites an updated entry modulo the minimal polynomials (reduceEntries only). A
	// reduction that fails leaves the entry as it was, which is the same element of K.
	reduce := func(r *RationalFunc) *RationalFunc {
		if !reduceEntries || r == nil || r.IsZero() {
			return r
		}
		if reduced, err := reduceRationalFuncModuloFieldOpt(r, field, false, meter); err == nil && reduced != nil {
			return reduced
		}
		return r
	}

	// Work on a copy to avoid modifying the input
	// Note: we do NOT normalize entries here - lazy evaluation
	work := aug.Clone()

	// Forward elimination: reduce to row-echelon form
	pivotRow := 0
	pivotCols := make([]int, n) // track which column is the pivot for each row
	for i := range pivotCols {
		pivotCols[i] = -1
	}

	for col := 0; col < n && pivotRow < m; col++ {
		// Find a non-zero pivot in this column (modulo the field).
		pivotIdx := -1
		for i := pivotRow; i < m; i++ {
			if !isZero(work.Get(i, col)) {
				pivotIdx = i
				break
			}
		}

		if pivotIdx == -1 {
			// No pivot in this column, continue to next
			continue
		}

		// Swap to bring pivot to current row
		if pivotIdx != pivotRow {
			work.SwapRows(pivotRow, pivotIdx)
		}

		// Scale pivot row so pivot = 1
		pivotVal := work.Get(pivotRow, col)
		if isZero(pivotVal) {
			continue
		}
		pivotInv := pivotVal.Inv()
		for j := 0; j < work.Cols; j++ {
			if err := meter.chargeRFProduct(work.Data[pivotRow][j], pivotInv); err != nil {
				return nil, err
			}
			// No gcd normalization during elimination; reduce bounds the degree in the constants.
			work.Data[pivotRow][j] = reduce(work.Data[pivotRow][j].Mul(pivotInv))
			if err := meter.chargeRF(work.Data[pivotRow][j]); err != nil {
				return nil, err
			}
		}

		// Eliminate this column in all other rows
		for i := 0; i < m; i++ {
			if i == pivotRow {
				continue
			}
			if isZero(work.Get(i, col)) {
				continue
			}
			factor := work.Get(i, col).Neg()
			for j := 0; j < work.Cols; j++ {
				if err := meter.chargeRFProduct(work.Data[pivotRow][j], factor); err != nil {
					return nil, err
				}
				term := work.Data[pivotRow][j].Mul(factor)
				if err := meter.chargeRFProduct(work.Data[i][j], term); err != nil {
					return nil, err
				}
				// No gcd normalization during elimination; reduce bounds the degree in the constants.
				work.Data[i][j] = reduce(work.Data[i][j].Add(term))
				if err := meter.chargeRF(work.Data[i][j]); err != nil {
					return nil, err
				}
			}
		}
		if err := meter.err(); err != nil {
			return nil, err
		}

		pivotCols[col] = pivotRow
		pivotRow++
	}
	if err := meter.err(); err != nil {
		return nil, err
	}

	// Check for inconsistency: any row of the form [0 0 ... 0 | c] with c != 0
	for i := 0; i < m; i++ {
		allZero := true
		for j := 0; j < n; j++ {
			if !isZero(work.Get(i, j)) {
				allZero = false
				break
			}
		}
		if allZero && !isZero(work.Get(i, n)) {
			if err := meter.err(); err != nil {
				return nil, err
			}
			return nil, fmt.Errorf("SolveLinearSystem: inconsistent system (no solution)")
		}
	}
	if err := meter.err(); err != nil {
		return nil, err
	}

	// Extract solution: for pivot columns, use the RHS; for free variables, use 0
	// Only normalize here at the very end - this is the O(n) cost instead of O(n³)
	solution := make([]*RationalFunc, n)
	for j := 0; j < n; j++ {
		solution[j] = rationalZero
	}
	for col := 0; col < n; col++ {
		pivRow := pivotCols[col]
		if pivRow >= 0 {
			solution[col] = normalize(work.Get(pivRow, n))
		}
	}
	if err := meter.err(); err != nil {
		return nil, err
	}

	return solution, nil
}

// SolveLinearSystem solves M * x = b for x.
// M is an m×n matrix, b is a vector of length m.
// Returns solution vector x of length n, or error if no solution exists.
func SolveLinearSystem(M *RFMatrix, b []*RationalFunc) ([]*RationalFunc, error) {
	if M == nil || M.Rows == 0 || M.Cols == 0 {
		return nil, fmt.Errorf("SolveLinearSystem: invalid matrix")
	}
	if len(b) != M.Rows {
		return nil, fmt.Errorf("SolveLinearSystem: dimension mismatch (matrix has %d rows, b has %d elements)", M.Rows, len(b))
	}

	// Build augmented matrix [M | b]
	aug := NewRFMatrix(M.Rows, M.Cols+1)
	for i := 0; i < M.Rows; i++ {
		for j := 0; j < M.Cols; j++ {
			aug.Set(i, j, M.Get(i, j))
		}
		if b[i] != nil {
			aug.Set(i, M.Cols, b[i])
		}
	}

	return SolveLinearSystemAugmented(aug)
}

// SolveLinearSystemBigRat solves a linear system with big.Rat coefficients.
// It performs exact Gauss-Jordan elimination directly over ℚ.
//
// M is m×n and b has length m. Returns a particular solution with free
// variables set to 0.
func SolveLinearSystemBigRat(M [][]*big.Rat, b []*big.Rat) ([]*big.Rat, error) {
	rows := len(M)
	if rows == 0 {
		return nil, fmt.Errorf("empty matrix")
	}
	cols := len(M[0])
	if cols == 0 {
		return nil, fmt.Errorf("empty matrix row")
	}
	if len(b) != rows {
		return nil, fmt.Errorf("dimension mismatch: matrix has %d rows, rhs has %d entries", rows, len(b))
	}
	for i := 1; i < rows; i++ {
		if len(M[i]) != cols {
			return nil, fmt.Errorf("ragged matrix: row 0 has %d cols, row %d has %d", cols, i, len(M[i]))
		}
	}

	cloneRat := func(r *big.Rat) *big.Rat {
		if r == nil {
			return new(big.Rat)
		}
		return new(big.Rat).Set(r)
	}

	// Build augmented matrix [M | b].
	aug := make([][]*big.Rat, rows)
	for i := 0; i < rows; i++ {
		aug[i] = make([]*big.Rat, cols+1)
		for j := 0; j < cols; j++ {
			aug[i][j] = cloneRat(M[i][j])
		}
		aug[i][cols] = cloneRat(b[i])
	}

	// Gauss-Jordan elimination to reduced row-echelon form.
	pivotCols := make([]int, cols)
	for i := range pivotCols {
		pivotCols[i] = -1
	}

	pivotRow := 0
	for col := 0; col < cols && pivotRow < rows; col++ {
		pivotIdx := -1
		for i := pivotRow; i < rows; i++ {
			if aug[i][col].Sign() != 0 {
				pivotIdx = i
				break
			}
		}
		if pivotIdx == -1 {
			continue
		}
		if pivotIdx != pivotRow {
			aug[pivotRow], aug[pivotIdx] = aug[pivotIdx], aug[pivotRow]
		}

		pivot := cloneRat(aug[pivotRow][col])
		for j := col; j <= cols; j++ {
			aug[pivotRow][j] = new(big.Rat).Quo(aug[pivotRow][j], pivot)
		}

		for i := 0; i < rows; i++ {
			if i == pivotRow || aug[i][col].Sign() == 0 {
				continue
			}
			factor := cloneRat(aug[i][col])
			for j := col; j <= cols; j++ {
				term := new(big.Rat).Mul(factor, aug[pivotRow][j])
				aug[i][j] = new(big.Rat).Sub(aug[i][j], term)
			}
		}

		pivotCols[col] = pivotRow
		pivotRow++
	}

	// Inconsistency check: [0 ... 0 | c], c != 0.
	for i := 0; i < rows; i++ {
		allZero := true
		for j := 0; j < cols; j++ {
			if aug[i][j].Sign() != 0 {
				allZero = false
				break
			}
		}
		if allZero && aug[i][cols].Sign() != 0 {
			return nil, errBigRatSystemInconsistent
		}
	}

	// Extract a particular solution: free variables = 0.
	solRat := make([]*big.Rat, cols)
	for i := 0; i < cols; i++ {
		solRat[i] = new(big.Rat)
		if pivotCols[i] >= 0 {
			solRat[i] = cloneRat(aug[pivotCols[i]][cols])
		}
	}

	return solRat, nil
}

// InvertRFMatrix computes the inverse of a square RFMatrix using Gauss-Jordan elimination.
func InvertRFMatrix(m *RFMatrix) (*RFMatrix, error) {
	if m == nil || m.Rows != m.Cols || m.Rows == 0 {
		return nil, fmt.Errorf("InvertRFMatrix: matrix must be square and non-empty")
	}

	n := m.Rows

	// Create augmented matrix [M | I]
	aug := NewRFMatrix(n, 2*n)
	for i := 0; i < n; i++ {
		for j := 0; j < n; j++ {
			aug.Set(i, j, m.Get(i, j))
		}
		aug.Set(i, n+i, rationalOne)
	}

	// Perform Gauss-Jordan elimination
	for i := 0; i < n; i++ {
		// Find pivot
		pivotRow := -1
		for r := i; r < n; r++ {
			if !aug.Get(r, i).IsZero() {
				pivotRow = r
				break
			}
		}

		if pivotRow == -1 {
			return nil, fmt.Errorf("InvertRFMatrix: matrix is singular")
		}

		// Swap if necessary
		if pivotRow != i {
			aug.SwapRows(i, pivotRow)
		}

		// Scale pivot row
		pivotInv := aug.Get(i, i).Inv()
		aug.ScaleRow(i, pivotInv)
		for j := 0; j < 2*n; j++ {
			aug.Data[i][j] = aug.Data[i][j].Simplify()
		}

		// Eliminate column
		for r := 0; r < n; r++ {
			if r != i {
				factor := aug.Get(r, i).Neg()
				if !factor.IsZero() {
					aug.AddScaledRow(r, i, factor)
					for j := 0; j < 2*n; j++ {
						aug.Data[r][j] = aug.Data[r][j].Simplify()
					}
				}
			}
		}
	}

	// Extract inverse from right half of augmented matrix
	inv := NewRFMatrix(n, n)
	for i := 0; i < n; i++ {
		for j := 0; j < n; j++ {
			inv.Set(i, j, aug.Get(i, n+j))
		}
	}

	return inv, nil
}

// applyRFNorm runs r through norm when one is supplied.
func applyRFNorm(norm RFNormalizer, r *RationalFunc) *RationalFunc {
	if norm == nil || r == nil {
		return r
	}
	if out := norm(r); out != nil {
		return out
	}
	return r
}
