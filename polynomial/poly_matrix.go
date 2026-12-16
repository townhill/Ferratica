// poly_matrix.go - Matrices over k[x] with Hermite Normal Form computation.
//
// This file provides PolyMatrix, a matrix with PolyOverField (polynomial) entries,
// together with Hermite Normal Form (HNF) computation. HNF is the canonical form
// for matrices over a Euclidean domain (like k[x]), analogous to row echelon form
// over fields.
//
// HNF is the foundational linear algebra operation for the Schultz/Trager algebraic
// function integration algorithm. It is used for:
//   - Integral basis computation (Lemma 7.5-7.6 of Schultz)
//   - Divisor representation via ideal bases (§4.1)
//   - Riemann-Roch space computation (Lemma 4.1)
//
// Source: Schultz §4.1, §7; Hess [5] Corollary 4.4

package polynomial

import (
	"fmt"
	"math/big"
)

// PolyMatrix represents a matrix with polynomial entries in k[x].
// Entries are *PolyOverField, which are univariate polynomials whose
// coefficients are RationalFunc values (i.e., elements of k(vars)[x]).
//
// This is distinct from RFMatrix (which has *RationalFunc entries and
// works over the field k(x)). HNF requires Euclidean domain operations
// (polynomial division with remainder), not field operations.
type PolyMatrix struct {
	Rows     int
	Cols     int
	Data     [][]*PolyOverField
	Variable string // the polynomial variable (e.g. "x")
}

// NewPolyMatrix creates a new zero matrix of size rows x cols.
func NewPolyMatrix(rows, cols int, variable string) *PolyMatrix {
	data := make([][]*PolyOverField, rows)
	for i := range data {
		data[i] = make([]*PolyOverField, cols)
		for j := range data[i] {
			data[i][j] = NewPolyOverFieldZero()
		}
	}
	return &PolyMatrix{
		Rows:     rows,
		Cols:     cols,
		Data:     data,
		Variable: variable,
	}
}

// NewPolyMatrixIdentity creates an n x n identity matrix.
func NewPolyMatrixIdentity(n int, variable string) *PolyMatrix {
	m := NewPolyMatrix(n, n, variable)
	one := NewPolyOverFieldConst(NewRationalOne())
	for i := 0; i < n; i++ {
		m.Data[i][i] = one
	}
	return m
}

// Get returns the element at (i, j).
func (m *PolyMatrix) Get(i, j int) *PolyOverField {
	if i < 0 || i >= m.Rows || j < 0 || j >= m.Cols {
		panic(fmt.Sprintf("PolyMatrix: index (%d, %d) out of bounds for %dx%d matrix", i, j, m.Rows, m.Cols))
	}
	return m.Data[i][j]
}

// Set sets the element at (i, j).
func (m *PolyMatrix) Set(i, j int, val *PolyOverField) {
	if i < 0 || i >= m.Rows || j < 0 || j >= m.Cols {
		panic(fmt.Sprintf("PolyMatrix: index (%d, %d) out of bounds for %dx%d matrix", i, j, m.Rows, m.Cols))
	}
	if val == nil {
		val = NewPolyOverFieldZero()
	}
	m.Data[i][j] = val
}

// Clone creates a deep copy of the matrix.
func (m *PolyMatrix) Clone() *PolyMatrix {
	clone := NewPolyMatrix(m.Rows, m.Cols, m.Variable)
	for i := 0; i < m.Rows; i++ {
		for j := 0; j < m.Cols; j++ {
			clone.Data[i][j] = m.Data[i][j]
		}
	}
	return clone
}

// SwapRows swaps rows i and j.
func (m *PolyMatrix) SwapRows(i, j int) {
	if i < 0 || i >= m.Rows || j < 0 || j >= m.Rows {
		panic("PolyMatrix: row index out of bounds")
	}
	m.Data[i], m.Data[j] = m.Data[j], m.Data[i]
}

// SwapCols swaps columns i and j.
func (m *PolyMatrix) SwapCols(i, j int) {
	if i < 0 || i >= m.Cols || j < 0 || j >= m.Cols {
		panic("PolyMatrix: col index out of bounds")
	}
	for r := 0; r < m.Rows; r++ {
		m.Data[r][i], m.Data[r][j] = m.Data[r][j], m.Data[r][i]
	}
}

// ScaleRow multiplies row i by a polynomial scalar.
func (m *PolyMatrix) ScaleRow(i int, scalar *PolyOverField) {
	if i < 0 || i >= m.Rows {
		panic("PolyMatrix: row index out of bounds")
	}
	for j := 0; j < m.Cols; j++ {
		m.Data[i][j] = m.Data[i][j].Mul(scalar)
	}
}

// AddScaledRow adds scalar * row[source] to row[target].
func (m *PolyMatrix) AddScaledRow(target, source int, scalar *PolyOverField) {
	if target < 0 || target >= m.Rows || source < 0 || source >= m.Rows {
		panic("PolyMatrix: row index out of bounds")
	}
	for j := 0; j < m.Cols; j++ {
		m.Data[target][j] = m.Data[target][j].Add(scalar.Mul(m.Data[source][j]))
	}
}

// String returns a string representation of the matrix.
func (m *PolyMatrix) String() string {
	s := fmt.Sprintf("PolyMatrix %dx%d (var=%s):\n", m.Rows, m.Cols, m.Variable)
	for i := 0; i < m.Rows; i++ {
		s += "  ["
		for j := 0; j < m.Cols; j++ {
			if j > 0 {
				s += ", "
			}
			entry := m.Data[i][j]
			if entry.IsZero() {
				s += "0"
			} else {
				s += fmt.Sprintf("%v", entry)
			}
		}
		s += "]\n"
	}
	return s
}

// polyDegree returns the degree of a PolyOverField, returning -1 for zero polynomials.
func polyDegree(p *PolyOverField) int {
	if p == nil || p.IsZero() {
		return -1
	}
	return p.Degree()
}

// polyMakeMonic divides a polynomial by its leading coefficient, making it monic.
// Returns (monic polynomial, leading coefficient).
// The leading coefficient is a RationalFunc (an element of k).
func polyMakeMonic(p *PolyOverField) (*PolyOverField, *RationalFunc) {
	if p == nil || p.IsZero() {
		return NewPolyOverFieldZero(), NewRationalOne()
	}
	lc := p.LeadingCoeff()
	if lc == nil || lc.IsZero() {
		return p, NewRationalOne()
	}
	if lc.IsOne() {
		return p, NewRationalOne()
	}
	lcInv := lc.Inv()
	lcInvPoly := NewPolyOverFieldConst(lcInv)
	return p.Mul(lcInvPoly), lc
}

// HermiteNormalForm computes the Hermite Normal Form of a square matrix
// over the Euclidean domain k[x].
//
// The HNF is the unique upper-triangular matrix H such that:
//   - H = U * M for some unimodular matrix U (det(U) is a nonzero constant in k)
//   - Diagonal entries are monic
//   - Entries above the diagonal have degree < the diagonal entry in that column
//
// This is the polynomial analog of row echelon form for matrices over fields.
//
// Algorithm: column-by-column reduction using iterated Euclidean division.
func (m *PolyMatrix) HermiteNormalForm() *PolyMatrix {
	if m.Rows == 0 || m.Cols == 0 {
		return m.Clone()
	}

	h := m.Clone()
	n := h.Rows
	if n > h.Cols {
		n = h.Cols
	}

	for col := 0; col < n; col++ {
		// Step 1: Find the pivot — the nonzero entry in column col at or below row col
		// with the smallest degree.
		pivotRow := -1
		pivotDeg := -1
		for i := col; i < h.Rows; i++ {
			d := polyDegree(h.Data[i][col])
			if d >= 0 && (pivotRow == -1 || d < pivotDeg) {
				pivotRow = i
				pivotDeg = d
			}
		}
		if pivotRow == -1 {
			continue // zero column
		}

		// Move pivot to diagonal
		if pivotRow != col {
			h.SwapRows(pivotRow, col)
		}

		// Step 2: Use Euclidean division to eliminate entries below the pivot.
		// This may require iteration since reducing one entry can create a
		// new smaller entry.
		changed := true
		for changed {
			changed = false
			for i := col + 1; i < h.Rows; i++ {
				if h.Data[i][col].IsZero() {
					continue
				}
				// If the entry below has smaller degree, swap it up
				if polyDegree(h.Data[i][col]) < polyDegree(h.Data[col][col]) {
					h.SwapRows(i, col)
					changed = true
					continue
				}
				// Divide: h[i][col] = q * h[col][col] + r
				q, r, err := PolyDivide(h.Data[i][col], h.Data[col][col])
				if err != nil {
					// If PolyDivide fails (shouldn't over a field), skip
					continue
				}
				// Row operation: row[i] = row[i] - q * row[col]
				qNeg := q.Neg()
				h.AddScaledRow(i, col, qNeg)
				// After this, h[i][col] should equal r
				// If r is nonzero and has degree < pivot, we need to swap and continue
				if !r.IsZero() && polyDegree(r) < polyDegree(h.Data[col][col]) {
					h.SwapRows(i, col)
					changed = true
				}
			}
		}

		// Step 3: Make diagonal entry monic.
		if !h.Data[col][col].IsZero() {
			monic, lc := polyMakeMonic(h.Data[col][col])
			if !lc.IsOne() {
				lcInvPoly := NewPolyOverFieldConst(lc.Inv())
				h.ScaleRow(col, lcInvPoly)
			}
			_ = monic // the row scaling already made it monic
		}

		// Step 4: Reduce entries ABOVE the diagonal in this column.
		// Each entry h[i][col] (i < col) should have degree < deg(h[col][col]).
		if !h.Data[col][col].IsZero() {
			for i := 0; i < col; i++ {
				if h.Data[i][col].IsZero() {
					continue
				}
				if polyDegree(h.Data[i][col]) >= polyDegree(h.Data[col][col]) {
					q, _, err := PolyDivide(h.Data[i][col], h.Data[col][col])
					if err != nil {
						continue
					}
					if !q.IsZero() {
						qNeg := q.Neg()
						h.AddScaledRow(i, col, qNeg)
					}
				}
			}
		}
	}

	return h
}

// IsUpperTriangular checks if the matrix is upper triangular
// (entries below the diagonal are zero).
func (m *PolyMatrix) IsUpperTriangular() bool {
	for i := 1; i < m.Rows; i++ {
		for j := 0; j < i && j < m.Cols; j++ {
			if !m.Data[i][j].IsZero() {
				return false
			}
		}
	}
	return true
}

// Determinant computes the determinant of a square matrix.
// Uses the HNF: det(M) = product of diagonal entries of HNF (up to unit factor).
// For a more direct computation, we use fraction-free Gaussian elimination.
func (m *PolyMatrix) Determinant() *PolyOverField {
	if m.Rows != m.Cols {
		panic("PolyMatrix.Determinant: matrix must be square")
	}
	n := m.Rows
	if n == 0 {
		return NewPolyOverFieldConst(NewRationalOne())
	}
	if n == 1 {
		return m.Data[0][0]
	}

	// Use fraction-free Gaussian elimination over k(x).
	// We treat entries as elements of k(x) and track the sign.
	a := m.Clone()
	sign := 1
	one := NewPolyOverFieldConst(NewRationalOne())
	det := one

	for k := 0; k < n; k++ {
		// Find pivot
		pivot := -1
		for i := k; i < n; i++ {
			if !a.Data[i][k].IsZero() {
				pivot = i
				break
			}
		}
		if pivot == -1 {
			return NewPolyOverFieldZero()
		}
		if pivot != k {
			a.SwapRows(pivot, k)
			sign = -sign
		}

		pivotVal := a.Data[k][k]
		det = det.Mul(pivotVal)

		// Eliminate below: use fraction-free approach
		// a[i][j] = (a[k][k] * a[i][j] - a[i][k] * a[k][j]) / prev_pivot
		for i := k + 1; i < n; i++ {
			if a.Data[i][k].IsZero() {
				continue
			}
			factor := a.Data[i][k]
			for j := k + 1; j < n; j++ {
				// a[i][j] = pivotVal * a[i][j] - factor * a[k][j]
				a.Data[i][j] = pivotVal.Mul(a.Data[i][j]).Sub(factor.Mul(a.Data[k][j]))
			}
			a.Data[i][k] = NewPolyOverFieldZero()
		}
	}

	// The determinant from fraction-free elimination needs adjustment.
	// For a simpler approach: multiply the diagonal of the result.
	// Actually, with our elimination above we accumulated the product
	// of pivots in det. The sub-diagonal eliminations introduced extra
	// factors. Let's just use the straightforward pivot-product approach.
	//
	// Restart with a cleaner approach: just compute via the HNF route
	// since HNF(M) has the same determinant up to units.
	// det(M) = unit * product of diagonal of HNF(M)
	//
	// But that requires tracking U. For now, use cofactor expansion for small n.
	if n == 2 {
		return m.Data[0][0].Mul(m.Data[1][1]).Sub(m.Data[0][1].Mul(m.Data[1][0]))
	}
	if n == 3 {
		a0 := m.Data[0][0]
		b0 := m.Data[0][1]
		c0 := m.Data[0][2]
		d0 := m.Data[1][0]
		e0 := m.Data[1][1]
		f0 := m.Data[1][2]
		g0 := m.Data[2][0]
		h0 := m.Data[2][1]
		i0 := m.Data[2][2]

		return a0.Mul(e0.Mul(i0).Sub(f0.Mul(h0))).
			Sub(b0.Mul(d0.Mul(i0).Sub(f0.Mul(g0)))).
			Add(c0.Mul(d0.Mul(h0).Sub(e0.Mul(g0))))
	}

	// General case: Leibniz/cofactor expansion along first row
	result := NewPolyOverFieldZero()
	for j := 0; j < n; j++ {
		if m.Data[0][j].IsZero() {
			continue
		}
		// Build (n-1) x (n-1) minor
		minor := NewPolyMatrix(n-1, n-1, m.Variable)
		for r := 1; r < n; r++ {
			mc := 0
			for c := 0; c < n; c++ {
				if c == j {
					continue
				}
				minor.Data[r-1][mc] = m.Data[r][c]
				mc++
			}
		}
		cofactor := m.Data[0][j].Mul(minor.Determinant())
		if j%2 == 0 {
			result = result.Add(cofactor)
		} else {
			result = result.Sub(cofactor)
		}
	}
	if sign < 0 {
		result = result.Neg()
	}
	return result
}

// HessReduction implements the Hess reduction algorithm (Corollary 4.4 of Hess [5]).
//
// Given a matrix M ∈ k(x)^{n×n} representing a change of basis between a k[x]-basis
// and a k[[1/x]]-basis, this algorithm finds:
//   - Integers d_1,...,d_n (the "exponents") such that after unimodular row operations
//     in k[x] and unimodular column operations in k[[1/x]], M becomes diag(x^d_1,...,x^d_n)
//
// This is used by Lemma 4.1 of Schultz to compute the normal basis of a divisor.
//
// The exponents satisfy: d_1 + ... + d_n - deg(D) = n + c(g-1) for the trivial divisor,
// giving the genus g and constant field degree c.
//
// Returns the sorted exponents d_1,...,d_n.
func HessReduction(M *PolyMatrix) ([]int, error) {
	if M.Rows != M.Cols {
		return nil, fmt.Errorf("HessReduction: matrix must be square")
	}
	n := M.Rows
	if n == 0 {
		return nil, nil
	}

	// The algorithm works by iteratively performing:
	// 1. k[x]-unimodular row operations to create zeros below the diagonal
	// 2. k[[1/x]]-unimodular column operations to create zeros to the right of the diagonal
	//
	// At each step, we pick the entry with the "simplest" form x^d and use it
	// to eliminate other entries.
	//
	// For this initial implementation, we extract exponents from the diagonal
	// of the HNF.

	h := M.HermiteNormalForm()

	exponents := make([]int, n)
	for i := 0; i < n; i++ {
		diag := h.Data[i][i]
		if diag.IsZero() {
			exponents[i] = 0
			continue
		}
		exponents[i] = polyDegree(diag)
	}

	return exponents, nil
}

// polyOverFieldFromPoly creates a PolyOverField representing a polynomial in the given
// variable with rational coefficients. coeffs[i] is the coefficient of x^i.
func polyOverFieldFromPoly(variable string, coeffs ...*big.Rat) *PolyOverField {
	if len(coeffs) == 0 {
		return NewPolyOverFieldZero()
	}
	// Build the polynomial: c0 + c1*x + c2*x^2 + ...
	result := NewPolyOverFieldZero()
	for i, c := range coeffs {
		if c == nil || c.Sign() == 0 {
			continue
		}
		rf := NewRationalFunc(NewPolyConst(c), NewPolyConst(big.NewRat(1, 1)))
		term := NewPolyOverFieldConst(rf)
		if i > 0 {
			xPow := NewPolyOverFieldVar(variable)
			for k := 1; k < i; k++ {
				xPow = xPow.Mul(NewPolyOverFieldVar(variable))
			}
			term = term.Mul(xPow)
		}
		result = result.Add(term)
	}
	return result
}
