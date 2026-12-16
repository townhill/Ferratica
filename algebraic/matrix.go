package algebraic

import (
	"ferratica/polynomial"
	"fmt"
)

// Matrix represents a matrix with entries in k(x) (Rational Functions).
// Used for linear algebra operations in the algebraic function field.
type Matrix struct {
	Rows int
	Cols int
	Data [][]*polynomial.RationalFunc
}

// NewMatrix creates a new zero matrix of size rows x cols.
func NewMatrix(rows, cols int) *Matrix {
	data := make([][]*polynomial.RationalFunc, rows)
	for i := range data {
		data[i] = make([]*polynomial.RationalFunc, cols)
		for j := range data[i] {
			data[i][j] = polynomial.NewRationalZero()
		}
	}
	return &Matrix{
		Rows: rows,
		Cols: cols,
		Data: data,
	}
}

// Set sets the element at (i, j).
func (m *Matrix) Set(i, j int, val *polynomial.RationalFunc) {
	if i < 0 || i >= m.Rows || j < 0 || j >= m.Cols {
		panic("matrix index out of bounds")
	}
	m.Data[i][j] = val
}

// Get returns the element at (i, j).
func (m *Matrix) Get(i, j int) *polynomial.RationalFunc {
	if i < 0 || i >= m.Rows || j < 0 || j >= m.Cols {
		panic("matrix index out of bounds")
	}
	return m.Data[i][j]
}

// Mul multiplies two matrices.
func (m *Matrix) Mul(other *Matrix) *Matrix {
	if m.Cols != other.Rows {
		panic("matrix dimension mismatch for multiplication")
	}
	res := NewMatrix(m.Rows, other.Cols)
	for i := 0; i < m.Rows; i++ {
		for j := 0; j < other.Cols; j++ {
			sum := polynomial.NewRationalZero()
			for k := 0; k < m.Cols; k++ {
				// sum += m[i][k] * other[k][j]
				term := m.Data[i][k].Mul(other.Data[k][j])
				sum = sum.Add(term)
			}
			res.Data[i][j] = sum
		}
	}
	return res
}

// Triangulate performs Gaussian elimination to bring the matrix to row-echelon form.
// This is a simplified version over a field k(x).
// For Integral Basis, we might need Hermite Normal Form over k[x], but let's start with this.
func (m *Matrix) Triangulate() {
	pivotRow := 0
	for col := 0; col < m.Cols && pivotRow < m.Rows; col++ {
		// Find pivot
		sel := pivotRow
		for i := pivotRow; i < m.Rows; i++ {
			if !m.Data[i][col].IsZero() {
				sel = i
				break
			}
		}
		if m.Data[sel][col].IsZero() {
			continue
		}

		// Swap rows
		m.Data[pivotRow], m.Data[sel] = m.Data[sel], m.Data[pivotRow]

		// Normalize pivot row
		pivotInv := polynomial.NewRationalOne().Div(m.Data[pivotRow][col])
		for j := col; j < m.Cols; j++ {
			m.Data[pivotRow][j] = m.Data[pivotRow][j].Mul(pivotInv)
		}

		// Eliminate other rows
		for i := 0; i < m.Rows; i++ {
			if i != pivotRow {
				factor := m.Data[i][col]
				for j := col; j < m.Cols; j++ {
					// m[i][j] -= factor * m[pivotRow][j]
					term := factor.Mul(m.Data[pivotRow][j])
					m.Data[i][j] = m.Data[i][j].Sub(term)
				}
			}
		}
		pivotRow++
	}
}

// Determinant computes det(m) using fraction-free Gaussian elimination.
// This treats the entries as living in the field k(x) (RationalFunc), which is
// sufficient for trace/discriminant computations.
func (m *Matrix) Determinant() *polynomial.RationalFunc {
	if m.Rows != m.Cols {
		panic("determinant requires square matrix")
	}
	n := m.Rows
	if n == 0 {
		return polynomial.NewRationalOne()
	}
	if n == 1 {
		return m.Data[0][0]
	}
	if n == 2 {
		// ad - bc
		return m.Data[0][0].Mul(m.Data[1][1]).Sub(m.Data[0][1].Mul(m.Data[1][0]))
	}
	if n == 3 {
		// a(ei - fh) - b(di - fg) + c(dh - eg)
		a := m.Data[0][0]
		b := m.Data[0][1]
		c := m.Data[0][2]
		d := m.Data[1][0]
		e := m.Data[1][1]
		f := m.Data[1][2]
		g := m.Data[2][0]
		h := m.Data[2][1]
		i := m.Data[2][2]

		eiMinusFh := e.Mul(i).Sub(f.Mul(h))
		diMinusFg := d.Mul(i).Sub(f.Mul(g))
		dhMinusEg := d.Mul(h).Sub(e.Mul(g))
		return a.Mul(eiMinusFh).Sub(b.Mul(diMinusFg)).Add(c.Mul(dhMinusEg))
	}

	// Make a working copy
	a := make([][]*polynomial.RationalFunc, n)
	for i := range a {
		a[i] = make([]*polynomial.RationalFunc, n)
		for j := range a[i] {
			a[i][j] = m.Data[i][j]
		}
	}

	sign := 1
	det := polynomial.NewRationalOne()

	for k := 0; k < n; k++ {
		// Find pivot
		pivot := k
		for i := k; i < n; i++ {
			if !a[i][k].IsZero() {
				pivot = i
				break
			}
		}
		if a[pivot][k].IsZero() {
			return polynomial.NewRationalZero()
		}
		if pivot != k {
			a[pivot], a[k] = a[k], a[pivot]
			sign = -sign
		}
		pivotVal := a[k][k]
		det = det.Mul(pivotVal)
		pivotInv := pivotVal.Inv()
		// Eliminate below
		for i := k + 1; i < n; i++ {
			if a[i][k].IsZero() {
				continue
			}
			factor := a[i][k].Mul(pivotInv)
			for j := k; j < n; j++ {
				a[i][j] = a[i][j].Sub(factor.Mul(a[k][j]))
			}
		}
	}
	if sign < 0 {
		det = det.Neg()
	}
	return det
}

// Solve solves the linear system M * x = b.
// It assumes M is square and non-singular.
func (m *Matrix) Solve(b []*polynomial.RationalFunc) ([]*polynomial.RationalFunc, error) {
	if m.Rows != m.Cols {
		return nil, fmt.Errorf("solve: matrix is not square")
	}
	if len(b) != m.Rows {
		return nil, fmt.Errorf("solve: dimension mismatch")
	}

	n := m.Rows

	// Augment matrix with b
	// We can just do Gaussian elimination on [M|b]

	// Clone M
	aug := make([][]*polynomial.RationalFunc, n)
	for i := 0; i < n; i++ {
		aug[i] = make([]*polynomial.RationalFunc, n+1)
		for j := 0; j < n; j++ {
			aug[i][j] = m.Data[i][j]
		}
		aug[i][n] = b[i]
	}

	// Gaussian elimination
	for col := 0; col < n; col++ {
		pivot := col
		for i := col; i < n; i++ {
			if !aug[i][col].IsZero() {
				pivot = i
				break
			}
		}

		if aug[pivot][col].IsZero() {
			return nil, fmt.Errorf("solve: matrix is singular")
		}

		// Swap
		aug[col], aug[pivot] = aug[pivot], aug[col]

		// Normalize pivot
		pivotVal := aug[col][col]
		invPivot := pivotVal.Inv()

		for j := col; j <= n; j++ {
			aug[col][j] = aug[col][j].Mul(invPivot)
		}

		// Eliminate
		for i := 0; i < n; i++ {
			if i != col {
				factor := aug[i][col]
				for j := col; j <= n; j++ {
					// aug[i][j] -= factor * aug[col][j]
					term := factor.Mul(aug[col][j])
					aug[i][j] = aug[i][j].Sub(term)
				}
			}
		}
	}

	// Extract solution
	x := make([]*polynomial.RationalFunc, n)
	for i := 0; i < n; i++ {
		x[i] = aug[i][n]
	}

	return x, nil
}
