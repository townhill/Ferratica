package algebraic

import (
	"ferratica/polynomial"
	"fmt"
)

// computeKernelModP computes the kernel of the matrix M modulo p.
// Returns a list of vectors (each vector is []RationalFunc representing coefficients).
// The coefficients in the vector are reduced mod p (so they are effectively in k[x]/p).
// Since we represent elements of k[x]/p as PolyOverField (degree < deg(p)),
// we return [][]*polynomial.PolyOverField.
// Note: The original signature in integral_basis.go returned [][]*RationalFunc.
// We should probably stick to that, representing the PolyOverField as a RationalFunc (const denominator).
func computeKernelModP(M *Matrix, p *polynomial.PolyOverField) ([][]*polynomial.RationalFunc, error) {
	rows := M.Rows
	cols := M.Cols

	// 1. Build the matrix over k[x]/p
	// We represent elements as *PolyOverField (canonical residues).
	mat := make([][]*polynomial.PolyOverField, rows)
	for i := 0; i < rows; i++ {
		mat[i] = make([]*polynomial.PolyOverField, cols)
		for j := 0; j < cols; j++ {
			// Reduce M[i][j] mod p
			val := M.Get(i, j)
			rem, err := reduceRatModPoly(val, p)
			if err != nil {
				return nil, err
			}
			// reduceRatModPoly returns RationalFunc, convert to PolyOverField
			// It should be a polynomial (den=1).
			polyVal, err := polyMVToPolyOverField(rem.Num, p.Var)
			if err != nil {
				return nil, err
			}
			mat[i][j] = polyVal
		}
	}

	// 2. Gaussian Elimination to find Kernel
	// We want to solve M * x = 0.
	// We perform row reduction to Row Echelon Form (or reduced).
	// But to find kernel, it's often easier to transpose and find kernel of M^T?
	// Or just solve directly.
	// Let's use the standard method: Augment with Identity? No, that's for inverse.
	// For kernel, we can compute the Nullspace.
	// We can put M into Reduced Row Echelon Form (RREF).
	// Then free variables determine the kernel basis.

	// RREF
	pivotRow := 0
	pivotCols := make([]int, rows) // Records which col has the pivot for each row
	for i := range pivotCols {
		pivotCols[i] = -1
	}

	// Normalize variable names to p.Var to avoid mismatches.
	for i := 0; i < rows; i++ {
		for j := 0; j < cols; j++ {
			if mat[i][j].IsZero() || mat[i][j].Var == p.Var {
				continue
			}
			if mat[i][j].Degree() == 0 {
				mat[i][j] = polynomial.NewPolyOverFieldConst(mat[i][j].Const)
			} else {
				// Defensive copy: never mutate a potentially shared PolyOverField
				copy := &polynomial.PolyOverField{
					Var:   p.Var,
					Head:  mat[i][j].Head,
					Const: mat[i][j].Const,
				}
				mat[i][j] = copy
			}
		}
	}

	for col := 0; col < cols && pivotRow < rows; col++ {
		// Find pivot
		sel := -1
		for i := pivotRow; i < rows; i++ {
			if !mat[i][col].IsZero() {
				sel = i
				break
			}
		}

		if sel == -1 {
			continue
		}

		// Swap rows
		mat[pivotRow], mat[sel] = mat[sel], mat[pivotRow]

		// Normalize pivot to 1
		pivotVal := mat[pivotRow][col]
		invPivot, err := polynomial.PolyModInverse(pivotVal, p)
		if err != nil {
			// If the pivot is a non-zero constant, its inverse is just 1/constant
			if pivotVal.Degree() == 0 && pivotVal.Const != nil && !pivotVal.Const.IsZero() {
				invPivot = polynomial.NewPolyOverFieldConst(pivotVal.Const.Inv())
			} else {
				return nil, fmt.Errorf("computeKernelModP: failed to invert pivot at row %d, col %d: %w", pivotRow, col, err)
			}
		}

		for j := col; j < cols; j++ {
			mat[pivotRow][j] = modMul(mat[pivotRow][j], invPivot, p)
		}

		// Eliminate other rows
		for i := 0; i < rows; i++ {
			if i != pivotRow {
				factor := mat[i][col]
				if !factor.IsZero() {
					for j := col; j < cols; j++ {
						// mat[i][j] -= factor * mat[pivotRow][j]
						term := modMul(factor, mat[pivotRow][j], p)
						mat[i][j] = modSub(mat[i][j], term, p)
					}
				}
			}
		}

		pivotCols[pivotRow] = col
		pivotRow++
	}

	// 3. Extract Kernel
	// The variables corresponding to non-pivot columns are free variables.
	// For each free variable x_j, set x_j = 1 and other free vars = 0.
	// Then solve for pivot variables.

	// Identify free columns
	isPivotCol := make(map[int]bool)
	for _, col := range pivotCols {
		if col != -1 {
			isPivotCol[col] = true
		}
	}

	var kernel [][]*polynomial.RationalFunc

	for j := 0; j < cols; j++ {
		if !isPivotCol[j] {
			// This is a free variable.
			// Construct a solution vector.
			vec := make([]*polynomial.PolyOverField, cols)
			for k := 0; k < cols; k++ {
				vec[k] = polynomial.NewPolyOverFieldZero()
			}
			vec[j] = polynomial.NewPolyOverFieldConst(polynomial.NewRationalOne()) // Set free var to 1

			// Solve for pivot variables
			// For each pivot row i (working upwards or downwards? RREF makes it easy)
			// Row i has pivot at pivotCols[i].
			// Equation: x_{pivot} + sum_{k > pivot} M[i][k] * x_k = 0
			// x_{pivot} = - sum M[i][k] * x_k
			for i := pivotRow - 1; i >= 0; i-- {
				pCol := pivotCols[i]
				if pCol == -1 {
					continue
				}
				sum := polynomial.NewPolyOverFieldZero()
				for k := pCol + 1; k < cols; k++ {
					term := modMul(mat[i][k], vec[k], p)
					sum = modAdd(sum, term, p)
				}
				vec[pCol] = modNeg(sum, p)
			}

			// Convert vector to RationalFuncs
			ratVec := make([]*polynomial.RationalFunc, cols)
			for k, val := range vec {
				ratVec[k] = zPolyToRationalFunc(val)
			}
			kernel = append(kernel, ratVec)
		}
	}

	return kernel, nil
}

// Helpers for modular arithmetic

func modAdd(a, b, m *polynomial.PolyOverField) *polynomial.PolyOverField {
	sum := a.Add(b)
	_, rem, _ := polynomial.PolyDivide(sum, m)
	return rem
}

func modSub(a, b, m *polynomial.PolyOverField) *polynomial.PolyOverField {
	diff := a.Sub(b)
	_, rem, _ := polynomial.PolyDivide(diff, m)
	return rem
}

func modMul(a, b, m *polynomial.PolyOverField) *polynomial.PolyOverField {
	prod := a.Mul(b)
	_, rem, _ := polynomial.PolyDivide(prod, m)
	return rem
}

func modNeg(a, m *polynomial.PolyOverField) *polynomial.PolyOverField {
	neg := a.Neg()
	_, rem, _ := polynomial.PolyDivide(neg, m)
	return rem
}

// reduceRatModPoly reduces a RationalFunc mod p.
// It assumes the denominator is invertible mod p.
func reduceRatModPoly(r *polynomial.RationalFunc, p *polynomial.PolyOverField) (*polynomial.RationalFunc, error) {
	if r.IsZero() {
		return polynomial.NewRationalZero(), nil
	}

	// Convert Num and Den to PolyOverField
	numPoly, err := polyMVToPolyOverField(r.Num, p.Var)
	if err != nil {
		return nil, fmt.Errorf("reduceRatModPoly: num conversion: %w", err)
	}
	denPoly, err := polyMVToPolyOverField(r.Den, p.Var)
	if err != nil {
		return nil, fmt.Errorf("reduceRatModPoly: den conversion: %w", err)
	}

	// Align variables without mutating the canonical zero value.
	if !denPoly.IsZero() && denPoly.Var != p.Var {
		if denPoly.Degree() == 0 {
			denPoly = polynomial.NewPolyOverFieldConst(denPoly.Const)
		} else {
			// Defensive copy: never mutate a potentially shared PolyOverField
			denPoly = &polynomial.PolyOverField{
				Var:   p.Var,
				Head:  denPoly.Head,
				Const: denPoly.Const,
			}
		}
	}
	if !numPoly.IsZero() && numPoly.Var != p.Var {
		if numPoly.Degree() == 0 {
			numPoly = polynomial.NewPolyOverFieldConst(numPoly.Const)
		} else {
			// Defensive copy: never mutate a potentially shared PolyOverField
			numPoly = &polynomial.PolyOverField{
				Var:   p.Var,
				Head:  numPoly.Head,
				Const: numPoly.Const,
			}
		}
	}

	if denPoly.IsZero() {
		return nil, fmt.Errorf("reduceRatModPoly: denominator becomes zero modulo %s", p.Var)
	}

	// Compute the modular inverse of the denominator.
	invDen, err := polynomial.PolyModInverse(denPoly, p)
	if err != nil {
		return nil, fmt.Errorf("reduceRatModPoly: denominator not invertible mod %s: %w", p.Var, err)
	}

	// Result = Num * InvDen mod p
	res := modMul(numPoly, invDen, p)

	// Convert back to RationalFunc
	return zPolyToRationalFunc(res), nil
}

// zPolyToRationalFunc (duplicated from residue_reduce, should be shared)
func zPolyToRationalFunc(p *polynomial.PolyOverField) *polynomial.RationalFunc {
	if p.IsZero() {
		return polynomial.NewRationalZero()
	}
	rf, err := polynomial.PolyOverFieldToRationalFuncMultivariate(p)
	if err != nil {
		return polynomial.NewRationalZero()
	}
	return rf
}

// polyMVToPolyOverField helper
func polyMVToPolyOverField(p *polynomial.PolyMV, v string) (*polynomial.PolyOverField, error) {
	// Use the robust conversion that can reinterpret nested-variable polynomials
	// as univariates in the requested variable.
	//
	// This is essential when p's canonical top-level variable is not v (e.g. when
	// coefficients include both x and z and we need to view p as a polynomial in z).
	return polynomial.PolyMVToPolyOverFieldByVar(p, v)
}
