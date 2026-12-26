package polynomial

import "fmt"

// ConstantSystem reduces A*x=u over K to an equivalent system B*x=v with
// constant coefficients (Bronstein Ch.7, ConstantSystem).
//
// Returns:
//   - B, v: transformed system
//   - ok: false when the reduction cannot continue in the current subset
//     (treated by callers as "no constant solution determined")
func ConstantSystem(A *RFMatrix, u []*RationalFunc, D *DiffOperator, field *DifferentialField) (*RFMatrix, []*RationalFunc, bool, error) {
	if A == nil {
		return nil, nil, false, fmt.Errorf("ConstantSystem: matrix must not be nil")
	}
	if len(u) != A.Rows {
		return nil, nil, false, fmt.Errorf("ConstantSystem: rhs length mismatch")
	}

	B, v, err := constantSystemRowEchelon(A, u, field)
	if err != nil {
		return nil, nil, false, err
	}

	for !constantSystemIsConstantMatrix(B, D, field) {
		col, row, found := constantSystemFirstNonConstantPivot(B, D, field)
		if !found {
			return B, v, false, nil
		}
		aij := B.Get(row, col).Simplify()
		Daij := constantSystemDeriv(aij, D).Simplify()
		if Daij.IsZero() {
			return B, v, false, nil
		}

		newRow := make([]*RationalFunc, B.Cols)
		for j := 0; j < B.Cols; j++ {
			newRow[j] = constantSystemDeriv(B.Get(row, j), D).Div(Daij).Simplify()
		}
		newU := constantSystemDeriv(v[row], D).Div(Daij).Simplify()

		// Eliminate column col in existing rows using the freshly created row.
		origRows := B.Rows
		for s := 0; s < origRows; s++ {
			asj := B.Get(s, col).Simplify()
			if asj.IsZero() {
				continue
			}
			for j := 0; j < B.Cols; j++ {
				B.Data[s][j] = B.Data[s][j].Sub(asj.Mul(newRow[j])).Simplify()
			}
			v[s] = v[s].Sub(asj.Mul(newU)).Simplify()
		}

		B.Data = append(B.Data, newRow)
		B.Rows++
		v = append(v, newU)
	}

	return B, v, true, nil
}

// SolveConstantSystem reduces A*x=u with ConstantSystem and then solves it over constants.
func SolveConstantSystem(A *RFMatrix, u []*RationalFunc, D *DiffOperator, field *DifferentialField) ([]*RationalFunc, bool, error) {
	B, v, ok, err := ConstantSystem(A, u, D, field)
	if err != nil || !ok {
		return nil, false, err
	}
	for _, rhs := range v {
		if !constantSystemIsConstant(rhs, D, field) {
			return nil, false, nil
		}
	}
	for i := 0; i < B.Rows; i++ {
		for j := 0; j < B.Cols; j++ {
			if !constantSystemIsConstant(B.Get(i, j), D, field) {
				return nil, false, nil
			}
		}
	}

	aug := NewRFMatrix(B.Rows, B.Cols+1)
	for i := 0; i < B.Rows; i++ {
		for j := 0; j < B.Cols; j++ {
			aug.Set(i, j, B.Get(i, j))
		}
		aug.Set(i, B.Cols, v[i])
	}

	sol, err := SolveLinearSystemAugmentedWithField(aug, field)
	if err != nil {
		return nil, false, nil
	}
	for _, c := range sol {
		if !constantSystemIsConstant(c, D, field) {
			return nil, false, nil
		}
	}
	return sol, true, nil
}

func constantSystemIsConstantMatrix(A *RFMatrix, D *DiffOperator, field *DifferentialField) bool {
	for i := 0; i < A.Rows; i++ {
		for j := 0; j < A.Cols; j++ {
			if !constantSystemIsConstant(A.Get(i, j), D, field) {
				return false
			}
		}
	}
	return true
}

func constantSystemFirstNonConstantPivot(A *RFMatrix, D *DiffOperator, field *DifferentialField) (int, int, bool) {
	for col := 0; col < A.Cols; col++ {
		rowCandidate := -1
		for row := 0; row < A.Rows; row++ {
			entry := A.Get(row, col).Simplify()
			if constantSystemIsConstant(entry, D, field) {
				continue
			}
			// We need D(a_ij) != 0 to normalize the derivative row.
			if !constantSystemDeriv(entry, D).Simplify().IsZero() {
				return col, row, true
			}
			if rowCandidate < 0 {
				rowCandidate = row
			}
		}
		if rowCandidate >= 0 {
			return col, rowCandidate, true
		}
	}
	return 0, 0, false
}

func constantSystemDeriv(r *RationalFunc, D *DiffOperator) *RationalFunc {
	if r == nil || r.IsZero() || D == nil {
		return rationalZero
	}
	return D.DerivRationalFunc(r).Simplify()
}

func constantSystemIsConstant(r *RationalFunc, D *DiffOperator, field *DifferentialField) bool {
	if r == nil || r.IsZero() {
		return true
	}
	if field != nil {
		return field.derivativeVanishes(r)
	}
	return IsConstantWithDerivation(r, D)
}

func constantSystemRowEchelon(A *RFMatrix, u []*RationalFunc, field *DifferentialField) (*RFMatrix, []*RationalFunc, error) {
	B := A.Clone()
	v := make([]*RationalFunc, len(u))
	for i := range u {
		if u[i] == nil {
			v[i] = rationalZero
		} else {
			v[i] = u[i].Simplify()
		}
	}

	isZero := func(r *RationalFunc) bool {
		if r == nil || r.IsZero() {
			return true
		}
		if field != nil {
			return IsZeroInField(r, field)
		}
		return r.IsZero()
	}

	pivotRow := 0
	for col := 0; col < B.Cols && pivotRow < B.Rows; col++ {
		pivotIdx := -1
		for r := pivotRow; r < B.Rows; r++ {
			if !isZero(B.Get(r, col)) {
				pivotIdx = r
				break
			}
		}
		if pivotIdx < 0 {
			continue
		}

		if pivotIdx != pivotRow {
			B.SwapRows(pivotRow, pivotIdx)
			v[pivotRow], v[pivotIdx] = v[pivotIdx], v[pivotRow]
		}

		pivot := B.Get(pivotRow, col).Simplify()
		if isZero(pivot) {
			continue
		}
		pivotInv := pivot.Inv()
		for j := col; j < B.Cols; j++ {
			B.Data[pivotRow][j] = B.Data[pivotRow][j].Mul(pivotInv).Simplify()
		}
		v[pivotRow] = v[pivotRow].Mul(pivotInv).Simplify()

		for r := 0; r < B.Rows; r++ {
			if r == pivotRow {
				continue
			}
			factor := B.Get(r, col).Simplify()
			if isZero(factor) {
				continue
			}
			for j := col; j < B.Cols; j++ {
				B.Data[r][j] = B.Data[r][j].Sub(factor.Mul(B.Data[pivotRow][j])).Simplify()
			}
			v[r] = v[r].Sub(factor.Mul(v[pivotRow])).Simplify()
		}

		pivotRow++
	}

	return B, v, nil
}
