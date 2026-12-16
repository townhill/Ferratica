package polynomial

import (
	"errors"
	"fmt"
)

// HorowitzReduce performs the Horowitz-Ostrogradsky algorithm (Bronstein, Symbolic Integration I,
// §2.3, p.45) to extract the rational part of ∫ A/D dx in one step by undetermined coefficients.
//
// With D⁻ = gcd(D, D') and D* = D/D⁻, the integral decomposes as
//
//	A/D = (B/D⁻)' + C/D*,   deg B < deg D⁻,   deg C < deg D*   (when deg A < deg D),
//
// and multiplying by D = D*·D⁻ gives the linear equation (2.6) for B and C:
//
//	A = B'·D* − B·(D*·D⁻'/D⁻) + C·D⁻,
//
// whose coefficients are polynomials because D⁻ | D*·D⁻' (eq. (2.5)). The system always has a
// solution (Hermite reduction produces one) and it is unique: if (B/D⁻)' = −C/D*, the left side
// has poles of order >= 2 wherever B/D⁻ has a pole, the right side only simple ones, so B = C = 0.
//
// When deg A >= deg D, C is given the extra degree it needs and C/D* carries the polynomial part.
//
// Returns (B, D⁻, C, D*) with A/D = d(B/D⁻) + C/D* verified EXACTLY before returning. An
// inconsistent system, a non-polynomial column, or a failed verification is an error, never a
// partial answer (Ferratica-0y53q.5: the previous version built the B-columns with an
// extra factor D⁻, i.e. D*(B'D⁻ − BD⁻'), skipped pivotless columns and never checked
// consistency, so it returned wrong g, h for 1/(x²+1)², 1/x³ and the p.44 example).
//
// The unknowns are constants of the derivation, so deriv must be d/dx on the coefficient field
// (the setting of §2.3); any other derivation is caught by the exact verification.
func HorowitzReduce(A, D *PolyOverField, deriv *DiffOperator) (
	bNum, bDen, cNum, cDen *PolyOverField, err error,
) {
	A = normalizePolyOverFieldInput(A)
	D = normalizePolyOverFieldInput(D)
	if D.IsZero() {
		return nil, nil, nil, nil, errors.New("HorowitzReduce: denominator cannot be zero")
	}

	mainVar := D.Var
	if mainVar == "" {
		mainVar = A.Var
	}
	if deriv == nil && mainVar != "" {
		deriv = &DiffOperator{VarDeriv: map[string]*RationalFunc{mainVar: rationalOne}}
	}
	one := NewPolyOverFieldConst(NewRationalOne())

	if D.Degree() < 1 {
		// A/D is a polynomial: no rational part.
		return NewPolyOverFieldZero(), one, A, D, nil
	}

	// D⁻ = gcd(D, dD/dx), D* = D/D⁻ (Definition 1.6.2 notation, p.45).
	dPrime, err := D.Differentiate()
	if err != nil {
		return nil, nil, nil, nil, fmt.Errorf("HorowitzReduce: derivative of D failed: %w", err)
	}
	dMinus, err := PolyGCD(D, dPrime)
	if err != nil {
		return nil, nil, nil, nil, fmt.Errorf("HorowitzReduce: gcd(D, D') failed: %w", err)
	}
	dMinus, _, err = PolyMonic(normalizePolyOverFieldInput(dMinus))
	if err != nil {
		return nil, nil, nil, nil, err
	}
	if dMinus.Degree() < 1 {
		// D is squarefree; no rational part to extract.
		return NewPolyOverFieldZero(), one, A, D, nil
	}
	dStar, err := horowitzExactQuotient(D, dMinus, "D/D⁻")
	if err != nil {
		return nil, nil, nil, nil, err
	}

	// D*·D⁻'/D⁻, a polynomial by (2.5).
	dMinusDeriv, err := deriv.DerivPolyOverField(dMinus)
	if err != nil {
		return nil, nil, nil, nil, fmt.Errorf("HorowitzReduce: derivative of D⁻ failed: %w", err)
	}
	bShift, err := horowitzExactQuotient(dStar.Mul(dMinusDeriv), dMinus, "D*·D⁻'/D⁻")
	if err != nil {
		return nil, nil, nil, nil, err
	}

	nB := dMinus.Degree()
	nC := dStar.Degree()
	if extra := A.Degree() - dMinus.Degree() + 1; extra > nC {
		nC = extra
	}

	// Columns of (2.6): b_i -> (x^i)'·D* − x^i·(D*·D⁻'/D⁻), c_j -> x^j·D⁻.
	columns := make([]*PolyOverField, 0, nB+nC)
	for i := 0; i < nB; i++ {
		xi := horowitzMonomial(mainVar, i)
		dxi, err := deriv.DerivPolyOverField(xi)
		if err != nil {
			return nil, nil, nil, nil, fmt.Errorf("HorowitzReduce: derivative of %s^%d failed: %w", mainVar, i, err)
		}
		columns = append(columns, dxi.Mul(dStar).Sub(xi.Mul(bShift)))
	}
	for j := 0; j < nC; j++ {
		columns = append(columns, horowitzMonomial(mainVar, j).Mul(dMinus))
	}

	solution, err := solveHorowitzSystem(columns, A)
	if err != nil {
		return nil, nil, nil, nil, fmt.Errorf("HorowitzReduce: %w", err)
	}

	bResult := NewPolyOverFieldZero()
	for i := 0; i < nB; i++ {
		bResult = bResult.Add(NewPolyOverFieldMonomial(mainVar, solution[i], i))
	}
	cResult := NewPolyOverFieldZero()
	for j := 0; j < nC; j++ {
		cResult = cResult.Add(NewPolyOverFieldMonomial(mainVar, solution[nB+j], j))
	}
	bResult = normalizePolyOverFieldInput(bResult)
	cResult = normalizePolyOverFieldInput(cResult)

	if err := verifyHorowitzDecomposition(A, D, bResult, dMinus, cResult, dStar, deriv); err != nil {
		return nil, nil, nil, nil, err
	}
	return bResult, dMinus, cResult, dStar, nil
}

// verifyHorowitzDecomposition checks A/D = (B/D⁻)' + C/D* exactly, as the polynomial identity
// A·D⁻ = (B'·D⁻ − B·D⁻')·D* + C·D⁻² obtained by multiplying through by D·D⁻ = D*·D⁻².
func verifyHorowitzDecomposition(A, D, B, dMinus, C, dStar *PolyOverField, deriv *DiffOperator) error {
	if !dStar.Mul(dMinus).Sub(D).IsZero() {
		return errors.New("HorowitzReduce: D ≠ D*·D⁻")
	}
	dB, err := deriv.DerivPolyOverField(B)
	if err != nil {
		return fmt.Errorf("HorowitzReduce: verification derivative failed: %w", err)
	}
	dDMinus, err := deriv.DerivPolyOverField(dMinus)
	if err != nil {
		return fmt.Errorf("HorowitzReduce: verification derivative failed: %w", err)
	}
	lhs := A.Mul(dMinus)
	rhs := dB.Mul(dMinus).Sub(B.Mul(dDMinus)).Mul(dStar).Add(C.Mul(dMinus).Mul(dMinus))
	if residual := normalizePolyOverFieldInput(lhs.Sub(rhs)); !residual.IsZero() {
		return fmt.Errorf("HorowitzReduce: verification failed, A·D⁻ − ((B'D⁻ − BD⁻')D* + CD⁻²) = %s", residual)
	}
	return nil
}

func horowitzExactQuotient(num, den *PolyOverField, what string) (*PolyOverField, error) {
	quo, rem, err := PolyDivide(num, den)
	if err != nil {
		return nil, fmt.Errorf("HorowitzReduce: %s division failed: %w", what, err)
	}
	if !normalizePolyOverFieldInput(rem).IsZero() {
		return nil, fmt.Errorf("HorowitzReduce: %s is not a polynomial (remainder %s)", what, rem)
	}
	return quo, nil
}

func horowitzMonomial(varName string, exp int) *PolyOverField {
	return NewPolyOverFieldMonomial(varName, NewRationalOne(), exp)
}

// solveHorowitzSystem solves Σ_k u_k·columns[k] = rhs for coefficients u_k in the coefficient
// field by equating the coefficients of every power of the main variable. It is exact
// (Gauss-Jordan over RationalFunc) and returns an error when the system is inconsistent or
// does not determine the unknowns uniquely; it never drops an equation or a column.
func solveHorowitzSystem(columns []*PolyOverField, rhs *PolyOverField) ([]*RationalFunc, error) {
	n := len(columns)
	if n == 0 {
		return nil, errors.New("linear system has no unknowns")
	}
	rows := rhs.Degree() + 1
	for _, c := range columns {
		if d := c.Degree() + 1; d > rows {
			rows = d
		}
	}
	if rows < 1 {
		rows = 1
	}
	aug := NewRFMatrix(rows, n+1)
	for k, c := range columns {
		for r := 0; r < rows; r++ {
			aug.Set(r, k, polyOverFieldCoeffAt(c, r))
		}
	}
	for r := 0; r < rows; r++ {
		aug.Set(r, n, polyOverFieldCoeffAt(rhs, r))
	}

	// Gauss-Jordan elimination with an explicit rank and consistency check.
	pivotRow := 0
	pivotOf := make([]int, n)
	for col := 0; col < n; col++ {
		pivotOf[col] = -1
		if pivotRow >= rows {
			continue
		}
		p := -1
		for r := pivotRow; r < rows; r++ {
			if !aug.Get(r, col).Simplify().IsZero() {
				p = r
				break
			}
		}
		if p < 0 {
			continue
		}
		aug.SwapRows(pivotRow, p)
		aug.ScaleRow(pivotRow, aug.Get(pivotRow, col).Inv())
		for r := 0; r < rows; r++ {
			if r == pivotRow {
				continue
			}
			if f := aug.Get(r, col).Simplify(); !f.IsZero() {
				aug.AddScaledRow(r, pivotRow, f.Neg())
			}
		}
		for j := 0; j <= n; j++ {
			for r := 0; r < rows; r++ {
				aug.Set(r, j, aug.Get(r, j).Simplify())
			}
		}
		pivotOf[col] = pivotRow
		pivotRow++
	}
	for r := pivotRow; r < rows; r++ {
		if !aug.Get(r, n).Simplify().IsZero() {
			return nil, fmt.Errorf("inconsistent linear system: equation for x^%d reduces to 0 = %s", r, aug.Get(r, n))
		}
	}
	solution := make([]*RationalFunc, n)
	for col := 0; col < n; col++ {
		if pivotOf[col] < 0 {
			return nil, fmt.Errorf("linear system does not determine unknown %d (rank %d < %d)", col, pivotRow, n)
		}
		solution[col] = aug.Get(pivotOf[col], n).Simplify()
	}
	return solution, nil
}
