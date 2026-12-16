package algebraic

import (
	"ferratica/polynomial"
	"fmt"
)

type algebraicExpansionStep struct {
	ext    *AlgebraicExtension
	degree int
	size   int
}

func expandAlgebraicSystemChain(
	A [][]*polynomial.RationalFunc,
	B []*polynomial.RationalFunc,
	field *polynomial.DifferentialField,
	D *polynomial.DiffOperator,
	baseVar string,
) ([][]*polynomial.RationalFunc, []*polynomial.RationalFunc, []algebraicExpansionStep, *polynomial.DifferentialField, error) {
	if field == nil || len(field.Extensions) == 0 {
		return A, B, nil, field, nil
	}
	if D == nil {
		return nil, nil, nil, nil, fmt.Errorf("expandAlgebraicSystemChain: nil derivation")
	}
	if baseVar == "" {
		baseVar = field.BaseVar
	}
	if baseVar == "" {
		return nil, nil, nil, nil, fmt.Errorf("expandAlgebraicSystemChain: empty base variable")
	}

	currentA := A
	currentB := B
	currentField := field
	steps := make([]algebraicExpansionStep, 0)

	for currentField != nil && len(currentField.Extensions) > 0 {
		ext := currentField.GetTopExtension()
		if ext == nil || ext.Type != polynomial.ExtensionAlgebraic || ext.MinimalPoly == nil || ext.MinimalPoly.IsZero() {
			break
		}

		baseA, baseB, extAlg, degree, err := expandAlgebraicSystemToBase(currentA, currentB, ext, D, baseVar)
		if err != nil {
			return nil, nil, nil, nil, err
		}

		n := len(currentB)
		steps = append(steps, algebraicExpansionStep{
			ext:    extAlg,
			degree: degree,
			size:   n,
		})

		currentA = baseA
		currentB = baseB
		currentField = currentField.GetSubField()
	}

	return currentA, currentB, steps, currentField, nil
}

func expandAlgebraicSystemToBase(
	A [][]*polynomial.RationalFunc,
	B []*polynomial.RationalFunc,
	ext *polynomial.Extension,
	D *polynomial.DiffOperator,
	baseVar string,
) ([][]*polynomial.RationalFunc, []*polynomial.RationalFunc, *AlgebraicExtension, int, error) {
	if ext == nil || ext.MinimalPoly == nil || ext.MinimalPoly.IsZero() {
		return nil, nil, nil, 0, fmt.Errorf("expandAlgebraicSystemToBase: missing minimal polynomial")
	}
	if D == nil {
		return nil, nil, nil, 0, fmt.Errorf("expandAlgebraicSystemToBase: nil derivation")
	}
	extVar := ext.Var
	if extVar == "" {
		extVar = ext.MinimalPoly.Var
	}
	if extVar == "" {
		return nil, nil, nil, 0, fmt.Errorf("expandAlgebraicSystemToBase: missing extension variable")
	}
	if baseVar == "" {
		baseVar = "x"
	}

	minPoly := ext.MinimalPoly
	degree := minPoly.Degree()
	if degree <= 0 {
		return nil, nil, nil, 0, fmt.Errorf("expandAlgebraicSystemToBase: invalid minimal polynomial degree %d", degree)
	}

	algExt := NewAlgebraicExtension(minPoly, baseVar, extVar)
	basis := algebraicBasis(algExt, degree)
	L, err := algebraicDerivationMatrix(basis, degree, D)
	if err != nil {
		return nil, nil, nil, 0, err
	}

	n := len(B)
	size := n * degree

	baseA := make([][]*polynomial.RationalFunc, size)
	for i := 0; i < size; i++ {
		baseA[i] = make([]*polynomial.RationalFunc, size)
		for j := 0; j < size; j++ {
			baseA[i][j] = polynomial.NewRationalZero()
		}
	}
	baseB := make([]*polynomial.RationalFunc, size)
	for i := 0; i < size; i++ {
		baseB[i] = polynomial.NewRationalZero()
	}

	for i := 0; i < n; i++ {
		bi := (*polynomial.RationalFunc)(nil)
		if i < len(B) {
			bi = B[i]
		}
		coeffs, err := algebraicCoeffsFromRF(bi, algExt, degree)
		if err != nil {
			return nil, nil, nil, 0, err
		}
		for k := 0; k < degree; k++ {
			row := i*degree + k
			baseB[row] = valueOrZero(coeffs[k]).Simplify()
		}
	}

	for i := 0; i < n; i++ {
		for r := 0; r < degree; r++ {
			for c := 0; c < degree; c++ {
				row := i*degree + r
				col := i*degree + c
				baseA[row][col] = valueOrZero(baseA[row][col]).Add(valueOrZero(L[r][c])).Simplify()
			}
		}
	}

	for i := 0; i < n; i++ {
		for j := 0; j < n; j++ {
			var aij *polynomial.RationalFunc
			if i < len(A) && j < len(A[i]) {
				aij = A[i][j]
			}
			if aij == nil || aij.IsZero() {
				continue
			}
			M, err := algebraicMultiplicationMatrix(aij, basis, algExt, degree)
			if err != nil {
				return nil, nil, nil, 0, err
			}
			for r := 0; r < degree; r++ {
				for c := 0; c < degree; c++ {
					row := i*degree + r
					col := j*degree + c
					baseA[row][col] = valueOrZero(baseA[row][col]).Add(valueOrZero(M[r][c])).Simplify()
				}
			}
		}
	}

	return baseA, baseB, algExt, degree, nil
}

func algebraicBasis(ext *AlgebraicExtension, degree int) []*AlgebraicFunction {
	out := make([]*AlgebraicFunction, degree)
	if ext == nil {
		return out
	}
	one := polynomial.NewRationalOne()
	for k := 0; k < degree; k++ {
		var poly *polynomial.PolyOverField
		if k == 0 {
			poly = polynomial.NewPolyOverFieldConst(one)
		} else {
			poly = polynomial.NewPolyOverFieldMonomial(ext.ExtVar, one, k)
		}
		out[k] = NewAlgebraicFunction(poly, ext)
	}
	return out
}

func algebraicDerivationMatrix(basis []*AlgebraicFunction, degree int, D *polynomial.DiffOperator) ([][]*polynomial.RationalFunc, error) {
	if D == nil {
		return nil, fmt.Errorf("algebraicDerivationMatrix: nil derivation")
	}
	M := make([][]*polynomial.RationalFunc, degree)
	for i := 0; i < degree; i++ {
		M[i] = make([]*polynomial.RationalFunc, degree)
		for j := 0; j < degree; j++ {
			M[i][j] = polynomial.NewRationalZero()
		}
	}
	for j, e := range basis {
		if e == nil {
			continue
		}
		de, err := e.Deriv(D)
		if err != nil {
			return nil, err
		}
		coeffs := extractAlgebraicCoeffs(de, degree)
		for i := 0; i < degree; i++ {
			M[i][j] = valueOrZero(coeffs[i]).Simplify()
		}
	}
	return M, nil
}

func algebraicMultiplicationMatrix(
	elem *polynomial.RationalFunc,
	basis []*AlgebraicFunction,
	ext *AlgebraicExtension,
	degree int,
) ([][]*polynomial.RationalFunc, error) {
	M := make([][]*polynomial.RationalFunc, degree)
	for i := 0; i < degree; i++ {
		M[i] = make([]*polynomial.RationalFunc, degree)
		for j := 0; j < degree; j++ {
			M[i][j] = polynomial.NewRationalZero()
		}
	}
	if elem == nil || elem.IsZero() {
		return M, nil
	}
	if ext == nil {
		return nil, fmt.Errorf("algebraicMultiplicationMatrix: nil extension")
	}

	algElem, err := algebraicFromRationalFunc(elem, ext)
	if err != nil {
		return nil, err
	}
	for j, e := range basis {
		if e == nil {
			continue
		}
		prod := algElem.Mul(e)
		coeffs := extractAlgebraicCoeffs(prod, degree)
		for i := 0; i < degree; i++ {
			M[i][j] = valueOrZero(coeffs[i]).Simplify()
		}
	}
	return M, nil
}

func algebraicFromRationalFunc(elem *polynomial.RationalFunc, ext *AlgebraicExtension) (*AlgebraicFunction, error) {
	if ext == nil {
		return nil, fmt.Errorf("algebraicFromRationalFunc: nil extension")
	}
	if elem == nil || elem.IsZero() {
		return NewAlgebraicFunction(polynomial.NewPolyOverFieldZero(), ext), nil
	}
	poly, err := polynomial.RationalFuncToAlgebraicElementPOF(elem, ext.ExtVar, ext.MinimalPoly)
	if err != nil {
		return nil, err
	}
	return NewAlgebraicFunction(poly, ext), nil
}

func algebraicCoeffsFromRF(
	elem *polynomial.RationalFunc,
	ext *AlgebraicExtension,
	degree int,
) ([]*polynomial.RationalFunc, error) {
	algElem, err := algebraicFromRationalFunc(elem, ext)
	if err != nil {
		return nil, err
	}
	return extractAlgebraicCoeffs(algElem, degree), nil
}

func rebuildAlgebraicTowerSolution(sol []*SqrtTowerElem, step algebraicExpansionStep) ([]*SqrtTowerElem, error) {
	if step.ext == nil || step.degree <= 0 || step.size <= 0 {
		return nil, fmt.Errorf("rebuildAlgebraicTowerSolution: invalid expansion step")
	}
	expected := step.size * step.degree
	if len(sol) != expected {
		return nil, fmt.Errorf("rebuildAlgebraicTowerSolution: solution length %d does not match %d", len(sol), expected)
	}

	var tower *SqrtTower
	for _, e := range sol {
		if e != nil && e.Tower != nil {
			tower = e.Tower
			break
		}
	}
	if tower == nil {
		return nil, fmt.Errorf("rebuildAlgebraicTowerSolution: missing tower")
	}
	dim := tower.Dim()
	if dim == 0 {
		return nil, fmt.Errorf("rebuildAlgebraicTowerSolution: empty tower")
	}

	out := make([]*SqrtTowerElem, step.size)
	for i := 0; i < step.size; i++ {
		elem := NewSqrtTowerElemZero(tower)
		for mask := 0; mask < dim; mask++ {
			coeffs := make([]*polynomial.RationalFunc, step.degree)
			for k := 0; k < step.degree; k++ {
				idx := i*step.degree + k
				if idx >= len(sol) || sol[idx] == nil {
					coeffs[k] = polynomial.NewRationalZero()
					continue
				}
				if mask < len(sol[idx].coeffs) {
					coeffs[k] = valueOrZero(sol[idx].coeffs[mask]).Simplify()
				} else {
					coeffs[k] = polynomial.NewRationalZero()
				}
			}
			alg := reconstructFromCoeffs(coeffs, step.ext)
			if alg == nil || alg.Rep == nil {
				continue
			}
			rf, err := polynomial.PolyOverFieldToRationalFuncMultivariate(alg.Rep)
			if err != nil {
				return nil, err
			}
			elem.coeffs[mask] = rf.Simplify()
		}
		out[i] = elem.Simplify()
	}
	return out, nil
}
