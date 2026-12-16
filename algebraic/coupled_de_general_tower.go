package algebraic

import (
	"ferratica/polynomial"
	"errors"
	"fmt"
	"math"
	"math/big"
	"math/bits"
)

// SolveLiouvillianTower solves D(G) + A·G = B allowing sequential adjunction of multiple
// square-root generators √Δ₁, √Δ₂, ... (tower of quadratic extensions over the base field).
//
// This is intentionally minimal: we only adjoin new generators when required by Riccati
// elimination (Kovacic Case-2). Linear elimination and back-substitution are solved in the
// current tower by reducing to a coupled base-field system for the basis coefficients.
func (sys *CoupledODESystem) SolveLiouvillianTower() ([]*SqrtTowerElem, error) {
	return sys.SolveLiouvillianTowerFrom(nil)
}

// SolveLiouvillianTowerFrom solves using an existing tower as the starting point.
// If tower is nil, a fresh base tower is created.
func (sys *CoupledODESystem) SolveLiouvillianTowerFrom(tower *SqrtTower) ([]*SqrtTowerElem, error) {
	if sys == nil {
		return nil, fmt.Errorf("CoupledODESystem: nil system")
	}
	if sys.D == nil {
		return nil, fmt.Errorf("CoupledODESystem: nil DiffOperator")
	}

	fieldVar := sys.FieldVar
	if fieldVar == "" {
		for v := range sys.D.VarDeriv {
			fieldVar = v
			break
		}
	}
	if fieldVar == "" {
		return nil, fmt.Errorf("CoupledODESystem: unable to determine field variable")
	}

	if tower == nil {
		var err error
		tower, err = NewSqrtTower(fieldVar, sys.D)
		if err != nil {
			return nil, err
		}
	}

	expA, expB, expSteps, expField, err := expandAlgebraicSystemChain(sys.A, sys.B, sys.Field, sys.D, fieldVar)
	if err != nil {
		return nil, err
	}
	solveSys := sys
	if len(expSteps) > 0 {
		solveSys = &CoupledODESystem{
			A:                expA,
			B:                expB,
			D:                sys.D,
			FieldVar:         fieldVar,
			Field:            expField,
			Tracer:           sys.Tracer,
			towerExpandDepth: sys.towerExpandDepth,
			towerExpandLimit: sys.towerExpandLimit,
		}
		sys.traceStep(
			"Algebraic Expansion",
			"Expanding algebraic extensions at the top of the tower into a base-field system",
			fmt.Sprintf("expanded system size: %d -> %d", len(sys.B), len(expB)),
		)
	} else if sys.Field != nil {
		solveSys = &CoupledODESystem{
			A:                sys.A,
			B:                sys.B,
			D:                sys.D,
			FieldVar:         fieldVar,
			Field:            sys.Field,
			Tracer:           sys.Tracer,
			towerExpandDepth: sys.towerExpandDepth,
			towerExpandLimit: sys.towerExpandLimit,
		}
	}

	// Track requested deltas (by normalized key) to detect thrashing
	requestedDeltas := make(map[string]bool)
	var deltaHistory []string

	// Iteratively adjoin new √Δ witnesses until the solve succeeds or we stop making progress.
	const maxAdjunctions = 6
	for step := 0; step <= maxAdjunctions; step++ {
		sol, err := solveSys.solveWithSqrtTower(tower, solveSys.Field)
		if err == nil {
			if len(expSteps) > 0 {
				for i := len(expSteps) - 1; i >= 0; i-- {
					sol, err = rebuildAlgebraicTowerSolution(sol, expSteps[i])
					if err != nil {
						return nil, err
					}
				}
			}
			return sol, nil
		}
		var qErr *QuadraticExtensionRequiredError
		if errors.As(err, &qErr) && qErr != nil && qErr.M != nil && qErr.M.Delta != nil && !qErr.M.Delta.IsZero() {
			// Normalize the requested delta for consistent key comparison
			dKey := normalizeDeltaKey(qErr.M.Delta)

			// Check for thrashing: same delta requested again
			if requestedDeltas[dKey] {
				return nil, fmt.Errorf("SolveLiouvillianTower: delta %s already requested but solve still failed; "+
					"likely need tower-aware Riccati elimination or linear solving over tower", dKey)
			}
			requestedDeltas[dKey] = true
			deltaHistory = append(deltaHistory, dKey)

			newTower, added, addErr := tower.Adjoin(qErr.M.Delta)
			if addErr != nil {
				return nil, addErr
			}
			if !added {
				// Delta is already representable in the tower (up to squares)
				return nil, fmt.Errorf("SolveLiouvillianTower: delta %s already representable in tower "+
					"(up to squares); likely need tower-aware Riccati elimination or linear solving over tower", dKey)
			}
			tower = newTower
			continue
		}
		return nil, err
	}
	return nil, fmt.Errorf("SolveLiouvillianTower: exceeded max adjunctions (%d); requested deltas: %v",
		maxAdjunctions, deltaHistory)
}

type RiccatiTowerUnsupportedError struct {
	Row   int
	Pivot int
}

func (e *RiccatiTowerUnsupportedError) Error() string {
	if e == nil {
		return "Riccati elimination unsupported in tower"
	}
	return fmt.Sprintf("Riccati elimination unsupported in tower for entry (%d,%d)", e.Row, e.Pivot)
}

type coupledGaugeTransformT struct {
	row int
	col int
	m   *SqrtTowerElem
}

func (sys *CoupledODESystem) solveWithSqrtTower(t *SqrtTower, field *polynomial.DifferentialField) ([]*SqrtTowerElem, error) {
	n := len(sys.B)
	A := copyMatrixT(sys.A, n, t)
	B := copyVectorT(sys.B, n, t)

	transforms, err := triangularizeGaugeT(A, B, t, field)
	if err != nil {
		if sys.canExpandTower() {
			if sol, err2 := sys.solveWithSqrtTowerExpanded(t, field); err2 == nil {
				return sol, nil
			}
		}
		var ricErr *RiccatiTowerUnsupportedError
		if errors.As(err, &ricErr) {
			return nil, err
		}
		return nil, fmt.Errorf("CoupledODESystem: tower triangularization failed: %w", err)
	}

	solution, err := solveUpperTriangularMatrixT(A, B, t, field)
	if err != nil {
		return nil, fmt.Errorf("CoupledODESystem: tower solve failed: %w", err)
	}

	for k := len(transforms) - 1; k >= 0; k-- {
		tr := transforms[k]
		if tr == nil || tr.m == nil {
			continue
		}
		prod, err := tr.m.Mul(solution[tr.col])
		if err != nil {
			return nil, err
		}
		solution[tr.row], err = solution[tr.row].Add(prod)
		if err != nil {
			return nil, err
		}
	}

	return solution, nil
}

func (sys *CoupledODESystem) solveWithSqrtTowerExpanded(t *SqrtTower, field *polynomial.DifferentialField) ([]*SqrtTowerElem, error) {
	if sys == nil || t == nil {
		return nil, fmt.Errorf("CoupledODESystem: missing system/tower")
	}
	n := len(sys.B)
	sys.traceStep(
		"Tower Expansion",
		"Expanding tower system to a base-field coupled system",
		fmt.Sprintf("expand system: %d x %d -> %d equations", n, t.Dim(), n*t.Dim()),
	)
	A := copyMatrixT(sys.A, n, t)
	B := copyVectorT(sys.B, n, t)

	baseA, baseB, err := expandTowerSystemToBase(A, B, t)
	if err != nil {
		return nil, err
	}

	baseSys := &CoupledODESystem{
		A:                baseA,
		B:                baseB,
		D:                t.D,
		FieldVar:         t.BaseVar,
		Field:            field,
		Tracer:           sys.Tracer,
		towerExpandDepth: sys.towerExpandDepth + 1,
		towerExpandLimit: sys.towerExpandLimit,
	}

	coeffSol, err := baseSys.SolveLiouvillianTowerFrom(t)
	if err != nil {
		altSol, altErr := solveExpandedSystemLinearFallback(baseA, baseB, t.D, t.BaseVar, field)
		if altErr == nil && len(altSol) == len(baseB) {
			altTower := make([]*SqrtTowerElem, len(altSol))
			for i := range altSol {
				altTower[i] = NewSqrtTowerElemFromRF(t, valueOrZero(altSol[i]))
			}
			return rebuildTowerSolution(altTower, t, n)
		}
		return nil, fmt.Errorf("CoupledODESystem: expanded tower solve failed: %w", err)
	}

	return rebuildTowerSolution(coeffSol, t, n)
}

func copyMatrixT(A [][]*polynomial.RationalFunc, n int, t *SqrtTower) [][]*SqrtTowerElem {
	out := make([][]*SqrtTowerElem, n)
	for i := 0; i < n; i++ {
		out[i] = make([]*SqrtTowerElem, n)
		for j := 0; j < n; j++ {
			var aij *polynomial.RationalFunc
			if i < len(A) && j < len(A[i]) {
				aij = A[i][j]
			}
			out[i][j] = NewSqrtTowerElemFromRF(t, valueOrZero(aij))
		}
	}
	return out
}

func copyVectorT(B []*polynomial.RationalFunc, n int, t *SqrtTower) []*SqrtTowerElem {
	out := make([]*SqrtTowerElem, n)
	for i := 0; i < n; i++ {
		var bi *polynomial.RationalFunc
		if i < len(B) {
			bi = B[i]
		}
		out[i] = NewSqrtTowerElemFromRF(t, valueOrZero(bi))
	}
	return out
}

func expandTowerSystemToBase(A [][]*SqrtTowerElem, B []*SqrtTowerElem, t *SqrtTower) ([][]*polynomial.RationalFunc, []*polynomial.RationalFunc, error) {
	if t == nil {
		return nil, nil, fmt.Errorf("expandTowerSystemToBase: nil tower")
	}
	n := len(B)
	dim := t.Dim()
	if dim == 0 {
		return nil, nil, fmt.Errorf("expandTowerSystemToBase: empty tower")
	}
	size := n * dim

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

	basis, err := towerBasisElems(t)
	if err != nil {
		return nil, nil, err
	}
	L, err := derivationMatrix(t, basis)
	if err != nil {
		return nil, nil, err
	}

	for i := 0; i < n; i++ {
		bi := (*SqrtTowerElem)(nil)
		if i < len(B) {
			bi = B[i]
		}
		for mask := 0; mask < dim; mask++ {
			row := i*dim + mask
			if bi != nil && mask < len(bi.coeffs) {
				baseB[row] = valueOrZero(bi.coeffs[mask]).Simplify()
			}
		}
	}

	// Add derivation matrix on diagonal blocks.
	for i := 0; i < n; i++ {
		for r := 0; r < dim; r++ {
			for c := 0; c < dim; c++ {
				row := i*dim + r
				col := i*dim + c
				baseA[row][col] = valueOrZero(baseA[row][col]).Add(valueOrZero(L[r][c])).Simplify()
			}
		}
	}

	for i := 0; i < n; i++ {
		for j := 0; j < n; j++ {
			aij := (*SqrtTowerElem)(nil)
			if i < len(A) && j < len(A[i]) {
				aij = A[i][j]
			}
			if aij == nil || aij.IsZero() {
				continue
			}
			M, err := multiplicationMatrix(aij, basis)
			if err != nil {
				return nil, nil, err
			}
			for r := 0; r < dim; r++ {
				for c := 0; c < dim; c++ {
					row := i*dim + r
					col := j*dim + c
					baseA[row][col] = valueOrZero(baseA[row][col]).Add(valueOrZero(M[r][c])).Simplify()
				}
			}
		}
	}

	return baseA, baseB, nil
}

func towerBasisElems(t *SqrtTower) ([]*SqrtTowerElem, error) {
	if t == nil {
		return nil, fmt.Errorf("towerBasisElems: nil tower")
	}
	n := t.Dim()
	if n == 0 {
		return nil, fmt.Errorf("towerBasisElems: empty tower")
	}
	out := make([]*SqrtTowerElem, n)
	for mask := 0; mask < n; mask++ {
		elem := NewSqrtTowerElemZero(t)
		elem.coeffs[mask] = polynomial.NewRationalOne()
		out[mask] = elem
	}
	return out, nil
}

func derivationMatrix(t *SqrtTower, basis []*SqrtTowerElem) ([][]*polynomial.RationalFunc, error) {
	if t == nil {
		return nil, fmt.Errorf("derivationMatrix: nil tower")
	}
	n := len(basis)
	M := make([][]*polynomial.RationalFunc, n)
	for i := 0; i < n; i++ {
		M[i] = make([]*polynomial.RationalFunc, n)
		for j := 0; j < n; j++ {
			M[i][j] = polynomial.NewRationalZero()
		}
	}
	for j, e := range basis {
		de, err := e.Deriv()
		if err != nil {
			return nil, err
		}
		for i := 0; i < n; i++ {
			if de != nil && i < len(de.coeffs) {
				M[i][j] = valueOrZero(de.coeffs[i]).Simplify()
			}
		}
	}
	return M, nil
}

func multiplicationMatrix(a *SqrtTowerElem, basis []*SqrtTowerElem) ([][]*polynomial.RationalFunc, error) {
	n := len(basis)
	M := make([][]*polynomial.RationalFunc, n)
	for i := 0; i < n; i++ {
		M[i] = make([]*polynomial.RationalFunc, n)
		for j := 0; j < n; j++ {
			M[i][j] = polynomial.NewRationalZero()
		}
	}
	if a == nil || a.IsZero() {
		return M, nil
	}
	for j, e := range basis {
		prod, err := a.Mul(e)
		if err != nil {
			return nil, err
		}
		for i := 0; i < n; i++ {
			if prod != nil && i < len(prod.coeffs) {
				M[i][j] = valueOrZero(prod.coeffs[i]).Simplify()
			}
		}
	}
	return M, nil
}

func rebuildTowerSolution(coeffSol []*SqrtTowerElem, baseTower *SqrtTower, n int) ([]*SqrtTowerElem, error) {
	if baseTower == nil {
		return nil, fmt.Errorf("rebuildTowerSolution: nil base tower")
	}
	dim := baseTower.Dim()
	if dim == 0 {
		return nil, fmt.Errorf("rebuildTowerSolution: empty base tower")
	}
	if len(coeffSol) != n*dim {
		return nil, fmt.Errorf("rebuildTowerSolution: solution length %d does not match n*dim=%d", len(coeffSol), n*dim)
	}

	var solTower *SqrtTower
	for _, e := range coeffSol {
		if e != nil && e.Tower != nil {
			solTower = e.Tower
			break
		}
	}
	if solTower == nil {
		var err error
		solTower, err = NewSqrtTower(baseTower.BaseVar, baseTower.D)
		if err != nil {
			return nil, err
		}
	}
	for _, e := range coeffSol {
		if e != nil && e.Tower != nil && e.Tower != solTower {
			return nil, fmt.Errorf("rebuildTowerSolution: coefficient solutions use multiple towers")
		}
	}

	merged, err := mergeTowers(baseTower, solTower)
	if err != nil {
		return nil, err
	}

	basisImages, err := towerBasisImages(baseTower, merged)
	if err != nil {
		return nil, err
	}

	embeddedCoeffs := make([]*SqrtTowerElem, len(coeffSol))
	for i := range coeffSol {
		embeddedCoeffs[i], err = embedTowerElem(coeffSol[i], merged)
		if err != nil {
			return nil, err
		}
	}

	out := make([]*SqrtTowerElem, n)
	for i := 0; i < n; i++ {
		acc := NewSqrtTowerElemZero(merged)
		for mask := 0; mask < dim; mask++ {
			coeff := embeddedCoeffs[i*dim+mask]
			if coeff == nil || coeff.IsZero() {
				continue
			}
			term, err := coeff.Mul(basisImages[mask])
			if err != nil {
				return nil, err
			}
			acc, err = acc.Add(term)
			if err != nil {
				return nil, err
			}
		}
		out[i] = acc.Simplify()
	}

	return out, nil
}

func mergeTowers(base, other *SqrtTower) (*SqrtTower, error) {
	if base == nil {
		return nil, fmt.Errorf("mergeTowers: nil base tower")
	}
	merged := base
	if other == nil {
		return merged, nil
	}
	if isPrefixTower(base, other) {
		return other, nil
	}
	if isPrefixTower(other, base) {
		return base, nil
	}
	for _, delta := range other.Deltas {
		if delta == nil || delta.IsZero() {
			continue
		}
		var err error
		if isBaseOnly(delta) {
			merged, _, err = merged.Adjoin(valueOrZero(delta.coeffs[0]))
		} else {
			merged, _, err = merged.AdjoinElem(delta)
		}
		if err != nil {
			return nil, err
		}
	}
	return merged, nil
}

func towerBasisImages(src, target *SqrtTower) ([]*SqrtTowerElem, error) {
	if src == nil || target == nil {
		return nil, fmt.Errorf("towerBasisImages: missing tower")
	}
	if src == target {
		dim := src.Dim()
		out := make([]*SqrtTowerElem, dim)
		for mask := 0; mask < dim; mask++ {
			elem := NewSqrtTowerElemZero(target)
			elem.coeffs[mask] = polynomial.NewRationalOne()
			out[mask] = elem
		}
		return out, nil
	}
	if isPrefixTower(src, target) {
		dim := src.Dim()
		out := make([]*SqrtTowerElem, dim)
		for mask := 0; mask < dim; mask++ {
			elem := NewSqrtTowerElemZero(target)
			elem.coeffs[mask] = polynomial.NewRationalOne()
			out[mask] = elem
		}
		return out, nil
	}

	genImages := make([]*SqrtTowerElem, len(src.Deltas))
	for i, delta := range src.Deltas {
		if delta == nil {
			return nil, fmt.Errorf("towerBasisImages: nil delta at index %d", i)
		}
		if !isBaseOnly(delta) {
			return nil, fmt.Errorf("towerBasisImages: non-base delta cannot be embedded in target tower")
		}
		mask, scale, ok := representDeltaInTower(target, valueOrZero(delta.coeffs[0]))
		if !ok || scale == nil {
			return nil, fmt.Errorf("towerBasisImages: delta not representable in target tower")
		}
		elem := NewSqrtTowerElemZero(target)
		elem.coeffs[mask] = valueOrZero(scale)
		genImages[i] = elem
	}

	dim := src.Dim()
	out := make([]*SqrtTowerElem, dim)
	out[0] = NewSqrtTowerElemFromRF(target, polynomial.NewRationalOne())
	for mask := 1; mask < dim; mask++ {
		lsb := mask & -mask
		i := 0
		for (lsb >> i) != 1 {
			i++
		}
		prev := mask &^ lsb
		prod, err := out[prev].Mul(genImages[i])
		if err != nil {
			return nil, err
		}
		out[mask] = prod
	}
	return out, nil
}

func embedTowerElem(e *SqrtTowerElem, target *SqrtTower) (*SqrtTowerElem, error) {
	if target == nil {
		return nil, fmt.Errorf("embedTowerElem: nil target tower")
	}
	if e == nil {
		return NewSqrtTowerElemZero(target), nil
	}
	if e.Tower == target {
		return e.Copy(), nil
	}
	if e.Tower == nil {
		return nil, fmt.Errorf("embedTowerElem: missing source tower")
	}
	if isPrefixTower(e.Tower, target) {
		out := NewSqrtTowerElemZero(target)
		for mask := 0; mask < len(e.coeffs) && mask < len(out.coeffs); mask++ {
			out.coeffs[mask] = valueOrZero(e.coeffs[mask])
		}
		return out.Simplify(), nil
	}

	basisImages, err := towerBasisImages(e.Tower, target)
	if err != nil {
		return nil, err
	}

	out := NewSqrtTowerElemZero(target)
	for mask := 0; mask < len(e.coeffs); mask++ {
		coeff := valueOrZero(e.coeffs[mask])
		if coeff.IsZero() {
			continue
		}
		term := scaleTowerElem(basisImages[mask], coeff)
		out, err = out.Add(term)
		if err != nil {
			return nil, err
		}
	}
	return out.Simplify(), nil
}

func isPrefixTower(base, full *SqrtTower) bool {
	if base == nil || full == nil {
		return false
	}
	if len(base.Deltas) > len(full.Deltas) {
		return false
	}
	if full.prefixes != nil && len(full.prefixes) > len(base.Deltas) {
		return full.prefixes[len(base.Deltas)] == base
	}
	if base == full {
		return true
	}
	return false
}

func scaleTowerElem(e *SqrtTowerElem, scale *polynomial.RationalFunc) *SqrtTowerElem {
	if e == nil {
		return nil
	}
	s := valueOrZero(scale)
	out := NewSqrtTowerElemZero(e.Tower)
	for i := range e.coeffs {
		out.coeffs[i] = valueOrZero(e.coeffs[i]).Mul(s)
	}
	return out.Simplify()
}

func representDeltaInTower(t *SqrtTower, delta *polynomial.RationalFunc) (int, *polynomial.RationalFunc, bool) {
	if t == nil || delta == nil || delta.IsZero() {
		return 0, nil, false
	}
	if !t.isBaseOnlyTower() {
		return 0, nil, false
	}
	delta = delta.Simplify()
	deltas := t.baseDeltas()
	dim := 1 << len(deltas)
	for mask := 0; mask < dim; mask++ {
		prod := polynomial.NewRationalOne()
		for i := 0; i < len(deltas); i++ {
			if (mask>>i)&1 == 1 {
				prod = prod.Mul(deltas[i])
			}
		}
		if prod.IsZero() {
			continue
		}
		ratio := delta.Div(prod).Simplify()
		s := sqrtRational(ratio)
		if s != nil {
			return mask, s, true
		}
	}
	return 0, nil, false
}

func towerHasBaseDelta(t *SqrtTower, delta *polynomial.RationalFunc) bool {
	if t == nil || delta == nil || delta.IsZero() {
		return false
	}
	delta = delta.Simplify()
	for _, d := range t.Deltas {
		if d == nil || !isBaseOnly(d) || len(d.coeffs) == 0 {
			continue
		}
		if valueOrZero(d.coeffs[0]).Simplify().String() == delta.String() {
			return true
		}
	}
	return false
}

func normalizeDeltaKey(delta *polynomial.RationalFunc) string {
	if delta == nil || delta.IsZero() {
		return "0"
	}
	_, key := normalizeDelta(delta)
	return key
}

func applyGaugeTransformT(A [][]*SqrtTowerElem, G []*SqrtTowerElem, j, k int, m *SqrtTowerElem, t *SqrtTower) error {
	n := len(A)
	if m == nil || m.IsZero() {
		return nil
	}

	// A S: column j gains m * column k.
	for r := 0; r < n; r++ {
		colK := A[r][k]
		if colK == nil || colK.IsZero() {
			continue
		}
		prod, err := m.Mul(colK)
		if err != nil {
			return err
		}
		sum, err := A[r][j].Add(prod)
		if err != nil {
			return err
		}
		A[r][j] = sum
	}

	// + D(S): only affects position (k, j).
	dm, err := m.Deriv()
	if err != nil {
		return err
	}
	if dm != nil && !dm.IsZero() {
		sum, err := A[k][j].Add(dm)
		if err != nil {
			return err
		}
		A[k][j] = sum
	}

	// Left multiply by S^{-1}: row k = row k - m * row j.
	for c := 0; c < n; c++ {
		rowVal := A[k][c]
		rowJ := A[j][c]
		prod, err := m.Mul(rowJ)
		if err != nil {
			return err
		}
		diff, err := rowVal.Sub(prod)
		if err != nil {
			return err
		}
		A[k][c] = diff
	}

	// RHS: G[k] = G[k] - m*G[j]
	if j < len(G) && k < len(G) {
		prod, err := m.Mul(G[j])
		if err != nil {
			return err
		}
		diff, err := G[k].Sub(prod)
		if err != nil {
			return err
		}
		G[k] = diff
	}

	_ = t
	return nil
}

func triangularizeGaugeT(A [][]*SqrtTowerElem, B []*SqrtTowerElem, t *SqrtTower, field *polynomial.DifferentialField) ([]*coupledGaugeTransformT, error) {
	n := len(A)
	transforms := make([]*coupledGaugeTransformT, 0)

	for col := 0; col < n; col++ {
		for row := col + 1; row < n; row++ {
			if A[row][col] == nil || A[row][col].IsZero() {
				continue
			}

			m, err := eliminationMultiplierT(A, col, row, t, field)
			if err != nil {
				return nil, err
			}

			if err := applyGaugeTransformT(A, B, col, row, m, t); err != nil {
				return nil, err
			}
			A[row][col] = NewSqrtTowerElemZero(t)
			transforms = append(transforms, &coupledGaugeTransformT{row: row, col: col, m: m})
		}
	}

	for i := 0; i < n; i++ {
		for j := 0; j < i; j++ {
			if A[i][j] != nil && !A[i][j].IsZero() {
				return nil, fmt.Errorf("triangularization incomplete: A[%d][%d] is non-zero", i, j)
			}
		}
	}

	return transforms, nil
}

func isBaseOnly(e *SqrtTowerElem) bool {
	if e == nil {
		return true
	}
	for i := 1; i < len(e.coeffs); i++ {
		if e.coeffs[i] != nil && !e.coeffs[i].IsZero() {
			return false
		}
	}
	return true
}

func isMaskOnly(e *SqrtTowerElem, mask int) bool {
	if e == nil {
		return true
	}
	for i := 0; i < len(e.coeffs); i++ {
		if i == mask {
			continue
		}
		if e.coeffs[i] != nil && !e.coeffs[i].IsZero() {
			return false
		}
	}
	return true
}

// projectToBase extracts the base (mask=0) component of a tower element,
// discarding all non-base components.
func projectToBase(e *SqrtTowerElem, t *SqrtTower) *SqrtTowerElem {
	if e == nil {
		return NewSqrtTowerElemZero(t)
	}
	result := NewSqrtTowerElemZero(t)
	if len(e.coeffs) > 0 {
		result.coeffs[0] = valueOrZero(e.coeffs[0])
	}
	return result.Simplify()
}

// towerNonBaseSupport returns the set of non-zero mask indices (excluding 0)
// that have non-zero coefficients in the element.
func towerNonBaseSupport(e *SqrtTowerElem) []int {
	if e == nil {
		return nil
	}
	var masks []int
	for i := 1; i < len(e.coeffs); i++ {
		if e.coeffs[i] != nil && !e.coeffs[i].IsZero() {
			masks = append(masks, i)
		}
	}
	return masks
}

// decomposeByMask splits a tower element into base part and non-base part.
// Returns (base, nonBase) where e = base + nonBase.
func decomposeByMask(e *SqrtTowerElem, t *SqrtTower) (*SqrtTowerElem, *SqrtTowerElem) {
	if e == nil {
		return NewSqrtTowerElemZero(t), NewSqrtTowerElemZero(t)
	}
	base := NewSqrtTowerElemZero(t)
	nonBase := NewSqrtTowerElemZero(t)
	if len(e.coeffs) > 0 {
		base.coeffs[0] = valueOrZero(e.coeffs[0])
	}
	for i := 1; i < len(e.coeffs); i++ {
		if i < len(nonBase.coeffs) {
			nonBase.coeffs[i] = valueOrZero(e.coeffs[i])
		}
	}
	return base.Simplify(), nonBase.Simplify()
}

// isLiouvillianClosed checks if the tower is closed under differentiation,
// meaning D(α_i) can be expressed as an element of the tower for all generators.
// A tower K(α₁,...,αₙ) is Liouvillian closed if for each αⱼ = √Δⱼ,
// we have D(αⱼ) = (D(Δⱼ)/2Δⱼ)·αⱼ which is in the tower.
func isLiouvillianClosed(t *SqrtTower) bool {
	if t == nil || t.D == nil {
		return false
	}
	// For a multiquadratic tower, closure is automatic since
	// D(√Δ) = D(Δ)/(2√Δ) = (D(Δ)/(2Δ))·√Δ
	// which is in the tower as long as D(Δ)/Δ is in the base field.
	for _, delta := range t.Deltas {
		if delta == nil {
			continue
		}
		// Extract base component of delta
		deltaBase := valueOrZero(delta.coeffs[0])
		if deltaBase.IsZero() {
			// Non-base delta - more complex case
			// For now, assume closure if delta is non-zero
			continue
		}
		// Check D(Δ)/Δ is well-defined (Δ not constant)
		dDelta := t.D.DerivRationalFunc(deltaBase)
		if dDelta == nil {
			return false
		}
	}
	return true
}

// projectToSubtower projects a tower element to a smaller prefix tower,
// keeping only coefficients for masks that exist in the subtower.
func projectToSubtower(e *SqrtTowerElem, subTower *SqrtTower) (*SqrtTowerElem, error) {
	if e == nil || subTower == nil {
		return nil, fmt.Errorf("projectToSubtower: nil input")
	}
	subDim := subTower.Dim()
	result := NewSqrtTowerElemZero(subTower)
	for i := 0; i < subDim && i < len(e.coeffs); i++ {
		result.coeffs[i] = valueOrZero(e.coeffs[i])
	}
	return result.Simplify(), nil
}

// towerSupportDimension returns the number of active (non-zero) basis components.
func towerSupportDimension(e *SqrtTowerElem) int {
	if e == nil {
		return 0
	}
	count := 0
	for _, c := range e.coeffs {
		if c != nil && !c.IsZero() {
			count++
		}
	}
	return count
}

// dominantMask returns the mask with the largest (simplest) non-zero coefficient,
// useful for heuristic simplifications.
func dominantMask(e *SqrtTowerElem) int {
	if e == nil || len(e.coeffs) == 0 {
		return 0
	}
	best := -1
	for i, c := range e.coeffs {
		if c != nil && !c.IsZero() {
			if best < 0 {
				best = i
			}
		}
	}
	if best < 0 {
		return 0
	}
	return best
}

func eliminationMultiplierT(A [][]*SqrtTowerElem, pivot, row int, t *SqrtTower, field *polynomial.DifferentialField) (*SqrtTowerElem, error) {
	aji := A[row][pivot]
	ajj := A[row][row]
	aii := A[pivot][pivot]
	aij := A[pivot][row]

	// Linear elimination case: aij = 0.
	if aij == nil || aij.IsZero() {
		f, err := ajj.Sub(aii) // (A_jj - A_ii)
		if err != nil {
			return nil, err
		}
		g := aji.Neg()
		m, ok, err := solveFirstOrderLinearT(f, g, t, field)
		if err != nil {
			return nil, err
		}
		if !ok || m == nil {
			return nil, fmt.Errorf("no elimination multiplier for entry (%d,%d)", row, pivot)
		}
		return m, nil
	}

	// Riccati elimination: allow tower coefficients if the reduced r lives in the base field.
	if !isBaseOnly(aij) || !isBaseOnly(aii) || !isBaseOnly(ajj) || !isBaseOnly(aji) {
		m, ok, err := solveRiccatiEliminationTowerBaseR(aij, aii, ajj, aji, t, row, pivot, field)
		if err != nil {
			return nil, err
		}
		if ok && m != nil {
			return m, nil
		}
		aCoeff := valueOrZeroT(aij, t)
		bCoeff, err := valueOrZeroT(aii, t).Sub(valueOrZeroT(ajj, t))
		if err != nil {
			return nil, err
		}
		cCoeff := valueOrZeroT(aji, t).Neg()

		// Try a base-field Riccati multiplier and verify in the full tower.
		aBase := valueOrZero(aij.coeffs[0])
		aiiBase := valueOrZero(aii.coeffs[0])
		ajjBase := valueOrZero(ajj.coeffs[0])
		ajiBase := valueOrZero(aji.coeffs[0])
		if mRF, ok := solveRiccatiEliminationRationalSearch(aBase, aiiBase, ajjBase, ajiBase, t.D, t.BaseVar, field); ok && mRF != nil {
			mT := NewSqrtTowerElemFromRF(t, mRF)
			okVerify, err := verifyRiccatiTowerSolution(mT, aCoeff, bCoeff, cCoeff)
			if err != nil {
				return nil, err
			}
			if okVerify {
				return mT, nil
			}
		}
		if mRF, ok := solveRiccatiEliminationHeuristic(aBase, aiiBase, ajjBase, ajiBase, t.D, field); ok && mRF != nil {
			mT := NewSqrtTowerElemFromRF(t, mRF)
			okVerify, err := verifyRiccatiTowerSolution(mT, aCoeff, bCoeff, cCoeff)
			if err != nil {
				return nil, err
			}
			if okVerify {
				return mT, nil
			}
		}
		if mQ, ok := solveRiccatiEliminationCase2Multiplier(aBase, aiiBase, ajjBase, ajiBase, t.D, t.BaseVar); ok && mQ != nil {
			mT, ok := towerElemFromQuadraticExpr(t, mQ)
			if !ok || mT == nil {
				return nil, &QuadraticExtensionRequiredError{Row: row, Pivot: pivot, M: mQ}
			}
			okVerify, err := verifyRiccatiTowerSolution(mT, aCoeff, bCoeff, cCoeff)
			if err != nil {
				return nil, err
			}
			if okVerify {
				return mT, nil
			}
		}
		if mT, ok, err := solveRiccatiEliminationTowerHeuristic(aij, aii, ajj, aji, t); err != nil {
			return nil, err
		} else if ok && mT != nil {
			return mT, nil
		}
		// Try full tower-recursive solver via omega transformation
		if mT, ok, err := solveRiccatiEliminationTowerRecursive(aCoeff, bCoeff, cCoeff, t, field); err != nil {
			return nil, err
		} else if ok && mT != nil {
			return mT, nil
		}
		return nil, &RiccatiTowerUnsupportedError{Row: row, Pivot: pivot}
	}

	// Delegate to the base-field eliminationMultiplier to reuse Kovacic Case-1/2 logic.
	// If this requires a quadratic extension √Δ and √Δ is already present in the tower,
	// we can lift the witness multiplier into the tower and continue.
	mRF, err := eliminationMultiplier(copyMatrix(sysFromTower(A).A), pivot, row, t.D, field, t.BaseVar)
	if err != nil {
		var qErr *QuadraticExtensionRequiredError
		if errors.As(err, &qErr) && qErr != nil && qErr.M != nil && qErr.M.Delta != nil {
			mT, ok := towerElemFromQuadraticExpr(t, qErr.M)
			if ok && mT != nil {
				return mT, nil
			}
		}
		return nil, err
	}
	return NewSqrtTowerElemFromRF(t, mRF), nil
}

func solveRiccatiEliminationTowerBaseR(aij, aii, ajj, aji *SqrtTowerElem, t *SqrtTower, row, pivot int, field *polynomial.DifferentialField) (*SqrtTowerElem, bool, error) {
	if t == nil || t.D == nil {
		return nil, false, fmt.Errorf("solveRiccatiEliminationTowerBaseR: missing tower/derivation")
	}

	a := valueOrZeroT(aij, t)
	b, err := valueOrZeroT(aii, t).Sub(valueOrZeroT(ajj, t))
	if err != nil {
		return nil, false, err
	}
	c := valueOrZeroT(aji, t).Neg()

	da, err := a.Deriv()
	if err != nil {
		return nil, false, err
	}
	logDerA, err := da.Div(a)
	if err != nil {
		return nil, false, err
	}
	p, err := b.Add(logDerA)
	if err != nil {
		return nil, false, err
	}
	p = p.Neg()

	q, err := a.Mul(c)
	if err != nil {
		return nil, false, err
	}

	half := polynomial.NewRationalConst(big.NewRat(1, 2))
	quarter := polynomial.NewRationalConst(big.NewRat(1, 4))

	dp, err := p.Deriv()
	if err != nil {
		return nil, false, err
	}
	dpHalf := scaleTowerElem(dp, half)
	p2, err := p.Mul(p)
	if err != nil {
		return nil, false, err
	}
	p2Quarter := scaleTowerElem(p2, quarter)
	r, err := dpHalf.Add(p2Quarter)
	if err != nil {
		return nil, false, err
	}
	r, err = r.Sub(q)
	if err != nil {
		return nil, false, err
	}

	if !isBaseOnly(r) {
		omega, ok, err := solveRiccatiOmegaTowerSingleBasis(r, t)
		if err != nil {
			return nil, false, err
		}
		if ok && omega != nil {
			m, okM, err := riccatiMultiplierFromOmegaTower(omega, p, a, b, c)
			if err != nil {
				return nil, false, err
			}
			if okM {
				return m, true, nil
			}
		}
		omega, ok, err = solveRiccatiOmegaTowerRecursiveWithField(r, t, field)
		if err != nil {
			return nil, false, err
		}
		if ok && omega != nil {
			m, okM, err := riccatiMultiplierFromOmegaTower(omega, p, a, b, c)
			if err != nil {
				return nil, false, err
			}
			if okM {
				return m, true, nil
			}
		}
		return nil, false, nil
	}

	rBase := valueOrZero(r.coeffs[0]).Simplify()
	constField := field
	if constField == nil {
		constField = towerFieldForConstants(t)
	}
	omegaRF, ok := solveRiccatiOmegaCase1Restricted(rBase, t.D, t.BaseVar, constField)
	if ok && omegaRF != nil {
		omega := NewSqrtTowerElemFromRF(t, omegaRF)
		m, okM, err := riccatiMultiplierFromOmegaTower(omega, p, a, b, c)
		if err != nil {
			return nil, false, err
		}
		if okM {
			return m, true, nil
		}
	}

	omegaQ, ok := solveRiccatiOmegaCase2Quadratic(rBase, t.D, t.BaseVar, constField)
	if !ok || omegaQ == nil {
		return nil, false, nil
	}

	omegaT, ok := towerElemFromQuadraticExpr(t, omegaQ)
	if !ok || omegaT == nil {
		return nil, false, &QuadraticExtensionRequiredError{Row: row, Pivot: pivot, M: omegaQ}
	}

	m, okM, err := riccatiMultiplierFromOmegaTower(omegaT, p, a, b, c)
	if err != nil {
		return nil, false, err
	}
	if okM {
		return m, true, nil
	}

	return nil, false, nil
}

func solveRiccatiEliminationTowerHeuristic(aij, aii, ajj, aji *SqrtTowerElem, t *SqrtTower) (*SqrtTowerElem, bool, error) {
	if t == nil || t.D == nil {
		return nil, false, fmt.Errorf("solveRiccatiEliminationTowerHeuristic: missing tower/derivation")
	}

	a := valueOrZeroT(aij, t)
	b, err := valueOrZeroT(aii, t).Sub(valueOrZeroT(ajj, t))
	if err != nil {
		return nil, false, err
	}
	c := valueOrZeroT(aji, t).Neg()

	one := NewSqrtTowerElemFromRF(t, polynomial.NewRationalOne())
	candidates := []*SqrtTowerElem{
		NewSqrtTowerElemZero(t),
		one,
		one.Neg(),
	}

	if aij != nil && !aij.IsZero() {
		if m, err := valueOrZeroT(aji, t).Div(a); err == nil {
			candidates = append(candidates, m)
		}
		if m, err := b.Neg().Div(a); err == nil {
			candidates = append(candidates, m)
		}
	}
	if b != nil && !b.IsZero() {
		if m, err := valueOrZeroT(aji, t).Neg().Div(b); err == nil {
			candidates = append(candidates, m)
		}
	}

	for _, m := range candidates {
		if m == nil {
			continue
		}
		ok, err := verifyRiccatiTowerSolution(m, a, b, c)
		if err != nil {
			return nil, false, err
		}
		if ok {
			return m.Simplify(), true, nil
		}
	}

	return nil, false, nil
}

// solveRiccatiEliminationTowerRecursive attempts to solve the Riccati equation
// m' + a*m² + b*m + c = 0 where a, b, c are tower elements, by converting to
// the omega form ω' + ω² = r and using the recursive tower solver.
//
// The transformation is: ω = a*m + p/2 where p = b + a'/a
// This gives ω' + ω² = r with r = p²/4 - p'/2 - a*c
func solveRiccatiEliminationTowerRecursive(a, b, c *SqrtTowerElem, t *SqrtTower, field *polynomial.DifferentialField) (*SqrtTowerElem, bool, error) {
	if t == nil || t.D == nil {
		return nil, false, fmt.Errorf("solveRiccatiEliminationTowerRecursive: missing tower/derivation")
	}
	if a == nil || a.IsZero() {
		// Linear case, not Riccati
		return nil, false, nil
	}
	if b == nil {
		b = NewSqrtTowerElemZero(t)
	}
	if c == nil {
		c = NewSqrtTowerElemZero(t)
	}

	// Compute p = b + a'/a
	da, err := a.Deriv()
	if err != nil {
		return nil, false, err
	}
	daOverA, err := da.Div(a)
	if err != nil {
		return nil, false, err
	}
	p, err := b.Add(daOverA)
	if err != nil {
		return nil, false, err
	}

	// Compute r = p²/4 - p'/2 - a*c
	pSquared, err := p.Mul(p)
	if err != nil {
		return nil, false, err
	}
	quarter := polynomial.NewRationalConst(big.NewRat(1, 4))
	pSqOver4 := scaleTowerElem(pSquared, quarter)

	dp, err := p.Deriv()
	if err != nil {
		return nil, false, err
	}
	half := polynomial.NewRationalConst(big.NewRat(1, 2))
	dpOver2 := scaleTowerElem(dp, half)

	ac, err := a.Mul(c)
	if err != nil {
		return nil, false, err
	}

	r, err := pSqOver4.Sub(dpOver2)
	if err != nil {
		return nil, false, err
	}
	r, err = r.Sub(ac)
	if err != nil {
		return nil, false, err
	}

	// Solve ω' + ω² = r recursively
	omega, ok, err := solveRiccatiOmegaTowerRecursiveWithField(r, t, field)
	if err != nil {
		return nil, false, err
	}
	if !ok || omega == nil {
		return nil, false, nil
	}

	// Convert back: m = (ω - p/2) / a
	pHalf := scaleTowerElem(p, half)
	omegaMinusPHalf, err := omega.Sub(pHalf)
	if err != nil {
		return nil, false, err
	}
	m, err := omegaMinusPHalf.Div(a)
	if err != nil {
		return nil, false, err
	}

	// Verify the solution
	ok, err = verifyRiccatiTowerSolution(m, a, b, c)
	if err != nil {
		return nil, false, err
	}
	if ok {
		return m.Simplify(), true, nil
	}

	return nil, false, nil
}

// solveRiccatiOmegaTowerSingleBasis attempts to solve w' + w^2 = r in the current tower
// by assuming w has support only on a single basis element (mask), i.e. w = v * e_mask.
// This requires r to have support only on the base component and that same mask.
func solveRiccatiOmegaTowerSingleBasis(r *SqrtTowerElem, t *SqrtTower) (*SqrtTowerElem, bool, error) {
	if r == nil || t == nil || t.D == nil {
		return nil, false, fmt.Errorf("solveRiccatiOmegaTowerSingleBasis: missing r/tower/derivation")
	}
	n := t.Dim()
	if n == 0 {
		return nil, false, fmt.Errorf("solveRiccatiOmegaTowerSingleBasis: empty tower")
	}

	mask := -1
	for i := 1; i < len(r.coeffs); i++ {
		coeff := r.coeffs[i]
		if coeff != nil && !coeff.IsZero() {
			if mask == -1 {
				mask = i
				continue
			}
			if mask != i {
				return nil, false, nil
			}
		}
	}
	if mask == -1 {
		return nil, false, nil
	}
	for i := 1; i < len(r.coeffs); i++ {
		if i == mask {
			continue
		}
		coeff := r.coeffs[i]
		if coeff != nil && !coeff.IsZero() {
			return nil, false, nil
		}
	}

	r0 := valueOrZero(r.coeffs[0]).Simplify()
	rMask := valueOrZero(r.coeffs[mask]).Simplify()

	basis := NewSqrtTowerElemZero(t)
	basis.coeffs[mask] = polynomial.NewRationalOne()
	deltaElem, err := basis.Mul(basis)
	if err != nil {
		return nil, false, err
	}
	if deltaElem == nil || !isBaseOnly(deltaElem) {
		return nil, false, nil
	}
	delta := valueOrZero(deltaElem.coeffs[0]).Simplify()
	if delta.IsZero() {
		return nil, false, nil
	}

	ratio := r0.Div(delta).Simplify()
	root := sqrtRational(ratio)
	if root == nil {
		return nil, false, nil
	}

	dbasis, err := basis.Deriv()
	if err != nil {
		return nil, false, err
	}
	if dbasis == nil || !isMaskOnly(dbasis, mask) {
		return nil, false, nil
	}
	mu := valueOrZero(dbasis.coeffs[mask]).Simplify()
	for _, sign := range []int{1, -1} {
		v := root
		if sign < 0 {
			v = v.Neg()
		}
		vPrime := t.D.DerivRationalFunc(v)
		if vPrime == nil {
			return nil, false, fmt.Errorf("solveRiccatiOmegaTowerSingleBasis: unable to differentiate v")
		}
		lhs := valueOrZero(vPrime).Add(mu.Mul(v)).Simplify()
		if lhs.Sub(rMask).Simplify().IsZero() {
			omega := NewSqrtTowerElemZero(t)
			omega.coeffs[mask] = v
			return omega.Simplify(), true, nil
		}
	}

	return nil, false, nil
}

func solveRiccatiOmegaTowerRecursive(r *SqrtTowerElem, t *SqrtTower) (*SqrtTowerElem, bool, error) {
	return solveRiccatiOmegaTowerRecursiveWithField(r, t, nil)
}

func solveRiccatiOmegaTowerRecursiveWithField(r *SqrtTowerElem, t *SqrtTower, field *polynomial.DifferentialField) (*SqrtTowerElem, bool, error) {
	if r == nil || t == nil || t.D == nil {
		return nil, false, fmt.Errorf("solveRiccatiOmegaTowerRecursive: missing r/tower/derivation")
	}
	if r.IsZero() {
		return NewSqrtTowerElemZero(t), true, nil
	}
	n := t.Dim()
	if n == 0 {
		return nil, false, fmt.Errorf("solveRiccatiOmegaTowerRecursive: empty tower")
	}
	if n == 1 || len(t.Deltas) == 0 {
		if !isBaseOnly(r) {
			return nil, false, nil
		}
		rBase := valueOrZero(r.coeffs[0]).Simplify()
		constField := field
		if constField == nil {
			constField = towerFieldForConstants(t)
		}
		omegaRF, ok := solveRiccatiOmegaCase1Restricted(rBase, t.D, t.BaseVar, constField)
		if ok && omegaRF != nil {
			return NewSqrtTowerElemFromRF(t, omegaRF), true, nil
		}
		omegaQ, ok := solveRiccatiOmegaCase2Quadratic(rBase, t.D, t.BaseVar, constField)
		if ok && omegaQ != nil {
			omegaT, ok := towerElemFromQuadraticExpr(t, omegaQ)
			if ok && omegaT != nil {
				return omegaT, true, nil
			}
			return nil, false, &QuadraticExtensionRequiredError{M: omegaQ}
		}
		return nil, false, nil
	}

	topIdx := len(t.Deltas) - 1
	subTower, err := t.Prefix(topIdx)
	if err != nil {
		return nil, false, err
	}
	r0, r1 := splitTowerElemTop(r, subTower, topIdx)

	if r1 == nil || r1.IsZero() {
		omega0, ok, err := solveRiccatiOmegaTowerRecursiveWithField(r0, subTower, field)
		if err != nil {
			return nil, false, err
		}
		if !ok || omega0 == nil {
			return nil, false, nil
		}
		omega := embedPrefixElem(omega0, t)
		okVerify, err := verifyRiccatiOmegaTowerSolution(omega, r)
		if err != nil {
			return nil, false, err
		}
		if okVerify {
			return omega, true, nil
		}
		return nil, false, nil
	}

	lambda := t.Lambdas[topIdx]
	delta := t.Deltas[topIdx]
	if lambda == nil || delta == nil {
		return nil, false, nil
	}
	v, ok, err := solveFirstOrderLinearT(lambda, r1, subTower, nil)
	if err == nil && ok && v != nil {
		v2, err := v.Mul(v)
		if err != nil {
			return nil, false, err
		}
		v2Delta, err := v2.Mul(delta)
		if err != nil {
			return nil, false, err
		}
		diff, err := v2Delta.Sub(r0)
		if err != nil {
			return nil, false, err
		}
		if diff.IsZero() {
			omega := mergeTowerElemTop(NewSqrtTowerElemZero(subTower), v, t, topIdx)
			okVerify, err := verifyRiccatiOmegaTowerSolution(omega, r)
			if err != nil {
				return nil, false, err
			}
			if okVerify {
				return omega, true, nil
			}
		}
	}

	omega, ok, err := solveRiccatiOmegaTowerProportionalR1(r, r0, r1, lambda, delta, subTower, t, topIdx)
	if err != nil {
		return nil, false, err
	}
	if ok && omega != nil {
		return omega, true, nil
	}

	return nil, false, nil
}

func towerFieldForConstants(t *SqrtTower) *polynomial.DifferentialField {
	if t == nil || t.D == nil {
		return nil
	}
	return &polynomial.DifferentialField{
		BaseVar: t.BaseVar,
		DerivOp: t.D,
	}
}

func riccatiMultiplierFromOmegaTower(omega, p, a, b, c *SqrtTowerElem) (*SqrtTowerElem, bool, error) {
	if omega == nil || p == nil || a == nil || b == nil || c == nil {
		return nil, false, fmt.Errorf("riccatiMultiplierFromOmegaTower: missing inputs")
	}
	half := polynomial.NewRationalConst(big.NewRat(1, 2))
	pHalf := scaleTowerElem(p, half)
	omegaMinus, err := omega.Sub(pHalf)
	if err != nil {
		return nil, false, err
	}
	uOverU := omegaMinus.Neg()
	m, err := uOverU.Div(a)
	if err != nil {
		return nil, false, err
	}
	ok, err := verifyRiccatiTowerSolution(m, a, b, c)
	if err != nil {
		return nil, false, err
	}
	if ok {
		return m, true, nil
	}
	return nil, false, nil
}

func solveRiccatiOmegaTowerProportionalR1(
	r, r0, r1, lambda, delta *SqrtTowerElem,
	subTower, fullTower *SqrtTower,
	topIdx int,
) (*SqrtTowerElem, bool, error) {
	if r1 == nil || r1.IsZero() {
		return nil, false, nil
	}
	if subTower == nil || subTower.D == nil || fullTower == nil {
		return nil, false, fmt.Errorf("solveRiccatiOmegaTowerProportionalR1: missing tower/derivation")
	}
	if !isBaseOnly(r0) || !isBaseOnly(r1) || !isBaseOnly(lambda) || !isBaseOnly(delta) {
		return solveRiccatiOmegaTowerProportionalR1Tower(r, r0, r1, lambda, delta, subTower, fullTower, topIdx)
	}

	r0RF := valueOrZero(r0.coeffs[0]).Simplify()
	r1RF := valueOrZero(r1.coeffs[0]).Simplify()
	lambdaRF := valueOrZero(lambda.coeffs[0]).Simplify()
	deltaRF := valueOrZero(delta.coeffs[0]).Simplify()

	if r1RF == nil || r1RF.IsZero() {
		return nil, false, nil
	}
	baseVar := subTower.BaseVar
	if baseVar == "" {
		baseVar = fullTower.BaseVar
	}
	if baseVar == "" {
		return nil, false, fmt.Errorf("solveRiccatiOmegaTowerProportionalR1: missing base variable")
	}
	constField := towerFieldForConstants(subTower)
	if !rfIsUnivariateRationalInVar(r0RF, baseVar, constField) ||
		!rfIsUnivariateRationalInVar(r1RF, baseVar, constField) ||
		!rfIsUnivariateRationalInVar(lambdaRF, baseVar, constField) ||
		!rfIsUnivariateRationalInVar(deltaRF, baseVar, constField) {
		return nil, false, nil
	}

	r1Prime := subTower.D.DerivRationalFunc(r1RF)
	if r1Prime == nil {
		return nil, false, nil
	}
	s := r1Prime.Div(r1RF).Add(lambdaRF).Simplify()
	sPrime := subTower.D.DerivRationalFunc(s)
	if sPrime == nil {
		return nil, false, nil
	}

	a4 := polynomial.NewRationalOne()
	a3 := s.Mul(polynomial.NewRationalConst(big.NewRat(-2, 1))).Simplify()
	a2 := s.Mul(s).Sub(sPrime.Mul(polynomial.NewRationalConst(big.NewRat(2, 1)))).Sub(r0RF.Mul(polynomial.NewRationalConst(big.NewRat(4, 1)))).Simplify()
	a1 := polynomial.NewRationalZero()
	a0 := r1RF.Mul(r1RF).Mul(deltaRF).Mul(polynomial.NewRationalConst(big.NewRat(4, 1))).Simplify()

	candidates := proportionalR1Candidates(a4, a3, a2, a1, a0, baseVar)
	if len(candidates) == 0 {
		return nil, false, nil
	}

	half := polynomial.NewRationalConst(big.NewRat(1, 2))
	for _, c := range candidates {
		if c == nil || c.Sign() == 0 {
			continue
		}
		cRF := polynomial.NewRationalConst(c)
		vRF := r1RF.Div(cRF).Simplify()
		uRF := cRF.Sub(s).Mul(half).Simplify()

		uElem := NewSqrtTowerElemFromRF(subTower, uRF)
		vElem := NewSqrtTowerElemFromRF(subTower, vRF)
		omega := mergeTowerElemTop(uElem, vElem, fullTower, topIdx)
		okVerify, err := verifyRiccatiOmegaTowerSolution(omega, r)
		if err != nil {
			return nil, false, err
		}
		if okVerify {
			return omega, true, nil
		}
	}

	return nil, false, nil
}

func solveRiccatiOmegaTowerProportionalR1Tower(
	r, r0, r1, lambda, delta *SqrtTowerElem,
	subTower, fullTower *SqrtTower,
	topIdx int,
) (*SqrtTowerElem, bool, error) {
	if r1 == nil || r1.IsZero() {
		return nil, false, nil
	}
	if subTower == nil || subTower.D == nil || fullTower == nil {
		return nil, false, fmt.Errorf("solveRiccatiOmegaTowerProportionalR1Tower: missing tower/derivation")
	}
	if r0 == nil || r1 == nil || lambda == nil || delta == nil {
		return nil, false, nil
	}

	r1Prime, err := r1.Deriv()
	if err != nil {
		return nil, false, err
	}
	s, err := r1Prime.Div(r1)
	if err != nil {
		return nil, false, err
	}
	s, err = s.Add(lambda)
	if err != nil {
		return nil, false, err
	}
	sPrime, err := s.Deriv()
	if err != nil {
		return nil, false, err
	}

	one := NewSqrtTowerElemFromRF(subTower, polynomial.NewRationalOne())
	twoRF := polynomial.NewRationalConst(big.NewRat(2, 1))
	fourRF := polynomial.NewRationalConst(big.NewRat(4, 1))

	a4 := one
	a3 := scaleTowerElem(s, twoRF).Neg()
	s2, err := s.Mul(s)
	if err != nil {
		return nil, false, err
	}
	twoSPrime := scaleTowerElem(sPrime, twoRF)
	fourR0 := scaleTowerElem(r0, fourRF)
	a2, err := s2.Sub(twoSPrime)
	if err != nil {
		return nil, false, err
	}
	a2, err = a2.Sub(fourR0)
	if err != nil {
		return nil, false, err
	}
	a1 := NewSqrtTowerElemZero(subTower)
	r1Sq, err := r1.Mul(r1)
	if err != nil {
		return nil, false, err
	}
	r1SqDelta, err := r1Sq.Mul(delta)
	if err != nil {
		return nil, false, err
	}
	a0 := scaleTowerElem(r1SqDelta, fourRF)

	baseVar := subTower.BaseVar
	if baseVar == "" {
		baseVar = fullTower.BaseVar
	}
	if baseVar == "" {
		return nil, false, fmt.Errorf("solveRiccatiOmegaTowerProportionalR1Tower: missing base variable")
	}

	candidates := proportionalR1CandidatesTower(a4, a3, a2, a1, a0, baseVar)
	if len(candidates) == 0 {
		return nil, false, nil
	}

	halfRF := polynomial.NewRationalConst(big.NewRat(1, 2))
	for _, c := range candidates {
		if c == nil || c.Sign() == 0 {
			continue
		}
		cRF := polynomial.NewRationalConst(c)
		cElem := NewSqrtTowerElemFromRF(subTower, cRF)
		v, err := r1.Div(cElem)
		if err != nil {
			continue
		}
		cMinusS, err := cElem.Sub(s)
		if err != nil {
			continue
		}
		u := scaleTowerElem(cMinusS, halfRF)

		omega := mergeTowerElemTop(u, v, fullTower, topIdx)
		okVerify, err := verifyRiccatiOmegaTowerSolution(omega, r)
		if err != nil {
			return nil, false, err
		}
		if okVerify {
			return omega, true, nil
		}
	}

	return nil, false, nil
}

func verifyRiccatiOmegaTowerSolution(omega, r *SqrtTowerElem) (bool, error) {
	if omega == nil || r == nil {
		return false, fmt.Errorf("verifyRiccatiOmegaTowerSolution: missing inputs")
	}
	dw, err := omega.Deriv()
	if err != nil {
		return false, err
	}
	w2, err := omega.Mul(omega)
	if err != nil {
		return false, err
	}
	sum, err := dw.Add(w2)
	if err != nil {
		return false, err
	}
	diff, err := sum.Sub(r)
	if err != nil {
		return false, err
	}
	return diff.IsZero(), nil
}

func proportionalR1Candidates(
	a4, a3, a2, a1, a0 *polynomial.RationalFunc,
	baseVar string,
) []*big.Rat {
	if baseVar == "" {
		return nil
	}
	samplePoints := []int{0, 1, -1, 2, -2, 3, -3}
	candidateMap := make(map[string]*big.Rat)

	for _, x0 := range samplePoints {
		a4v, ok := evalRationalFuncAtInt(a4, baseVar, x0)
		if !ok || a4v.Sign() == 0 {
			continue
		}
		a3v, ok := evalRationalFuncAtInt(a3, baseVar, x0)
		if !ok {
			continue
		}
		a2v, ok := evalRationalFuncAtInt(a2, baseVar, x0)
		if !ok {
			continue
		}
		a1v, ok := evalRationalFuncAtInt(a1, baseVar, x0)
		if !ok {
			continue
		}
		a0v, ok := evalRationalFuncAtInt(a0, baseVar, x0)
		if !ok {
			continue
		}

		roots := rationalRootsFromCoeffs([]*big.Rat{a4v, a3v, a2v, a1v, a0v})
		for _, r := range roots {
			if r == nil || r.Sign() == 0 {
				continue
			}
			candidateMap[r.String()] = r
		}
		if len(candidateMap) > 0 {
			break
		}
	}

	if len(candidateMap) == 0 {
		return nil
	}
	out := make([]*big.Rat, 0, len(candidateMap))
	for _, r := range candidateMap {
		out = append(out, r)
	}
	return out
}

func proportionalR1CandidatesTower(
	a4, a3, a2, a1, a0 *SqrtTowerElem,
	baseVar string,
) []*big.Rat {
	if baseVar == "" {
		return nil
	}
	samplePoints := []int{0, 1, -1, 2, -2, 3, -3, 4, -4, 5, -5}
	candidateMap := make(map[string]*big.Rat)

	for _, x0 := range samplePoints {
		a4v, ok := evalSqrtTowerElemAtInt(a4, baseVar, x0)
		if !ok || a4v.Sign() == 0 {
			continue
		}
		a3v, ok := evalSqrtTowerElemAtInt(a3, baseVar, x0)
		if !ok {
			continue
		}
		a2v, ok := evalSqrtTowerElemAtInt(a2, baseVar, x0)
		if !ok {
			continue
		}
		a1v, ok := evalSqrtTowerElemAtInt(a1, baseVar, x0)
		if !ok {
			continue
		}
		a0v, ok := evalSqrtTowerElemAtInt(a0, baseVar, x0)
		if !ok {
			continue
		}

		roots := rationalRootsFromCoeffs([]*big.Rat{a4v, a3v, a2v, a1v, a0v})
		for _, r := range roots {
			if r == nil || r.Sign() == 0 {
				continue
			}
			candidateMap[r.String()] = r
		}
		if len(candidateMap) > 0 {
			break
		}
	}

	if len(candidateMap) == 0 {
		return nil
	}
	out := make([]*big.Rat, 0, len(candidateMap))
	for _, r := range candidateMap {
		out = append(out, r)
	}
	return out
}

func evalRationalFuncAtInt(r *polynomial.RationalFunc, varName string, value int) (*big.Rat, bool) {
	if r == nil || r.IsZero() {
		return big.NewRat(0, 1), true
	}
	num, ok := evalPolyMVAtInt(r.Num, varName, value)
	if !ok {
		return nil, false
	}
	den, ok := evalPolyMVAtInt(r.Den, varName, value)
	if !ok || den.Sign() == 0 {
		return nil, false
	}
	return new(big.Rat).Quo(num, den), true
}

func evalSqrtTowerElemAtInt(e *SqrtTowerElem, baseVar string, value int) (*big.Rat, bool) {
	if e == nil || e.IsZero() {
		return big.NewRat(0, 1), true
	}
	t := e.Tower
	if t == nil {
		if len(e.coeffs) == 0 {
			return big.NewRat(0, 1), true
		}
		return evalRationalFuncAtInt(e.coeffs[0], baseVar, value)
	}
	if baseVar == "" {
		baseVar = t.BaseVar
	}
	if baseVar == "" {
		return nil, false
	}

	n := len(t.Deltas)
	if n == 0 {
		if len(e.coeffs) == 0 {
			return big.NewRat(0, 1), true
		}
		return evalRationalFuncAtInt(e.coeffs[0], baseVar, value)
	}

	alphaVals := make([]*big.Rat, n)
	for i := 0; i < n; i++ {
		delta := t.Deltas[i]
		if delta == nil {
			return nil, false
		}
		deltaVal, ok := evalSqrtTowerElemAtInt(delta, baseVar, value)
		if !ok || deltaVal == nil {
			return nil, false
		}
		sqrtDelta, ok := sqrtRatIfSquare(deltaVal)
		if !ok || sqrtDelta == nil {
			return nil, false
		}
		alphaVals[i] = sqrtDelta
	}

	monomVals := make([]*big.Rat, 1<<n)
	monomVals[0] = big.NewRat(1, 1)
	for mask := 1; mask < len(monomVals); mask++ {
		bit := bits.TrailingZeros(uint(mask))
		prev := mask & (mask - 1)
		if bit < 0 || bit >= n {
			return nil, false
		}
		monomVals[mask] = new(big.Rat).Mul(monomVals[prev], alphaVals[bit])
	}

	sum := big.NewRat(0, 1)
	for mask, coeff := range e.coeffs {
		if coeff == nil || coeff.IsZero() {
			continue
		}
		coeffVal, ok := evalRationalFuncAtInt(coeff, baseVar, value)
		if !ok || coeffVal == nil {
			return nil, false
		}
		term := new(big.Rat).Mul(coeffVal, monomVals[mask])
		sum.Add(sum, term)
	}
	return sum, true
}

func evalPolyMVAtInt(p *polynomial.PolyMV, varName string, value int) (*big.Rat, bool) {
	if p == nil || p.IsZero() {
		return big.NewRat(0, 1), true
	}
	if !polyMVContainsVar(p, varName) {
		if p.Var != "" {
			return nil, false
		}
		if p.Const == nil {
			return big.NewRat(0, 1), true
		}
		return new(big.Rat).Set(p.Const), true
	}
	if p.Var != varName {
		return nil, false
	}

	result := big.NewRat(0, 1)
	if p.Const != nil && p.Const.Sign() != 0 {
		result.Add(result, p.Const)
	}
	for t := p.Head; t != nil; t = t.Next {
		coeff, ok := evalPolyMVAtInt(t.Coeff, varName, value)
		if !ok {
			return nil, false
		}
		if coeff.Sign() == 0 {
			continue
		}
		pow := new(big.Int).Exp(big.NewInt(int64(value)), big.NewInt(int64(t.Exp)), nil)
		term := new(big.Rat).Set(coeff)
		term.Mul(term, new(big.Rat).SetInt(pow))
		result.Add(result, term)
	}
	return result, true
}

func rationalRootsFromCoeffs(coeffs []*big.Rat) []*big.Rat {
	if len(coeffs) == 0 {
		return nil
	}
	deg := len(coeffs) - 1
	for deg > 0 {
		if coeffs[0] != nil && coeffs[0].Sign() != 0 {
			break
		}
		coeffs = coeffs[1:]
		deg--
	}
	if deg <= 0 {
		return nil
	}

	denLcm := big.NewInt(1)
	for _, c := range coeffs {
		if c == nil {
			continue
		}
		den := c.Denom()
		if den.Sign() == 0 {
			return nil
		}
		denLcm = lcmBigInt(denLcm, den)
	}
	intCoeffs := make([]*big.Int, len(coeffs))
	for i, c := range coeffs {
		if c == nil {
			intCoeffs[i] = big.NewInt(0)
			continue
		}
		tmp := new(big.Rat).Mul(c, new(big.Rat).SetInt(denLcm))
		if !tmp.IsInt() {
			return nil
		}
		intCoeffs[i] = tmp.Num()
	}

	lead := intCoeffs[0]
	constTerm := intCoeffs[len(intCoeffs)-1]
	if lead.Sign() == 0 {
		return nil
	}
	if constTerm.Sign() == 0 {
		return []*big.Rat{big.NewRat(0, 1)}
	}

	leadInt, okLead := bigIntToInt64Abs(lead)
	constInt, okConst := bigIntToInt64Abs(constTerm)
	if !okLead || !okConst {
		return nil
	}
	numDivs := intDivisors(constInt)
	denDivs := intDivisors(leadInt)

	candidates := make([]*big.Rat, 0)
	seen := make(map[string]bool)
	for _, p := range numDivs {
		for _, q := range denDivs {
			if q == 0 {
				continue
			}
			for _, sign := range []int64{1, -1} {
				r := big.NewRat(sign*p, q)
				key := r.String()
				if seen[key] {
					continue
				}
				seen[key] = true
				if evalRatPoly(coeffs, r).Sign() == 0 {
					candidates = append(candidates, r)
				}
			}
		}
	}

	return candidates
}

func evalRatPoly(coeffs []*big.Rat, x *big.Rat) *big.Rat {
	if len(coeffs) == 0 {
		return big.NewRat(0, 1)
	}
	acc := big.NewRat(0, 1)
	for _, c := range coeffs {
		acc.Mul(acc, x)
		if c != nil {
			acc.Add(acc, c)
		}
	}
	return acc
}

func intDivisors(n int64) []int64 {
	if n < 0 {
		n = -n
	}
	if n == 0 {
		return []int64{0}
	}
	divs := make([]int64, 0)
	limit := int64(math.Sqrt(float64(n)))
	for i := int64(1); i <= limit; i++ {
		if n%i == 0 {
			divs = append(divs, i)
			if i != n/i {
				divs = append(divs, n/i)
			}
		}
	}
	return divs
}

func lcmBigInt(a, b *big.Int) *big.Int {
	if a.Sign() == 0 {
		return new(big.Int).Set(b)
	}
	if b.Sign() == 0 {
		return new(big.Int).Set(a)
	}
	g := new(big.Int).GCD(nil, nil, a, b)
	absA := new(big.Int).Abs(a)
	absB := new(big.Int).Abs(b)
	tmp := new(big.Int).Div(absA, g)
	return tmp.Mul(tmp, absB)
}

func bigIntToInt64Abs(v *big.Int) (int64, bool) {
	if v == nil {
		return 0, false
	}
	abs := new(big.Int).Abs(v)
	if abs.BitLen() > 62 {
		return 0, false
	}
	return abs.Int64(), true
}

func verifyRiccatiTowerSolution(m, a, b, c *SqrtTowerElem) (bool, error) {
	if m == nil || a == nil || b == nil || c == nil {
		return false, fmt.Errorf("verifyRiccatiTowerSolution: missing inputs")
	}
	t := m.Tower
	if t == nil {
		return false, fmt.Errorf("verifyRiccatiTowerSolution: missing tower")
	}

	dm, err := m.Deriv()
	if err != nil {
		return false, err
	}
	m2, err := m.Mul(m)
	if err != nil {
		return false, err
	}
	rhs, err := a.Mul(m2)
	if err != nil {
		return false, err
	}
	bm, err := b.Mul(m)
	if err != nil {
		return false, err
	}
	rhs, err = rhs.Add(bm)
	if err != nil {
		return false, err
	}
	rhs, err = rhs.Add(c)
	if err != nil {
		return false, err
	}
	res, err := dm.Sub(rhs)
	if err != nil {
		return false, err
	}
	return res.IsZero(), nil
}

func valueOrZeroT(e *SqrtTowerElem, t *SqrtTower) *SqrtTowerElem {
	if e == nil {
		return NewSqrtTowerElemZero(t)
	}
	return e
}

// sysFromTower is a small adapter to reuse eliminationMultiplier (rational) logic on the current
// base-field coefficients. It is only valid when all entries are base-only.
func sysFromTower(A [][]*SqrtTowerElem) *CoupledODESystem {
	n := len(A)
	AA := make([][]*polynomial.RationalFunc, n)
	for i := 0; i < n; i++ {
		AA[i] = make([]*polynomial.RationalFunc, n)
		for j := 0; j < n; j++ {
			if A[i][j] == nil || len(A[i][j].coeffs) == 0 {
				AA[i][j] = polynomial.NewRationalZero()
				continue
			}
			AA[i][j] = valueOrZero(A[i][j].coeffs[0])
		}
	}
	return &CoupledODESystem{A: AA}
}

func towerElemFromQuadraticExpr(t *SqrtTower, q *QuadraticExpr) (*SqrtTowerElem, bool) {
	if t == nil || q == nil || q.Delta == nil {
		return nil, false
	}
	// 1. Check if q.Delta is a square in base field (equivalent to delta=1)
	if s := sqrtRational(q.Delta); s != nil {
		out := NewSqrtTowerElemZero(t)
		term := valueOrZero(q.B).Mul(s).Simplify()
		out.coeffs[0] = valueOrZero(q.A).Add(term).Simplify()
		return out.Simplify(), true
	}

	// 2. Try to find if q.Delta is equivalent to any existing tower delta (up to squares)
	matchIdx := -1
	var scale *polynomial.RationalFunc // s such that q.Delta = s^2 * t.Deltas[i]

	for i, d := range t.Deltas {
		if d == nil || !isBaseOnly(d) || len(d.coeffs) == 0 {
			continue
		}
		// check if q.Delta / d is a square
		ratio := q.Delta.Div(valueOrZero(d.coeffs[0])).Simplify()
		s := sqrtRational(ratio)
		if s != nil {
			matchIdx = i
			scale = s
			break
		}
	}

	if matchIdx < 0 {
		return nil, false
	}

	// We found q.Delta = s^2 * d_i
	// So sqrt(q.Delta) = s * sqrt(d_i) = s * alpha_i
	// m = A + B * sqrt(q.Delta) = A + (B*s) * alpha_i

	out := NewSqrtTowerElemZero(t)
	out.coeffs[0] = valueOrZero(q.A) // Constant part

	// Basis coefficient for alpha_i is at mask (1 << matchIdx)
	// Coeff is B * s
	bs := valueOrZero(q.B).Mul(scale).Simplify()
	out.coeffs[1<<matchIdx] = bs

	return out.Simplify(), true
}

// sqrtRational returns s such that r = s^2, or nil if r is not a square.
func sqrtRational(r *polynomial.RationalFunc) *polynomial.RationalFunc {
	if r == nil {
		return nil
	}
	if r.IsZero() {
		return polynomial.NewRationalZero()
	}
	r = r.Simplify()

	sNum := sqrtPolyMV(r.Num)
	if sNum == nil {
		return nil
	}
	sDen := sqrtPolyMV(r.Den)
	if sDen == nil {
		return nil
	}
	return polynomial.NewRationalFunc(sNum, sDen).Simplify()
}

// sqrtPolyMV returns s such that p = s^2, or nil.
func sqrtPolyMV(p *polynomial.PolyMV) *polynomial.PolyMV {
	if p == nil {
		return nil
	}
	if p.IsZero() {
		return polynomial.NewPolyZero()
	}
	if p.IsConstant() {
		return sqrtRatIfSquarePoly(p.Const)
	}

	// Check sign
	if p.Sign() < 0 {
		return nil
	}

	// Using Yun's squarefree factorization structure:
	// P = S1^1 * S2^2 * S3^3 * ...
	// If P is square, all odd S_i must be 1.
	// sqrt(P) = S2^1 * S3^?] No, S3 is odd power.
	// P is square <=> S_odd = 1.
	// sqrt(P) = product_{k=2,4,...} S_k ^ (k/2).

	// We need the full factorization helper.
	// Since we implemented squarefreeKernel using Yun's logic, we can adapt it or reuse Squarefree from polynomial package
	// via conversion (if we had it) or just reimplement the loop to capture all factors.

	// Re-implement Yun's loop to collect factors
	pPrime := polyMVDeriv(p)
	if pPrime.IsZero() {
		// p is constant in main var, but might have other vars?
		// For PolyMV, if derivative is zero, it's constant.
		// (Assuming char 0 and no other variables hidden in "constant" coefficients that effectively depend on main var -
		// but structure enforces simple hierarchy).
		if p.IsConstant() {
			return sqrtRatIfSquarePoly(p.Const)
		}
		// If coefficients are not constants but other polys? Recursion needed?
		// PolyMVDeriv assumes main var only.
		// For now, assume simplified structure where if p != constant, deriv != 0.
		// (Unless p = y^2? but then it is constant wrt x).
		// If p is effectively constant w.r.t its main var, we recurse on content?
		return sqrtPolyMV(p.Head.Coeff) // only if term 0?
	}

	g := polynomial.PolyMVGCD(p, pPrime)
	c, _ := polynomial.PolyMVExactDiv(p, g)
	pPrimeOverG, _ := polynomial.PolyMVExactDiv(pPrime, g)
	diffC := polyMVDeriv(c)
	d := pPrimeOverG.Sub(diffC)

	res := polynomial.NewPolyConst(big.NewRat(1, 1))
	i := 1

	for !c.IsConstant() {
		si := polynomial.PolyMVGCD(c, d)

		// If i is odd, Si must be 1 (unit) for P to be a square
		if i%2 != 0 {
			if !si.IsConstant() { // Check if effectively constant 1
				return nil
			}
		} else {
			// i is even, contribute Si ^ (i/2) to sqrt
			exponent := i / 2
			term := si
			for k := 1; k < exponent; k++ {
				term = term.Mul(si)
			}
			res = res.Mul(term)
		}

		cNew, _ := polynomial.PolyMVExactDiv(c, si)
		c = cNew
		dOverSi, _ := polynomial.PolyMVExactDiv(d, si)
		diffC = polyMVDeriv(c)
		d = dOverSi.Sub(diffC)
		i++
	}

	// Also need to handle content (constant factor)
	// P = content * primPart.
	// We processed primPart (mostly, except Yun starts with gcd(P, P') which might drop content if content deriv is 0).
	// Wait, Yun works on primitive part usually.

	// Correct approach: content first.
	cont := p.Content()
	prim := p.PrimitivePart()

	sqrtCont := sqrtPolyMV(cont) // Recurse for content
	if sqrtCont == nil {
		return nil
	}

	// Now sqrt of primitive part using Yun on prim
	// Reuse logic above but call it on `prim`

	// ... (Yun logic on prim) ...
	// To avoid code duplication, let's just use the loop above on `prim`

	// Actually, easier check:
	// A = sqrt(P). We can try to construct it.
	// Or relies on isSquareInBase?

	// Let's defer to a simplified loop for `prim`
	sqrtPrim := sqrtPrimitiveYun(prim)
	if sqrtPrim == nil {
		return nil
	}

	return sqrtCont.Mul(sqrtPrim)
}

func sqrtRatIfSquarePoly(r *big.Rat) *polynomial.PolyMV {
	// ... helper
	num := r.Num()
	den := r.Denom()
	sNum := new(big.Int).Sqrt(num)
	if new(big.Int).Mul(sNum, sNum).Cmp(num) != 0 {
		return nil
	}
	sDen := new(big.Int).Sqrt(den)
	if new(big.Int).Mul(sDen, sDen).Cmp(den) != 0 {
		return nil
	}
	res := new(big.Rat).SetFrac(sNum, sDen)
	return polynomial.NewPolyConst(res)
}

func sqrtPrimitiveYun(p *polynomial.PolyMV) *polynomial.PolyMV {
	if p.IsConstant() {
		return polynomial.NewPolyConst(big.NewRat(1, 1))
	}
	pPrime := polyMVDeriv(p)
	g := polynomial.PolyMVGCD(p, pPrime)
	c, _ := polynomial.PolyMVExactDiv(p, g)
	pPrimeOverG, _ := polynomial.PolyMVExactDiv(pPrime, g)
	diffC := polyMVDeriv(c)
	d := pPrimeOverG.Sub(diffC)

	res := polynomial.NewPolyConst(big.NewRat(1, 1))
	i := 1
	for !c.IsConstant() {
		si := polynomial.PolyMVGCD(c, d)
		if i%2 != 0 {
			if !si.IsConstant() {
				return nil
			}
		} else {
			exponent := i / 2
			term := si
			for k := 1; k < exponent; k++ {
				term = term.Mul(si) // fast exponentiation better but loop ok
			}
			res = res.Mul(term)
		}
		cNew, _ := polynomial.PolyMVExactDiv(c, si)
		c = cNew
		dOverSi, _ := polynomial.PolyMVExactDiv(d, si)
		diffC = polyMVDeriv(c)
		d = dOverSi.Sub(diffC)
		i++
	}

	// If the reconstructed square doesn't match original (due to units/signs), fail?
	// Yun gives S_i. P = Prod S_i^i.
	// We constructed R = Prod S_{2k}^k.
	// R^2 = Prod S_{2k}^{2k}.
	// If all S_{odd} were 1, then R^2 = P (up to unit).
	// Since we checked !si.IsConstant for odd i, we are good up to sign.
	// p is primitive, sign is +? (polyMV usually has sign).
	// If p sign is negative, we returned nil earlier.
	return res
}

func solveUpperTriangularMatrixT(A [][]*SqrtTowerElem, B []*SqrtTowerElem, t *SqrtTower, field *polynomial.DifferentialField) ([]*SqrtTowerElem, error) {
	n := len(B)
	solutions := make([]*SqrtTowerElem, n)
	for i := range solutions {
		solutions[i] = NewSqrtTowerElemZero(t)
	}

	for i := n - 1; i >= 0; i-- {
		rhs := B[i]
		for j := i + 1; j < n; j++ {
			aij := A[i][j]
			if aij == nil || aij.IsZero() {
				continue
			}
			prod, err := aij.Mul(solutions[j])
			if err != nil {
				return nil, err
			}
			rhs, err = rhs.Sub(prod)
			if err != nil {
				return nil, err
			}
		}

		aDiag := A[i][i]
		y, ok, err := solveFirstOrderLinearT(aDiag, rhs, t, field)
		if err != nil {
			return nil, fmt.Errorf("solve failed at component %d: %w", i, err)
		}
		if !ok || y == nil {
			return nil, fmt.Errorf("no solution for component %d", i)
		}
		solutions[i] = y
	}

	return solutions, nil
}

// solveFirstOrderLinearT solves D(y) + f*y = g in the current tower by expanding into the
// basis and solving a coupled base-field system for the coefficients.
func solveFirstOrderLinearT(f, g *SqrtTowerElem, t *SqrtTower, field *polynomial.DifferentialField) (*SqrtTowerElem, bool, error) {
	if t == nil || t.D == nil {
		return nil, false, fmt.Errorf("solveFirstOrderLinearT: missing tower/derivation")
	}
	if f == nil {
		f = NewSqrtTowerElemZero(t)
	}
	if g == nil {
		g = NewSqrtTowerElemZero(t)
	}
	A := [][]*SqrtTowerElem{{f}}
	B := []*SqrtTowerElem{g}
	baseA, baseB, err := expandTowerSystemToBase(A, B, t)
	if err != nil {
		return nil, false, err
	}

	baseSys := &CoupledODESystem{
		A:        baseA,
		B:        baseB,
		D:        t.D,
		FieldVar: t.BaseVar,
		Field:    field,
	}

	coeffSol, err := baseSys.Solve()
	if err != nil {
		// If the base solver needs a quadratic extension √Δ and √Δ is already in the current
		// tower, solve the coefficient system using the (non-recursive) quadratic solver path.
		var qErr *QuadraticExtensionRequiredError
		if errors.As(err, &qErr) && qErr != nil && qErr.M != nil && qErr.M.Delta != nil {
			inTower := towerHasBaseDelta(t, qErr.M.Delta)
			if inTower {
				qSol, qErr2 := baseSys.solveFullCouplingQuadratic(t.BaseVar, qErr.M.Delta)
				if qErr2 != nil {
					return nil, false, qErr2
				}
				coeffSol = make([]*polynomial.RationalFunc, len(qSol))
				for i := range qSol {
					if qSol[i] == nil {
						return nil, false, fmt.Errorf("solveFirstOrderLinearT: nil quadratic solution at %d", i)
					}
					if qSol[i].B != nil && !qSol[i].B.IsZero() {
						return nil, false, fmt.Errorf("solveFirstOrderLinearT: coefficient solution requires non-base quadratic components")
					}
					coeffSol[i] = valueOrZero(qSol[i].A)
				}
				err = nil
			}
		}
		if err != nil {
			return nil, false, err
		}
	}
	n := t.Dim()
	if len(coeffSol) != n {
		return nil, false, fmt.Errorf("solveFirstOrderLinearT: unexpected solution length %d", len(coeffSol))
	}

	out := NewSqrtTowerElemZero(t)
	for i := 0; i < n; i++ {
		out.coeffs[i] = valueOrZero(coeffSol[i])
	}
	return out.Simplify(), true, nil
}

func solveExpandedSystemLinearFallback(
	A [][]*polynomial.RationalFunc,
	B []*polynomial.RationalFunc,
	D *polynomial.DiffOperator,
	baseVar string,
	field *polynomial.DifferentialField,
) ([]*polynomial.RationalFunc, error) {
	if D == nil {
		return nil, fmt.Errorf("solveExpandedSystemLinearFallback: nil derivation")
	}
	if baseVar == "" {
		return nil, fmt.Errorf("solveExpandedSystemLinearFallback: empty base variable")
	}
	n := len(B)
	if n == 0 {
		return nil, nil
	}
	sys := &GeneralCoupledSystem{
		N:       n,
		A:       A,
		G:       B,
		D:       D,
		BaseVar: baseVar,
		Field:   field,
	}
	return solveFullSystem(sys)
}
