package algebraic

import (
	"ferratica/polynomial"
	"errors"
	"fmt"
	"math/big"
)

// SolveLiouvillian attempts to solve D(G) + A·G = B allowing a single quadratic
// algebraic extension K(√Δ) when required by Riccati elimination.
//
// Returned solutions are elements of the form u + v*√Δ, represented as QuadraticExpr.
func (sys *CoupledODESystem) SolveLiouvillian() ([]*QuadraticExpr, error) {
	// First try the rational solver path directly (without Solve()-level escalation),
	// then lift to QuadraticExpr with Δ=0.
	rSol, err := sys.solveFullRationalOnly()
	if err == nil {
		out := make([]*QuadraticExpr, len(rSol))
		zeroDelta := polynomial.NewRationalZero()
		for i := range rSol {
			out[i] = NewQuadraticExpr(valueOrZero(rSol[i]), polynomial.NewRationalZero(), zeroDelta)
		}
		return out, nil
	}

	// If we specifically need a quadratic extension, re-run in that extension.
	var qErr *QuadraticExtensionRequiredError
	if errors.As(err, &qErr) && qErr != nil && qErr.M != nil && qErr.M.Delta != nil && !qErr.M.Delta.IsZero() {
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

		solQ, errQ := sys.solveFullCouplingQuadratic(fieldVar, qErr.M.Delta.Simplify())
		if errQ == nil {
			return solQ, nil
		}

		// Fall back to the tower solver when quadratic elimination needs deeper extensions.
		towerSol, errT := sys.SolveLiouvillianTower()
		if errT != nil {
			return nil, errQ
		}
		return towerSolutionToQuadratic(towerSol)
	}

	// If a deeper tower witness is already available, route directly to the tower solver.
	var gErr *GeneralExtensionRequiredError
	if errors.As(err, &gErr) {
		towerSol, errT := sys.SolveLiouvillianTower()
		if errT != nil {
			return nil, err
		}
		return towerSolutionToQuadratic(towerSol)
	}

	return nil, err
}

type RiccatiQuadraticUnsupportedError struct {
	Row   int
	Pivot int
}

func (e *RiccatiQuadraticUnsupportedError) Error() string {
	if e == nil {
		return "Riccati elimination unsupported in quadratic extension"
	}
	return fmt.Sprintf("Riccati elimination unsupported in quadratic extension for entry (%d,%d)", e.Row, e.Pivot)
}

type coupledGaugeTransformQ struct {
	row int
	col int
	m   *QuadraticExpr
}

type quadraticRDEContext struct {
	baseVar  string
	thetaVar string
	delta    *polynomial.RationalFunc
	minPoly  *polynomial.PolyOverField
	field    *polynomial.DifferentialField
}

func newQuadraticRDEContext(D *polynomial.DiffOperator, baseVar string, delta *polynomial.RationalFunc) (*quadraticRDEContext, error) {
	if D == nil {
		return nil, fmt.Errorf("newQuadraticRDEContext: nil derivation")
	}
	if baseVar == "" {
		return nil, fmt.Errorf("newQuadraticRDEContext: empty base variable")
	}
	if delta == nil || delta.IsZero() {
		return nil, fmt.Errorf("newQuadraticRDEContext: missing/zero delta")
	}

	thetaVar := "y"
	if thetaVar == baseVar {
		thetaVar = "y1"
	}

	field := polynomial.NewDifferentialField(baseVar)
	for v, dv := range D.VarDeriv {
		field.DerivOp.VarDeriv[v] = dv
	}

	one := polynomial.NewRationalOne()
	minPoly := polynomial.NewPolyOverFieldMonomial(thetaVar, one, 2).
		Add(polynomial.NewPolyOverFieldConst(delta.Neg()))

	if err := field.AddAlgebraicExtension(minPoly, thetaVar); err != nil {
		return nil, fmt.Errorf("newQuadraticRDEContext: failed to add algebraic extension: %w", err)
	}

	return &quadraticRDEContext{
		baseVar:  baseVar,
		thetaVar: thetaVar,
		delta:    delta.Simplify(),
		minPoly:  minPoly,
		field:    field,
	}, nil
}

func (sys *CoupledODESystem) solveFullCouplingQuadratic(fieldVar string, delta *polynomial.RationalFunc) ([]*QuadraticExpr, error) {
	if sys == nil || sys.D == nil {
		return nil, fmt.Errorf("CoupledODESystem: nil system or derivation")
	}
	if delta == nil || delta.IsZero() {
		return nil, fmt.Errorf("CoupledODESystem: missing/zero quadratic delta")
	}

	ctx, err := newQuadraticRDEContext(sys.D, fieldVar, delta)
	if err != nil {
		return nil, err
	}

	n := len(sys.B)
	A := copyMatrixQ(sys.A, n, delta)
	B := copyVectorQ(sys.B, n, delta)

	transforms, err := triangularizeGaugeQ(A, B, sys.D, ctx, fieldVar, delta)
	if err != nil {
		return nil, fmt.Errorf("CoupledODESystem: quadratic triangularization failed: %w", err)
	}

	solution, err := solveUpperTriangularMatrixQ(A, B, sys.D, ctx, fieldVar, delta)
	if err != nil {
		return nil, fmt.Errorf("CoupledODESystem: quadratic solve failed: %w", err)
	}

	for k := len(transforms) - 1; k >= 0; k-- {
		t := transforms[k]
		if t == nil || t.m == nil {
			continue
		}
		add, err := t.m.Mul(solution[t.col])
		if err != nil {
			return nil, err
		}
		solution[t.row], err = solution[t.row].Add(add)
		if err != nil {
			return nil, err
		}
	}

	return solution, nil
}

func copyMatrixQ(A [][]*polynomial.RationalFunc, n int, delta *polynomial.RationalFunc) [][]*QuadraticExpr {
	out := make([][]*QuadraticExpr, n)
	for i := 0; i < n; i++ {
		out[i] = make([]*QuadraticExpr, n)
		for j := 0; j < n; j++ {
			var aij *polynomial.RationalFunc
			if i < len(A) && j < len(A[i]) {
				aij = A[i][j]
			}
			out[i][j] = NewQuadraticExpr(valueOrZero(aij), polynomial.NewRationalZero(), delta)
		}
	}
	return out
}

func copyVectorQ(B []*polynomial.RationalFunc, n int, delta *polynomial.RationalFunc) []*QuadraticExpr {
	out := make([]*QuadraticExpr, n)
	for i := 0; i < n; i++ {
		var bi *polynomial.RationalFunc
		if i < len(B) {
			bi = B[i]
		}
		out[i] = NewQuadraticExpr(valueOrZero(bi), polynomial.NewRationalZero(), delta)
	}
	return out
}

func valueOrZeroQ(q *QuadraticExpr, delta *polynomial.RationalFunc) *QuadraticExpr {
	if q == nil {
		return NewQuadraticExpr(polynomial.NewRationalZero(), polynomial.NewRationalZero(), delta)
	}
	return q.Simplify()
}

func applyGaugeTransformQ(A [][]*QuadraticExpr, G []*QuadraticExpr, j, k int, m *QuadraticExpr, D *polynomial.DiffOperator, delta *polynomial.RationalFunc) error {
	n := len(A)
	if m == nil || m.IsZero() {
		return nil
	}

	// A S: column j gains m * column k.
	for r := 0; r < n; r++ {
		colK := valueOrZeroQ(A[r][k], delta)
		if colK.IsZero() {
			continue
		}
		prod, err := m.Mul(colK)
		if err != nil {
			return err
		}
		sum, err := valueOrZeroQ(A[r][j], delta).Add(prod)
		if err != nil {
			return err
		}
		A[r][j] = sum
	}

	// + D(S): only affects position (k, j).
	dm, err := m.Deriv(D)
	if err != nil {
		return err
	}
	if dm != nil && !dm.IsZero() {
		sum, err := valueOrZeroQ(A[k][j], delta).Add(dm)
		if err != nil {
			return err
		}
		A[k][j] = sum
	}

	// Left multiply by S^{-1}: row k = row k - m * row j.
	for c := 0; c < n; c++ {
		rowVal := valueOrZeroQ(A[k][c], delta)
		rowJ := valueOrZeroQ(A[j][c], delta)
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

	// Transform RHS: G' row k = G_k - m * G_j.
	if j < len(G) && k < len(G) {
		prod, err := m.Mul(valueOrZeroQ(G[j], delta))
		if err != nil {
			return err
		}
		diff, err := valueOrZeroQ(G[k], delta).Sub(prod)
		if err != nil {
			return err
		}
		G[k] = diff
	}

	return nil
}

func triangularizeGaugeQ(A [][]*QuadraticExpr, B []*QuadraticExpr, D *polynomial.DiffOperator, ctx *quadraticRDEContext, fieldVar string, delta *polynomial.RationalFunc) ([]*coupledGaugeTransformQ, error) {
	n := len(A)
	transforms := make([]*coupledGaugeTransformQ, 0)

	for col := 0; col < n; col++ {
		for row := col + 1; row < n; row++ {
			if A[row][col] == nil || A[row][col].IsZero() {
				continue
			}

			m, err := eliminationMultiplierQ(A, col, row, D, ctx, fieldVar, delta)
			if err != nil {
				return nil, err
			}

			if err := applyGaugeTransformQ(A, B, col, row, m, D, delta); err != nil {
				return nil, err
			}
			A[row][col] = NewQuadraticExpr(polynomial.NewRationalZero(), polynomial.NewRationalZero(), delta)
			transforms = append(transforms, &coupledGaugeTransformQ{row: row, col: col, m: m})
		}
	}

	for i := 0; i < n; i++ {
		for j := 0; j < i; j++ {
			if A[i][j] != nil && !A[i][j].IsZero() {
				return nil, fmt.Errorf("quadratic triangularization incomplete: A[%d][%d] is non-zero", i, j)
			}
		}
	}

	return transforms, nil
}

func eliminationMultiplierQ(A [][]*QuadraticExpr, pivot, row int, D *polynomial.DiffOperator, ctx *quadraticRDEContext, fieldVar string, delta *polynomial.RationalFunc) (*QuadraticExpr, error) {
	aji := valueOrZeroQ(A[row][pivot], delta)
	ajj := valueOrZeroQ(A[row][row], delta)
	aii := valueOrZeroQ(A[pivot][pivot], delta)
	aij := valueOrZeroQ(A[pivot][row], delta)

	// Linear elimination when aij = 0.
	if aij.IsZero() {
		f, err := ajj.Sub(aii)
		if err != nil {
			return nil, err
		}
		g := aji.Neg()
		m, ok, err := solveFirstOrderLinearQ(f, g, D, ctx, fieldVar, delta)
		if err != nil {
			return nil, err
		}
		if !ok || m == nil {
			return nil, fmt.Errorf("no quadratic elimination multiplier for entry (%d,%d)", row, pivot)
		}
		return m, nil
	}

	// Riccati elimination with quadratic coefficients: allow when reduced r lies in base field.
	if !aij.B.IsZero() || !aii.B.IsZero() || !ajj.B.IsZero() || !aji.B.IsZero() {
		m, ok, err := solveRiccatiEliminationQuadraticBaseR(aij, aii, ajj, aji, D, fieldVar, delta, row, pivot)
		if err != nil {
			var genErr *GeneralExtensionRequiredError
			var quadErr *QuadraticExtensionRequiredError
			if !errors.As(err, &genErr) && !errors.As(err, &quadErr) {
				return nil, err
			}
		}
		if ok && m != nil {
			return m, nil
		}
		// Fall back to the tower Riccati solver for non-base coefficients.
		m, ok, err = solveRiccatiEliminationQuadraticViaTower(aij, aii, ajj, aji, D, fieldVar, delta)
		if err != nil {
			return nil, err
		}
		if ok && m != nil {
			return m, nil
		}
		return nil, &RiccatiQuadraticUnsupportedError{Row: row, Pivot: pivot}
	}

	a := aij.A
	b := aii.A.Sub(ajj.A)
	c := aji.A.Neg()

	// Try constant solution.
	if mConst, ok := solveConstantQuadraticRF(a, b, c); ok {
		return NewQuadraticExpr(mConst, polynomial.NewRationalZero(), delta), nil
	}

	// Try rational case-1/heuristics first (still fine inside quadratic field).
	if mRF, ok := solveRiccatiEliminationRationalSearch(a, aii.A, ajj.A, aji.A, D, fieldVar, nil); ok && mRF != nil {
		return NewQuadraticExpr(mRF, polynomial.NewRationalZero(), delta), nil
	}
	if mRF, ok := solveRiccatiEliminationHeuristic(a, aii.A, ajj.A, aji.A, D, nil); ok && mRF != nil {
		return NewQuadraticExpr(mRF, polynomial.NewRationalZero(), delta), nil
	}

	// Case-2 multiplier in K(√Δ). Must match the current Δ.
	mQ, ok := solveRiccatiEliminationCase2Multiplier(a, aii.A, ajj.A, aji.A, D, fieldVar)
	if !ok || mQ == nil {
		// Final fallback through tower Riccati logic to avoid heuristic dead ends.
		m, okT, err := solveRiccatiEliminationQuadraticViaTower(aij, aii, ajj, aji, D, fieldVar, delta)
		if err != nil {
			return nil, err
		}
		if okT && m != nil {
			return m, nil
		}
		return nil, fmt.Errorf("no Riccati elimination multiplier for entry (%d,%d)", row, pivot)
	}
	if mQ.Delta == nil || mQ.Delta.Simplify().String() != delta.Simplify().String() {
		return nil, fmt.Errorf("Riccati elimination requires a different quadratic extension for entry (%d,%d)", row, pivot)
	}

	return mQ, nil
}

func solveRiccatiEliminationQuadraticViaTower(
	aij, aii, ajj, aji *QuadraticExpr,
	D *polynomial.DiffOperator,
	fieldVar string,
	delta *polynomial.RationalFunc,
) (*QuadraticExpr, bool, error) {
	if D == nil || delta == nil || delta.IsZero() {
		return nil, false, nil
	}
	if fieldVar == "" {
		fieldVar = "x"
	}

	tower, err := NewSqrtTower(fieldVar, D)
	if err != nil {
		return nil, false, err
	}
	tower, _, err = tower.Adjoin(delta)
	if err != nil {
		return nil, false, err
	}

	toTower := func(q *QuadraticExpr) (*SqrtTowerElem, error) {
		e, ok := towerElemFromQuadraticExpr(tower, q)
		if !ok || e == nil {
			return nil, fmt.Errorf("quadratic coefficient not representable in tower")
		}
		return e, nil
	}
	aiiT, err := toTower(aii)
	if err != nil {
		return nil, false, err
	}
	aijT, err := toTower(aij)
	if err != nil {
		return nil, false, err
	}
	ajiT, err := toTower(aji)
	if err != nil {
		return nil, false, err
	}
	ajjT, err := toTower(ajj)
	if err != nil {
		return nil, false, err
	}

	mat := [][]*SqrtTowerElem{
		{aiiT, aijT},
		{ajiT, ajjT},
	}
	mT, err := eliminationMultiplierT(mat, 0, 1, tower, nil)
	if err != nil || mT == nil {
		return nil, false, nil
	}

	var aRF, bRF *polynomial.RationalFunc
	if len(mT.coeffs) > 0 && mT.coeffs[0] != nil {
		aRF = mT.coeffs[0]
	} else {
		aRF = polynomial.NewRationalZero()
	}
	if len(mT.coeffs) > 1 && mT.coeffs[1] != nil {
		bRF = mT.coeffs[1]
	} else {
		bRF = polynomial.NewRationalZero()
	}
	for mask := 2; mask < len(mT.coeffs); mask++ {
		if mT.coeffs[mask] != nil && !mT.coeffs[mask].IsZero() {
			return nil, false, nil
		}
	}

	m := NewQuadraticExpr(aRF, bRF, delta)
	bExpr, err := aii.Sub(ajj)
	if err != nil {
		return nil, false, err
	}
	cExpr := aji.Neg()
	okVerify, err := verifyRiccatiQuadraticSolution(m, aij, bExpr, cExpr, D)
	if err != nil {
		return nil, false, err
	}
	if !okVerify {
		return nil, false, nil
	}

	return m, true, nil
}

func verifyRiccatiQuadraticSolution(
	m, a, b, c *QuadraticExpr,
	D *polynomial.DiffOperator,
) (bool, error) {
	if m == nil || a == nil || b == nil || c == nil || D == nil {
		return false, fmt.Errorf("verifyRiccatiQuadraticSolution: missing inputs")
	}
	dm, err := m.Deriv(D)
	if err != nil {
		return false, err
	}
	m2, err := m.Mul(m)
	if err != nil {
		return false, err
	}
	am2, err := a.Mul(m2)
	if err != nil {
		return false, err
	}
	bm, err := b.Mul(m)
	if err != nil {
		return false, err
	}
	rhs, err := am2.Add(bm)
	if err != nil {
		return false, err
	}
	rhs, err = rhs.Add(c)
	if err != nil {
		return false, err
	}
	diff, err := dm.Sub(rhs)
	if err != nil {
		return false, err
	}
	return diff.IsZero(), nil
}

func solveRiccatiEliminationQuadraticBaseR(aij, aii, ajj, aji *QuadraticExpr, D *polynomial.DiffOperator, fieldVar string, delta *polynomial.RationalFunc, row, pivot int) (*QuadraticExpr, bool, error) {
	if D == nil || fieldVar == "" {
		return nil, false, fmt.Errorf("solveRiccatiEliminationQuadraticBaseR: missing derivation/variable")
	}
	if aij == nil || aii == nil || ajj == nil || aji == nil {
		return nil, false, fmt.Errorf("solveRiccatiEliminationQuadraticBaseR: missing coefficients")
	}

	a := aij.Simplify()
	b, err := aii.Sub(ajj)
	if err != nil {
		return nil, false, err
	}
	c := aji.Neg()

	da, err := a.Deriv(D)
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
	halfQ := NewQuadraticExpr(half, polynomial.NewRationalZero(), polynomial.NewRationalZero())
	quarterQ := NewQuadraticExpr(quarter, polynomial.NewRationalZero(), polynomial.NewRationalZero())

	dp, err := p.Deriv(D)
	if err != nil {
		return nil, false, err
	}
	dpHalf, err := dp.Mul(halfQ)
	if err != nil {
		return nil, false, err
	}
	p2, err := p.Mul(p)
	if err != nil {
		return nil, false, err
	}
	p2Quarter, err := p2.Mul(quarterQ)
	if err != nil {
		return nil, false, err
	}
	r, err := dpHalf.Add(p2Quarter)
	if err != nil {
		return nil, false, err
	}
	r, err = r.Sub(q)
	if err != nil {
		return nil, false, err
	}

	if !r.B.IsZero() {
		return nil, false, nil
	}

	rBase := r.A.Simplify()
	omegaRF, ok := solveRiccatiOmegaCase1Restricted(rBase, D, fieldVar, nil)
	if ok && omegaRF != nil {
		omega := NewQuadraticExpr(omegaRF, polynomial.NewRationalZero(), polynomial.NewRationalZero())
		m, okM, err := riccatiMultiplierFromOmegaQuadratic(omega, p, a, b, c, D)
		if err != nil {
			return nil, false, err
		}
		if okM {
			return m, true, nil
		}
	}

	omegaQ, ok := solveRiccatiOmegaCase2Quadratic(rBase, D, fieldVar, nil)
	if !ok || omegaQ == nil {
		return nil, false, nil
	}
	omegaDelta := omegaQ.Delta
	if omegaDelta == nil || omegaDelta.IsZero() {
		m, okM, err := riccatiMultiplierFromOmegaQuadratic(omegaQ, p, a, b, c, D)
		if err != nil {
			return nil, false, err
		}
		if okM {
			return m, true, nil
		}
		return nil, false, nil
	}
	if delta == nil || delta.IsZero() || omegaDelta.Simplify().String() != delta.Simplify().String() {
		return nil, false, &QuadraticExtensionRequiredError{Row: row, Pivot: pivot, M: omegaQ}
	}

	m, okM, err := riccatiMultiplierFromOmegaQuadratic(omegaQ, p, a, b, c, D)
	if err != nil {
		return nil, false, err
	}
	if okM {
		return m, true, nil
	}

	return nil, false, nil
}

func riccatiMultiplierFromOmegaQuadratic(omega, p, a, b, c *QuadraticExpr, D *polynomial.DiffOperator) (*QuadraticExpr, bool, error) {
	if omega == nil || p == nil || a == nil || b == nil || c == nil {
		return nil, false, fmt.Errorf("riccatiMultiplierFromOmegaQuadratic: missing inputs")
	}
	if D == nil {
		return nil, false, fmt.Errorf("riccatiMultiplierFromOmegaQuadratic: missing derivation")
	}
	half := polynomial.NewRationalConst(big.NewRat(1, 2))
	halfQ := NewQuadraticExpr(half, polynomial.NewRationalZero(), polynomial.NewRationalZero())
	pHalf, err := p.Mul(halfQ)
	if err != nil {
		return nil, false, err
	}
	omegaMinus, err := omega.Sub(pHalf)
	if err != nil {
		return nil, false, err
	}
	uOverU := omegaMinus.Neg()
	m, err := uOverU.Div(a)
	if err != nil {
		return nil, false, err
	}
	dm, err := m.Deriv(D)
	if err != nil {
		return nil, false, err
	}
	m2, err := m.Mul(m)
	if err != nil {
		return nil, false, err
	}
	rhs, err := a.Mul(m2)
	if err != nil {
		return nil, false, err
	}
	bm, err := b.Mul(m)
	if err != nil {
		return nil, false, err
	}
	rhs, err = rhs.Add(bm)
	if err != nil {
		return nil, false, err
	}
	rhs, err = rhs.Add(c)
	if err != nil {
		return nil, false, err
	}
	res, err := dm.Sub(rhs)
	if err != nil {
		return nil, false, err
	}
	if res.IsZero() {
		return m, true, nil
	}
	return nil, false, nil
}

func solveUpperTriangularMatrixQ(A [][]*QuadraticExpr, B []*QuadraticExpr, D *polynomial.DiffOperator, ctx *quadraticRDEContext, fieldVar string, delta *polynomial.RationalFunc) ([]*QuadraticExpr, error) {
	n := len(B)
	solutions := make([]*QuadraticExpr, n)
	for i := range solutions {
		solutions[i] = NewQuadraticExpr(polynomial.NewRationalZero(), polynomial.NewRationalZero(), delta)
	}

	for i := n - 1; i >= 0; i-- {
		rhs := valueOrZeroQ(B[i], delta)
		for j := i + 1; j < n; j++ {
			aij := valueOrZeroQ(A[i][j], delta)
			if aij.IsZero() {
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

		aDiag := valueOrZeroQ(A[i][i], delta)
		y, ok, err := solveFirstOrderLinearQ(aDiag, rhs, D, ctx, fieldVar, delta)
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

func solveFirstOrderLinearQ(f, g *QuadraticExpr, D *polynomial.DiffOperator, ctx *quadraticRDEContext, fieldVar string, delta *polynomial.RationalFunc) (*QuadraticExpr, bool, error) {
	if D == nil || ctx == nil || f == nil || g == nil {
		return nil, false, fmt.Errorf("solveFirstOrderLinearQ: missing inputs")
	}
	if ctx.delta == nil || ctx.delta.IsZero() {
		return nil, false, fmt.Errorf("solveFirstOrderLinearQ: missing delta")
	}
	// Ensure we’re using the same extension.
	if ctx.delta.Simplify().String() != delta.Simplify().String() {
		return nil, false, fmt.Errorf("solveFirstOrderLinearQ: mismatched quadratic delta")
	}

	// Represent f,g as elements in K[θ]/<θ²-Δ> by using PolyOverField in θ:
	// f = f0 + f1*θ, g = g0 + g1*θ.
	fPoly := polynomial.NewPolyOverFieldConst(valueOrZero(f.A)).
		Add(polynomial.NewPolyOverFieldMonomial(ctx.thetaVar, valueOrZero(f.B), 1))
	gPoly := polynomial.NewPolyOverFieldConst(valueOrZero(g.A)).
		Add(polynomial.NewPolyOverFieldMonomial(ctx.thetaVar, valueOrZero(g.B), 1))

	res, err := polynomial.RischDEAlgebraic(fPoly, gPoly, ctx.minPoly, ctx.thetaVar, D, ctx.field)
	if err != nil {
		return nil, false, err
	}
	if res == nil || !res.HasSolution || res.Y == nil {
		return nil, false, nil
	}
	y := res.Y

	u := valueOrZero(y.Const)
	v := polynomial.NewRationalZero()
	for t := y.Head; t != nil; t = t.Next {
		if t.Exp == 1 {
			if t.Coeff != nil {
				v = t.Coeff
			}
			continue
		}
		if t.Exp != 0 && t.Coeff != nil && !t.Coeff.IsZero() {
			return nil, false, fmt.Errorf("solveFirstOrderLinearQ: unexpected degree-%d term in quadratic solution", t.Exp)
		}
	}

	return NewQuadraticExpr(u, v, delta), true, nil
}

func towerSolutionToQuadratic(sol []*SqrtTowerElem) ([]*QuadraticExpr, error) {
	if sol == nil {
		return nil, nil
	}

	var tower *SqrtTower
	for _, e := range sol {
		if e != nil && e.Tower != nil {
			tower = e.Tower
			break
		}
	}

	if tower != nil && len(tower.Deltas) > 1 {
		return nil, fmt.Errorf("SolveLiouvillian: requires multiple quadratic extensions; use SolveLiouvillianTower")
	}

	delta := polynomial.NewRationalZero()
	if tower != nil && len(tower.Deltas) == 1 {
		if !isBaseOnly(tower.Deltas[0]) || len(tower.Deltas[0].coeffs) == 0 {
			return nil, fmt.Errorf("SolveLiouvillian: tower delta is not base-only")
		}
		delta = valueOrZero(tower.Deltas[0].coeffs[0])
	}

	out := make([]*QuadraticExpr, len(sol))
	for i, e := range sol {
		if e == nil {
			out[i] = NewQuadraticExpr(polynomial.NewRationalZero(), polynomial.NewRationalZero(), delta)
			continue
		}
		a := polynomial.NewRationalZero()
		b := polynomial.NewRationalZero()
		if len(e.coeffs) > 0 && e.coeffs[0] != nil {
			a = e.coeffs[0]
		}
		if len(e.coeffs) > 1 && e.coeffs[1] != nil {
			b = e.coeffs[1]
		}
		for mask := 2; mask < len(e.coeffs); mask++ {
			if e.coeffs[mask] != nil && !e.coeffs[mask].IsZero() {
				return nil, fmt.Errorf("SolveLiouvillian: tower solution has higher-degree component")
			}
		}
		out[i] = NewQuadraticExpr(a, b, delta)
	}
	return out, nil
}
