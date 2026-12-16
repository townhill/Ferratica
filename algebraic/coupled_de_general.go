package algebraic

import (
	"ferratica/polynomial"
	"errors"
	"fmt"
	"math/big"
)

// CoupledODESystem models a linear coupled system D(G) + A·G = B where
// G and B are vectors of rational functions and A is an n×n matrix of
// rational functions. The derivation D is provided by the DiffOperator.
type CoupledODESystem struct {
	A                [][]*polynomial.RationalFunc
	B                []*polynomial.RationalFunc
	D                *polynomial.DiffOperator
	FieldVar         string
	Field            *polynomial.DifferentialField
	Tracer           polynomial.Tracer
	towerExpandDepth int
	towerExpandLimit int
}

func (sys *CoupledODESystem) traceStep(title, description, formula string) {
	if sys == nil || sys.Tracer == nil {
		return
	}
	sys.Tracer.AddStep(title, description, formula)
}

const defaultTowerExpandLimit = 3

func (sys *CoupledODESystem) towerExpandLimitValue() int {
	if sys == nil {
		return 0
	}
	if sys.towerExpandLimit > 0 {
		return sys.towerExpandLimit
	}
	return defaultTowerExpandLimit
}

func (sys *CoupledODESystem) canExpandTower() bool {
	if sys == nil {
		return false
	}
	return sys.towerExpandDepth < sys.towerExpandLimitValue()
}

func (sys *CoupledODESystem) fieldForSolve(fieldVar string) *polynomial.DifferentialField {
	if sys == nil {
		return nil
	}
	if sys.Field != nil {
		baseVar := sys.Field.BaseVar
		if baseVar == "" {
			baseVar = fieldVar
		}
		var deriv *polynomial.DiffOperator
		if sys.Field.DerivOp != nil && sys.Field.DerivOp.VarDeriv != nil {
			deriv = &polynomial.DiffOperator{VarDeriv: map[string]*polynomial.RationalFunc{}}
			for v, dv := range sys.Field.DerivOp.VarDeriv {
				deriv.VarDeriv[v] = dv
			}
		}
		if sys.D != nil && sys.D.VarDeriv != nil {
			if deriv == nil {
				deriv = &polynomial.DiffOperator{VarDeriv: map[string]*polynomial.RationalFunc{}}
			}
			for v, dv := range sys.D.VarDeriv {
				deriv.VarDeriv[v] = dv
			}
		}
		if deriv == nil {
			deriv = &polynomial.DiffOperator{VarDeriv: map[string]*polynomial.RationalFunc{}}
		}
		field := &polynomial.DifferentialField{
			BaseVar:    baseVar,
			Extensions: sys.Field.Extensions,
			DerivOp:    deriv,
		}
		return field
	}
	if fieldVar == "" {
		return nil
	}
	field := polynomial.NewDifferentialField(fieldVar)
	if sys.D != nil && sys.D.VarDeriv != nil {
		for v, dv := range sys.D.VarDeriv {
			field.DerivOp.VarDeriv[v] = dv
		}
	}
	return field
}

func shouldEscalateCoupledSolve(err error) bool {
	if err == nil {
		return false
	}
	var qErr *QuadraticExtensionRequiredError
	if errors.As(err, &qErr) {
		return true
	}
	var gErr *GeneralExtensionRequiredError
	if errors.As(err, &gErr) {
		return true
	}
	var rqErr *RiccatiQuadraticUnsupportedError
	if errors.As(err, &rqErr) {
		return true
	}
	var rtErr *RiccatiTowerUnsupportedError
	if errors.As(err, &rtErr) {
		return true
	}
	return false
}

func quadraticSolutionToRational(sol []*QuadraticExpr) ([]*polynomial.RationalFunc, error) {
	out := make([]*polynomial.RationalFunc, len(sol))
	for i := range sol {
		if sol[i] == nil {
			return nil, fmt.Errorf("nil quadratic solution at index %d", i)
		}
		if sol[i].B != nil && !sol[i].B.IsZero() {
			return nil, fmt.Errorf("solution component %d requires non-rational quadratic part", i)
		}
		out[i] = valueOrZero(sol[i].A)
	}
	return out, nil
}

func towerSolutionToRationalBase(sol []*SqrtTowerElem) ([]*polynomial.RationalFunc, error) {
	out := make([]*polynomial.RationalFunc, len(sol))
	for i := range sol {
		if sol[i] == nil {
			return nil, fmt.Errorf("nil tower solution at index %d", i)
		}
		for mask := 1; mask < len(sol[i].coeffs); mask++ {
			if sol[i].coeffs[mask] != nil && !sol[i].coeffs[mask].IsZero() {
				return nil, fmt.Errorf("solution component %d requires non-base tower coefficient at mask %d", i, mask)
			}
		}
		out[i] = valueOrZero(sol[i].coeffs[0])
	}
	return out, nil
}

// Solve attempts to find a vector G satisfying D(G) + A·G = B.
// It first runs the rational-field solver. If elimination requires an algebraic
// Liouvillian extension and the resulting solution collapses back to the base field,
// Solve returns that rational solution automatically.
func (sys *CoupledODESystem) Solve() ([]*polynomial.RationalFunc, error) {
	rSol, err := sys.solveFullRationalOnly()
	if err == nil {
		return rSol, nil
	}
	if !shouldEscalateCoupledSolve(err) {
		return nil, err
	}
	qSol, qErr := sys.SolveLiouvillian()
	if qErr == nil {
		rEsc, convErr := quadraticSolutionToRational(qSol)
		if convErr == nil {
			return rEsc, nil
		}
		return nil, fmt.Errorf("%w; liouvillian solve found only non-rational components: %v", err, convErr)
	}

	// If single-quadratic solve cannot proceed (e.g. independent quadratic witnesses),
	// try the full tower solver and collapse back to the base field when possible.
	tSol, tErr := sys.SolveLiouvillianTower()
	if tErr == nil {
		rEsc, convErr := towerSolutionToRationalBase(tSol)
		if convErr == nil {
			return rEsc, nil
		}
		return nil, fmt.Errorf("%w; tower solve found only non-rational components: %v", err, convErr)
	}
	return nil, err
}

// solveFullRationalOnly is the rational-field solver used as the primary solve path
// and as the non-recursive baseline for SolveLiouvillian.
func (sys *CoupledODESystem) solveFullRationalOnly() ([]*polynomial.RationalFunc, error) {
	if sys == nil {
		return nil, fmt.Errorf("CoupledODESystem: nil system")
	}
	if sys.D == nil {
		return nil, fmt.Errorf("CoupledODESystem: nil DiffOperator")
	}

	n := len(sys.B)
	if n == 0 {
		return nil, nil
	}

	// Validate matrix dimensions if provided.
	if len(sys.A) > 0 {
		if len(sys.A) != n {
			return nil, fmt.Errorf("CoupledODESystem: A rows %d mismatch B length %d", len(sys.A), n)
		}
		for i := 0; i < n; i++ {
			if len(sys.A[i]) != n {
				return nil, fmt.Errorf("CoupledODESystem: A is not square (row %d len %d, expected %d)", i, len(sys.A[i]), n)
			}
		}
	}

	results := make([]*polynomial.RationalFunc, n)

	fieldVar := sys.FieldVar
	if fieldVar == "" {
		// Default to the base variable from the derivation if present.
		for v := range sys.D.VarDeriv {
			fieldVar = v
			break
		}
	}
	if fieldVar == "" {
		return nil, fmt.Errorf("CoupledODESystem: unable to determine field variable")
	}
	field := sys.fieldForSolve(fieldVar)

	isZero := func(r *polynomial.RationalFunc) bool {
		return polynomial.IsZeroInField(r, field)
	}

	isZeroMatrix := func() bool {
		for i := 0; i < len(sys.A); i++ {
			for j := 0; j < len(sys.A[i]); j++ {
				if sys.A[i][j] != nil && !isZero(sys.A[i][j]) {
					return false
				}
			}
		}
		return true
	}

	isDiagonal := func() bool {
		for i := 0; i < len(sys.A); i++ {
			for j := 0; j < len(sys.A[i]); j++ {
				if i == j {
					continue
				}
				if sys.A[i][j] != nil && !isZero(sys.A[i][j]) {
					return false
				}
			}
		}
		return true
	}

	isUpperTri := func() bool {
		for i := 0; i < len(sys.A); i++ {
			for j := 0; j < i; j++ {
				if sys.A[i][j] != nil && !isZero(sys.A[i][j]) {
					return false
				}
			}
		}
		return len(sys.A) > 0
	}

	isLowerTri := func() bool {
		for i := 0; i < len(sys.A); i++ {
			for j := i + 1; j < len(sys.A[i]); j++ {
				if sys.A[i][j] != nil && !isZero(sys.A[i][j]) {
					return false
				}
			}
		}
		return len(sys.A) > 0
	}

	switch {
	case len(sys.A) == 0 || isZeroMatrix():
		// D(g_i) = B_i, solve independently via rational integration.
		for i := 0; i < n; i++ {
			bi := sys.B[i]
			if bi == nil || isZero(bi) {
				results[i] = polynomial.NewRationalZero()
				continue
			}
			g, err := integrateRationalDerivative(bi, sys.D, fieldVar, field)
			if err != nil {
				return nil, fmt.Errorf("CoupledODESystem: integration failed for component %d: %w", i, err)
			}
			results[i] = g
		}
	case isDiagonal():
		for i := 0; i < n; i++ {
			fCoeff := sys.A[i][i]
			gCoeff := sys.B[i]
			if fCoeff == nil {
				fCoeff = polynomial.NewRationalZero()
			}
			if gCoeff == nil {
				gCoeff = polynomial.NewRationalZero()
			}
			y, ok, err := polynomial.RischDEGeneralFromRF(fCoeff, gCoeff, sys.D, field, fieldVar)
			if isZero(fCoeff) && (!ok || err != nil) {
				y, err = integrateRationalDerivative(gCoeff, sys.D, fieldVar, field)
				ok = err == nil
			}
			if err != nil {
				return nil, fmt.Errorf("CoupledODESystem: RischDEGeneral failed at component %d: %w", i, err)
			}
			if !ok {
				return nil, fmt.Errorf("CoupledODESystem: no solution for component %d", i)
			}
			results[i] = y
		}
	case isLowerTri():
		for i := 0; i < n; i++ {
			aDiag := sys.A[i][i]
			if aDiag == nil {
				aDiag = polynomial.NewRationalZero()
			}
			rhs := sys.B[i]
			if rhs == nil {
				rhs = polynomial.NewRationalZero()
			}
			for j := 0; j < i; j++ {
				aij := sys.A[i][j]
				if aij == nil || isZero(aij) {
					continue
				}
				if results[j] == nil {
					return nil, fmt.Errorf("CoupledODESystem: missing solution for component %d needed for %d", j, i)
				}
				rhs = rhs.Sub(aij.Mul(results[j]))
			}
			y, ok, err := polynomial.RischDEGeneralFromRF(aDiag, rhs, sys.D, field, fieldVar)
			if isZero(aDiag) && (!ok || err != nil) {
				y, err = integrateRationalDerivative(rhs, sys.D, fieldVar, field)
				ok = err == nil
			}
			if err != nil {
				return nil, fmt.Errorf("CoupledODESystem: lower-triangular solve failed at %d: %w", i, err)
			}
			if !ok {
				return nil, fmt.Errorf("CoupledODESystem: no solution for component %d", i)
			}
			results[i] = y
		}
	case isUpperTri():
		for i := n - 1; i >= 0; i-- {
			aDiag := sys.A[i][i]
			if aDiag == nil {
				aDiag = polynomial.NewRationalZero()
			}
			rhs := sys.B[i]
			if rhs == nil {
				rhs = polynomial.NewRationalZero()
			}
			for j := i + 1; j < n; j++ {
				aij := sys.A[i][j]
				if aij == nil || isZero(aij) {
					continue
				}
				if results[j] == nil {
					return nil, fmt.Errorf("CoupledODESystem: missing solution for component %d needed for %d", j, i)
				}
				rhs = rhs.Sub(aij.Mul(results[j]))
			}
			y, ok, err := polynomial.RischDEGeneralFromRF(aDiag, rhs, sys.D, field, fieldVar)
			if isZero(aDiag) && (!ok || err != nil) {
				y, err = integrateRationalDerivative(rhs, sys.D, fieldVar, field)
				ok = err == nil
			}
			if err != nil {
				return nil, fmt.Errorf("CoupledODESystem: triangular solve failed at %d: %w", i, err)
			}
			if !ok {
				return nil, fmt.Errorf("CoupledODESystem: no solution for component %d", i)
			}
			results[i] = y
		}
	default:
		full, err := sys.solveFullCoupling(fieldVar, field)
		if err != nil {
			return nil, err
		}
		return full, nil
	}

	return results, nil
}

type coupledGaugeTransform struct {
	row int
	col int
	m   *polynomial.RationalFunc
}

func (sys *CoupledODESystem) solveFullCoupling(fieldVar string, field *polynomial.DifferentialField) ([]*polynomial.RationalFunc, error) {
	n := len(sys.B)
	A := copyMatrix(sys.A)
	B := copyVector(sys.B, n)

	transforms, err := triangularizeGauge(A, B, sys.D, field, fieldVar)
	if err != nil {
		return nil, fmt.Errorf("CoupledODESystem: triangularization failed: %w", err)
	}

	solution, err := solveUpperTriangularMatrix(A, B, sys.D, field, fieldVar)
	if err != nil {
		return nil, err
	}

	for k := len(transforms) - 1; k >= 0; k-- {
		t := transforms[k]
		solution[t.row] = valueOrZero(solution[t.row]).Add(valueOrZero(t.m).Mul(valueOrZero(solution[t.col])))
	}

	return solution, nil
}

func triangularizeGauge(A [][]*polynomial.RationalFunc, B []*polynomial.RationalFunc, D *polynomial.DiffOperator, field *polynomial.DifferentialField, fieldVar string) ([]coupledGaugeTransform, error) {
	n := len(A)
	var transforms []coupledGaugeTransform

	isZero := func(r *polynomial.RationalFunc) bool {
		return polynomial.IsZeroInField(r, field)
	}

	for col := 0; col < n; col++ {
		for row := col + 1; row < n; row++ {
			if A[row][col] == nil || isZero(A[row][col]) {
				continue
			}

			m, err := eliminationMultiplier(A, col, row, D, field, fieldVar)
			if err != nil {
				return nil, err
			}

			applyGaugeTransform(A, B, col, row, m, D)
			A[row][col] = polynomial.NewRationalZero()
			transforms = append(transforms, coupledGaugeTransform{row: row, col: col, m: m})
		}
	}

	// Sanity-check that we succeeded in producing an upper-triangular matrix.
	for i := 0; i < n; i++ {
		for j := 0; j < i; j++ {
			if A[i][j] != nil && !isZero(A[i][j]) {
				return nil, fmt.Errorf("triangularization incomplete: A[%d][%d] is non-zero", i, j)
			}
		}
	}

	return transforms, nil
}

func eliminationMultiplier(A [][]*polynomial.RationalFunc, pivot, row int, D *polynomial.DiffOperator, field *polynomial.DifferentialField, fieldVar string) (*polynomial.RationalFunc, error) {
	aji := valueOrZero(A[row][pivot])
	ajj := valueOrZero(A[row][row])
	aii := valueOrZero(A[pivot][pivot])
	aij := valueOrZero(A[pivot][row])

	isZero := func(r *polynomial.RationalFunc) bool {
		return polynomial.IsZeroInField(r, field)
	}

	// Linear elimination case: A[pivot][row] = 0, so no Riccati term.
	if isZero(aij) {
		f := ajj.Sub(aii) // (A_jj - A_ii)
		g := aji.Neg()    // -A_ji

		m, ok, err := polynomial.RischDEGeneralFromRF(f, g, D, field, fieldVar)
		if err != nil {
			if isZero(f) {
				return integrateRationalDerivative(g, D, fieldVar, field)
			}
			return nil, err
		}
		if !ok || m == nil {
			if isZero(f) {
				return integrateRationalDerivative(g, D, fieldVar, field)
			}
			return nil, fmt.Errorf("no rational elimination multiplier for entry (%d,%d)", row, pivot)
		}
		return m, nil
	}

	// Riccati elimination: attempt constant solution m (Dm = 0).
	// Condition: aij*m^2 + (aii-ajj)*m - aji = 0.
	a := aij
	b := aii.Sub(ajj)
	c := aji.Neg()
	m, ok := solveConstantQuadraticRF(a, b, c)
	if !ok {
		if D == nil {
			return nil, riccatiGeneralExtensionError(
				row, pivot, a, b, c,
				"Riccati elimination requires derivation after constant-multiplier test failed",
			)
		}
		// Full (systematic) Riccati solve in the base rational-function field when possible.
		// Falls back to verified heuristics if the systematic solver cannot run.
		m, ok = solveRiccatiEliminationRationalSearch(aij, aii, ajj, aji, D, fieldVar, field)
		if !ok {
			m, ok = solveRiccatiEliminationHeuristic(aij, aii, ajj, aji, D, field)
		}
		if !ok {
			// If Case-1 fails, try constructing a Case-2 (quadratic) multiplier witness.
			// We don't yet propagate quadratic extensions through the full system solver,
			// but returning a structured error here makes the limitation explicit.
			if mw, okW := solveRiccatiEliminationCase2Multiplier(aij, aii, ajj, aji, D, fieldVar); okW {
				return nil, riccatiCase2Error(row, pivot, mw)
			}
			return nil, riccatiGeneralExtensionError(
				row, pivot, a, b, c,
				"Riccati elimination exhausted rational + heuristic + quadratic-witness strategies",
			)
		}
	}
	return m, nil
}

func riccatiGeneralExtensionError(
	row, pivot int,
	a, b, c *polynomial.RationalFunc,
	reason string,
) error {
	aRF := valueOrZero(a).Simplify()
	bRF := valueOrZero(b).Simplify()
	cRF := valueOrZero(c).Simplify()
	return &GeneralExtensionRequiredError{
		Type: ExtGeneral,
		Row:  row,
		Col:  pivot,
		Reason: fmt.Sprintf(
			"%s; Riccati equation Dm = (%s)*m^2 + (%s)*m + (%s)",
			reason, aRF, bRF, cRF,
		),
	}
}

// solveRiccatiEliminationRationalSearch attempts to solve the Riccati elimination problem
// systematically in the rational function field over the base variable:
//
//	D(m) = aij*m^2 + (aii-ajj)*m - aji
//
// It reduces the Riccati equation to a 2nd-order linear ODE and searches for a
// rational logarithmic-derivative solution (Kovacic Case-1 style, restricted).
//
// This is a best-effort solver that returns (nil,false) when the required
// univariate/rational prerequisites are not met.
func solveRiccatiEliminationRationalSearch(aij, aii, ajj, aji *polynomial.RationalFunc, D *polynomial.DiffOperator, varName string, field *polynomial.DifferentialField) (*polynomial.RationalFunc, bool) {
	if D == nil || varName == "" {
		return nil, false
	}

	aij = valueOrZero(aij).Simplify()
	aii = valueOrZero(aii).Simplify()
	ajj = valueOrZero(ajj).Simplify()
	aji = valueOrZero(aji).Simplify()

	// Only attempt a systematic solve when coefficients are univariate in varName
	// with constant-field coefficients. Otherwise, we'd need full differential
	// algebra / Liouvillian machinery in towers.
	if !rfIsUnivariateRationalInVar(aij, varName, field) ||
		!rfIsUnivariateRationalInVar(aii, varName, field) ||
		!rfIsUnivariateRationalInVar(ajj, varName, field) ||
		!rfIsUnivariateRationalInVar(aji, varName, field) {
		return nil, false
	}

	a := aij
	b := aii.Sub(ajj)
	c := aji.Neg()

	// Transform the Riccati equation into a reduced 2nd-order linear ODE:
	// Let u satisfy: u'' + p*u' + q*u = 0 where
	//   p = -(b + a'/a)
	//   q = a*c
	// Then in reduced form w'' = r*w we have:
	//   r = p'/2 + p^2/4 - q
	// A rational solution ω = w'/w gives u'/u = ω - p/2, and m = -(u'/u)/a.
	da := D.DerivRationalFunc(a)
	if da == nil {
		return nil, false
	}
	logDerA := da.Div(a).Simplify()
	p := b.Add(logDerA).Neg().Simplify()
	q := a.Mul(c).Simplify()

	half := polynomial.NewRationalConst(big.NewRat(1, 2))
	quarter := polynomial.NewRationalConst(big.NewRat(1, 4))

	dp := D.DerivRationalFunc(p)
	if dp == nil {
		return nil, false
	}
	r := dp.Mul(half).Add(p.Mul(p).Mul(quarter)).Sub(q).Simplify()

	omega, ok := solveRiccatiOmegaCase1Restricted(r, D, varName, field)
	if !ok || omega == nil {
		return nil, false
	}

	uOverU := omega.Sub(p.Mul(half)).Simplify()
	m := uOverU.Neg().Div(a).Simplify()

	// Verify against the original Riccati equation to avoid false positives.
	lhs := D.DerivRationalFunc(m)
	rhs := a.Mul(m).Mul(m).Add(b.Mul(m)).Add(c)
	res := lhs.Sub(rhs).Simplify()
	if polynomial.IsZeroInField(res, field) {
		return m, true
	}
	return nil, false
}

// solveRiccatiOmegaCase1Restricted searches for a rational ω solving:
//
//	D(ω) + ω^2 = r
//
// This is the logarithmic-derivative form of Kovacic Case 1 for w” = r*w, but
// implemented in a restricted setting:
//   - r must be univariate in varName with constant-field coefficients
//   - finite poles must be rational (linear factors over Q)
//   - the polynomial part of r must have even degree with square leading coefficient
//     (so ω's polynomial part exists in Q[x])
//   - optional "apparent singularities" are handled via ω = φ + (P'/P) with P polynomial,
//     found by solving a linear system for coefficients.
func solveRiccatiOmegaCase1Restricted(r *polynomial.RationalFunc, D *polynomial.DiffOperator, varName string, field *polynomial.DifferentialField) (*polynomial.RationalFunc, bool) {
	if D == nil || r == nil || varName == "" {
		return nil, false
	}
	r = r.Simplify()
	if !rfIsUnivariateRationalInVar(r, varName, field) {
		return nil, false
	}
	// This implementation assumes base-derivation D = d/dx for varName.
	// (Kovacic Case-1 is derived for the standard derivation; scaling requires care.)
	if D.VarDeriv == nil {
		return nil, false
	}
	dx := valueOrZero(D.VarDeriv[varName]).Simplify()
	if dx == nil || !dx.IsOne() {
		return nil, false
	}

	type kovacicPole struct {
		alpha      *big.Rat
		order      int
		sqrtTerm   *polynomial.RationalFunc // [√r]_c (truncated)
		alphaPlus  *big.Rat
		alphaMinus *big.Rat
	}

	// Step 1: compute poles Γ and ( [√r]_c, α_c^± ) for each pole, plus ∞.
	poleOrders, ok := rationalLinearPoleOrders(r, varName)
	if !ok {
		return nil, false
	}
	poles := make([]kovacicPole, 0, len(poleOrders))
	for key, ord := range poleOrders {
		alpha := new(big.Rat)
		if _, ok := alpha.SetString(key); !ok {
			return nil, false
		}
		if ord <= 0 {
			continue
		}
		pd := kovacicPole{
			alpha: alpha,
			order: ord,
		}

		switch {
		case ord == 1:
			pd.sqrtTerm = polynomial.NewRationalZero()
			pd.alphaPlus = big.NewRat(1, 1)
			pd.alphaMinus = big.NewRat(1, 1)
		case ord == 2:
			b2, ok2 := coeffDoublePoleAt(r, varName, alpha)
			if !ok2 {
				return nil, false
			}
			disc := new(big.Rat).Mul(big.NewRat(4, 1), b2)
			disc.Add(disc, big.NewRat(1, 1))
			sqrtDisc, ok2 := sqrtRatIfSquare(disc)
			if !ok2 {
				return nil, false
			}
			half := big.NewRat(1, 2)
			pd.sqrtTerm = polynomial.NewRationalZero()
			pd.alphaPlus = new(big.Rat).Mul(new(big.Rat).Add(big.NewRat(1, 1), sqrtDisc), half)
			pd.alphaMinus = new(big.Rat).Mul(new(big.Rat).Sub(big.NewRat(1, 1), sqrtDisc), half)
		default:
			// For case 1, finite pole orders > 2 must be even.
			if ord%2 != 0 {
				return nil, false
			}
			v := ord / 2
			sqrtTerm, aPlus, aMinus, ok2 := kovacicPoleDataEvenOrderGE4(r, D, varName, alpha, v)
			if !ok2 {
				return nil, false
			}
			pd.sqrtTerm = sqrtTerm
			pd.alphaPlus = aPlus
			pd.alphaMinus = aMinus
		}
		poles = append(poles, pd)
	}

	sqrtInf, alphaPlusInf, alphaMinusInf, ok := kovacicInfinityData(r, D, varName, field)
	if !ok {
		return nil, false
	}

	// Step 2/3: enumerate sign families and solve for polynomial P of degree d.
	const maxFamilies = 4096
	familiesTried := 0

	var rec func(i int, sumAlpha *big.Rat, phi *polynomial.RationalFunc) (*polynomial.RationalFunc, bool)
	rec = func(i int, sumAlpha *big.Rat, phi *polynomial.RationalFunc) (*polynomial.RationalFunc, bool) {
		if familiesTried >= maxFamilies {
			return nil, false
		}

		if i >= len(poles) {
			// Handle infinity choice.
			type infChoice struct {
				sign  int
				alpha *big.Rat
			}
			infChoices := []infChoice{
				{sign: 1, alpha: alphaPlusInf},
				{sign: -1, alpha: alphaMinusInf},
			}
			// If alpha values are identical and sqrtInf is zero, no need to branch.
			if alphaPlusInf != nil && alphaMinusInf != nil && alphaPlusInf.Cmp(alphaMinusInf) == 0 && (sqrtInf == nil || sqrtInf.IsZero()) {
				infChoices = infChoices[:1]
			}

			for _, ic := range infChoices {
				alphaInf := ic.alpha
				if alphaInf == nil {
					continue
				}
				dRat := new(big.Rat).Sub(alphaInf, sumAlpha)
				if dRat.Sign() < 0 || !dRat.IsInt() {
					continue
				}
				dNum := dRat.Num()
				if !dNum.IsInt64() {
					continue
				}
				d := int(dNum.Int64())
				if d < 0 || d > 60 {
					continue
				}

				phiFull := phi
				if sqrtInf != nil && !sqrtInf.IsZero() {
					if ic.sign < 0 {
						phiFull = phiFull.Sub(sqrtInf)
					} else {
						phiFull = phiFull.Add(sqrtInf)
					}
				}
				phiFull = phiFull.Simplify()

				// d=0 means P=1, so ω = φ.
				if d == 0 {
					if verifiesOmega(phiFull, r, D, field) {
						return phiFull, true
					}
					continue
				}

				A := D.DerivRationalFunc(phiFull).Add(phiFull.Mul(phiFull)).Sub(r).Simplify()
				P, okP := solvePolynomialFactorForOmega(phiFull, A, D, varName, d, field)
				if !okP || P == nil || P.IsZero() {
					continue
				}
				Pprime := D.DerivRationalFunc(P)
				if Pprime == nil {
					continue
				}
				omega := phiFull.Add(Pprime.Div(P)).Simplify()
				if verifiesOmega(omega, r, D, field) {
					return omega, true
				}
			}

			familiesTried++
			return nil, false
		}

		p := poles[i]
		type poleChoice struct {
			sign  int
			alpha *big.Rat
		}
		pChoices := []poleChoice{
			{sign: 1, alpha: p.alphaPlus},
			{sign: -1, alpha: p.alphaMinus},
		}
		if p.alphaPlus != nil && p.alphaMinus != nil && p.alphaPlus.Cmp(p.alphaMinus) == 0 && (p.sqrtTerm == nil || p.sqrtTerm.IsZero()) {
			pChoices = pChoices[:1]
		}

		for _, pc := range pChoices {
			if pc.alpha == nil {
				continue
			}
			sum2 := new(big.Rat).Add(sumAlpha, pc.alpha)
			phi2 := phi
			if p.sqrtTerm != nil && !p.sqrtTerm.IsZero() {
				if pc.sign < 0 {
					phi2 = phi2.Sub(p.sqrtTerm)
				} else {
					phi2 = phi2.Add(p.sqrtTerm)
				}
			}
			phi2 = phi2.Add(ratOverLinear(varName, pc.alpha, p.alpha)).Simplify()

			omega, ok := rec(i+1, sum2, phi2)
			if ok {
				return omega, true
			}
		}
		return nil, false
	}

	return rec(0, big.NewRat(0, 1), polynomial.NewRationalZero())
}

func verifiesOmega(omega, r *polynomial.RationalFunc, D *polynomial.DiffOperator, field *polynomial.DifferentialField) bool {
	if omega == nil || r == nil || D == nil {
		return false
	}
	res := D.DerivRationalFunc(omega).Add(omega.Mul(omega)).Sub(r).Simplify()
	return polynomial.IsZeroInField(res, field)
}

func ratOverLinear(varName string, numer, alpha *big.Rat) *polynomial.RationalFunc {
	x := polynomial.NewPolyVar(varName)
	aPoly := polynomial.NewPolyConst(alpha)
	den := x.Sub(aPoly)
	num := polynomial.NewPolyConst(numer)
	return polynomial.NewRationalFunc(num, den).Simplify()
}

func ratOverLinearPow(varName string, numer, alpha *big.Rat, pow int) *polynomial.RationalFunc {
	if numer == nil || numer.Sign() == 0 {
		return polynomial.NewRationalZero()
	}
	if pow <= 0 {
		return polynomial.NewRationalConst(numer)
	}

	x := polynomial.NewPolyVar(varName)
	aPoly := polynomial.NewPolyConst(alpha)
	base := x.Sub(aPoly)
	den := base
	for i := 1; i < pow; i++ {
		den = den.Mul(base)
	}
	num := polynomial.NewPolyConst(numer)
	return polynomial.NewRationalFunc(num, den).Simplify()
}

func factorialRat(n int) *big.Rat {
	if n <= 1 {
		return big.NewRat(1, 1)
	}
	acc := new(big.Int).SetInt64(1)
	for k := 2; k <= n; k++ {
		acc.Mul(acc, big.NewInt(int64(k)))
	}
	return new(big.Rat).SetInt(acc)
}

// rationalLinearPoleOrders returns the multiplicity of each rational pole x=alpha
// in the denominator of r (after simplification), restricted to linear factors over Q.
// The returned map key is alpha.RatString().
func rationalLinearPoleOrders(r *polynomial.RationalFunc, varName string) (map[string]int, bool) {
	r = valueOrZero(r).Simplify()
	if r == nil || r.IsZero() || r.Den == nil || r.Den.IsConstant() {
		return map[string]int{}, true
	}
	denPOF, ok := polyMVToUnivariatePOF(r.Den, varName)
	if !ok || denPOF == nil {
		return nil, false
	}
	factors, err := polynomial.FactorUnivariateQ(denPOF)
	if err != nil {
		return nil, false
	}
	out := make(map[string]int)
	for _, f := range factors {
		if f == nil || f.IsZero() || f.Degree() == 0 {
			continue
		}
		if f.Degree() != 1 || f.Var != varName {
			// Non-linear factor => poles not rational in Q.
			return nil, false
		}
		aRat, ok := constValue(f.LeadingCoeff())
		if !ok || aRat.Sign() == 0 {
			return nil, false
		}
		bRF := f.Const
		if bRF == nil {
			bRF = polynomial.NewRationalZero()
		}
		bRat, ok := constValue(bRF)
		if !ok {
			return nil, false
		}
		alpha := new(big.Rat).Neg(new(big.Rat).Quo(bRat, aRat))
		out[alpha.RatString()]++
	}
	return out, true
}

func kovacicPoleDataEvenOrderGE4(r *polynomial.RationalFunc, D *polynomial.DiffOperator, varName string, alpha *big.Rat, v int) (*polynomial.RationalFunc, *big.Rat, *big.Rat, bool) {
	if r == nil || D == nil || varName == "" || alpha == nil || v < 2 {
		return nil, nil, nil, false
	}

	// Compute t_k for k=0..v-1 in:
	//   r(x) = (x-alpha)^(-2v) * (t0 + t1*(x-alpha) + ...),
	// by differentiating F(x) = (x-alpha)^(2v) * r(x) and evaluating at x=alpha:
	//   t_k = F^{(k)}(alpha) / k!
	x := polynomial.NewPolyVar(varName)
	aPoly := polynomial.NewPolyConst(alpha)
	base := x.Sub(aPoly)
	powPoly := base
	for i := 1; i < 2*v; i++ {
		powPoly = powPoly.Mul(base)
	}
	scale := polynomial.NewRationalFunc(powPoly, polynomial.NewPolyConst(big.NewRat(1, 1)))
	F := r.Mul(scale).Simplify()

	t := make([]*big.Rat, v)
	cur := F
	for k := 0; k <= v-1; k++ {
		val, ok := evalRationalFuncAtRat(cur, varName, alpha)
		if !ok || val == nil {
			return nil, nil, nil, false
		}
		fact := factorialRat(k)
		t[k] = new(big.Rat).Quo(val, fact)
		cur = D.DerivRationalFunc(cur)
	}

	s0, ok := sqrtRatIfSquare(t[0])
	if !ok || s0 == nil || s0.Sign() == 0 {
		return nil, nil, nil, false
	}

	// Compute s_k for k=1..v-2 where S(u)^2 = T(u), and sqrt(r) = u^{-v} S(u).
	s := make([]*big.Rat, v-1) // s[0..v-2]
	s[0] = new(big.Rat).Set(s0)
	for k := 1; k <= v-2; k++ {
		sum := big.NewRat(0, 1)
		for i := 1; i <= k-1; i++ {
			sum.Add(sum, new(big.Rat).Mul(s[i], s[k-i]))
		}
		num := new(big.Rat).Sub(t[k], sum)
		den := new(big.Rat).Mul(big.NewRat(2, 1), s[0])
		if den.Sign() == 0 {
			return nil, nil, nil, false
		}
		s[k] = new(big.Rat).Quo(num, den)
	}

	// Build [√r]_c = Σ_{i=2..v} a_i/(x-alpha)^i where a_i = s[v-i].
	sqrtTerm := polynomial.NewRationalZero()
	for i := 2; i <= v; i++ {
		idx := v - i
		if idx < 0 || idx >= len(s) {
			continue
		}
		ai := s[idx]
		if ai == nil || ai.Sign() == 0 {
			continue
		}
		sqrtTerm = sqrtTerm.Add(ratOverLinearPow(varName, ai, alpha, i))
	}
	sqrtTerm = sqrtTerm.Simplify()

	// b = coeff_{u^{v-1}}(T) - coeff_{u^{v-1}}( ([√r]_c)^2 )
	// where u = x-alpha. Note that coeff_{u^{v-1}}(T) = t[v-1].
	truncSqCoeff := big.NewRat(0, 1)
	m := v - 1
	for i := 0; i <= v-2; i++ {
		j := m - i
		if j < 0 || j > v-2 {
			continue
		}
		truncSqCoeff.Add(truncSqCoeff, new(big.Rat).Mul(s[i], s[j]))
	}
	b := new(big.Rat).Sub(t[v-1], truncSqCoeff)
	ratio := new(big.Rat).Quo(b, s[0])

	half := big.NewRat(1, 2)
	vRat := big.NewRat(int64(v), 1)
	alphaPlus := new(big.Rat).Mul(new(big.Rat).Add(vRat, ratio), half)
	alphaMinus := new(big.Rat).Mul(new(big.Rat).Sub(vRat, ratio), half)
	return sqrtTerm, alphaPlus, alphaMinus, true
}

func kovacicInfinityData(r *polynomial.RationalFunc, D *polynomial.DiffOperator, varName string, field *polynomial.DifferentialField) (*polynomial.RationalFunc, *big.Rat, *big.Rat, bool) {
	if field == nil {
		return kovacicInfinityDataRational(r, D, varName)
	}
	return kovacicInfinityDataConstField(r, D, varName, field)
}

func kovacicInfinityDataRational(r *polynomial.RationalFunc, D *polynomial.DiffOperator, varName string) (*polynomial.RationalFunc, *big.Rat, *big.Rat, bool) {
	r = valueOrZero(r).Simplify()
	if r == nil {
		return nil, nil, nil, false
	}
	if r.IsZero() {
		return polynomial.NewRationalZero(), big.NewRat(0, 1), big.NewRat(0, 1), true
	}

	numPOF, ok1 := polyMVToUnivariatePOF(r.Num, varName)
	denPOF, ok2 := polyMVToUnivariatePOF(r.Den, varName)
	if !ok1 || !ok2 || numPOF == nil || denPOF == nil {
		return nil, nil, nil, false
	}

	degNum := numPOF.Degree()
	degDen := denPOF.Degree()
	ordInf := degDen - degNum // Kovacic convention from the outline

	// Order > 2: [√r]_∞=0, α^+_∞=0, α^-_∞=1
	if ordInf > 2 {
		return polynomial.NewRationalZero(), big.NewRat(0, 1), big.NewRat(1, 1), true
	}

	// Order = 2: b is coefficient of 1/x^2 at infinity = lc(num)/lc(den).
	if ordInf == 2 {
		lcNum, ok := constValue(numPOF.LeadingCoeff())
		if !ok || lcNum == nil {
			return nil, nil, nil, false
		}
		lcDen, ok := constValue(denPOF.LeadingCoeff())
		if !ok || lcDen == nil || lcDen.Sign() == 0 {
			return nil, nil, nil, false
		}
		b := new(big.Rat).Quo(lcNum, lcDen)
		disc := new(big.Rat).Mul(big.NewRat(4, 1), b)
		disc.Add(disc, big.NewRat(1, 1))
		sqrtDisc, ok := sqrtRatIfSquare(disc)
		if !ok {
			return nil, nil, nil, false
		}
		half := big.NewRat(1, 2)
		alphaPlus := new(big.Rat).Mul(new(big.Rat).Add(big.NewRat(1, 1), sqrtDisc), half)
		alphaMinus := new(big.Rat).Mul(new(big.Rat).Sub(big.NewRat(1, 1), sqrtDisc), half)
		return polynomial.NewRationalZero(), alphaPlus, alphaMinus, true
	}

	// For case 1, order at infinity must be even.
	if ordInf%2 != 0 {
		return nil, nil, nil, false
	}

	// Order = -2v ≤ 0 (even): use the polynomial part of r to compute [√r]_∞.
	v := (-ordInf) / 2

	polyPart, _, ok := splitRationalPolyPart(r, varName, nil)
	if !ok || polyPart == nil {
		return nil, nil, nil, false
	}
	polyPart = polyPart.Simplify()
	if polyPart.IsZero() {
		// This happens when v=0 and r decays; already handled above.
		return polynomial.NewRationalZero(), big.NewRat(0, 1), big.NewRat(0, 1), true
	}
	if !polyPart.Den.IsConstant() {
		return nil, nil, nil, false
	}

	coeffs, ok := polyMVUnivariateCoeffMap(polyPart.Num, varName)
	if !ok {
		return nil, nil, nil, false
	}
	deg := maxKey(coeffs)
	if deg != 2*v {
		return nil, nil, nil, false
	}

	a := make([]*big.Rat, v+1) // a[i] coeff for x^i
	lead := coeffs[2*v]
	if lead == nil || lead.Sign() == 0 {
		return nil, nil, nil, false
	}
	aV, ok := sqrtRatIfSquare(lead)
	if !ok || aV == nil || aV.Sign() == 0 {
		return nil, nil, nil, false
	}
	a[v] = new(big.Rat).Set(aV)

	for k := 1; k <= v; k++ {
		exp := 2*v - k
		target := big.NewRat(0, 1)
		if c, ok := coeffs[exp]; ok && c != nil {
			target = c
		}
		sumKnown := big.NewRat(0, 1)
		unknownIdx := v - k
		for i := v - k + 1; i <= v; i++ {
			j := exp - i
			if j < 0 || j > v {
				continue
			}
			if j == unknownIdx {
				continue
			}
			if a[i] == nil || a[j] == nil {
				return nil, nil, nil, false
			}
			sumKnown.Add(sumKnown, new(big.Rat).Mul(a[i], a[j]))
		}
		num := new(big.Rat).Sub(target, sumKnown)
		den := new(big.Rat).Mul(big.NewRat(2, 1), a[v])
		if den.Sign() == 0 {
			return nil, nil, nil, false
		}
		a[unknownIdx] = new(big.Rat).Quo(num, den)
	}

	// Build [√r]_∞ = Σ_{i=0..v} a_i x^i.
	sqrtPoly := polynomial.NewPolyZero()
	for i := 0; i <= v; i++ {
		if a[i] == nil || a[i].Sign() == 0 {
			continue
		}
		term := polynomial.NewPolyMVTerm(varName, i).Mul(polynomial.NewPolyConst(a[i]))
		sqrtPoly = sqrtPoly.Add(term)
	}
	sqrtInf := polynomial.NewRationalFunc(sqrtPoly, polynomial.NewPolyConst(big.NewRat(1, 1))).Simplify()

	// Compute b = coeff(x^{v-1}) in r_poly - coeff(x^{v-1}) in ([√r]_∞)^2.
	b := big.NewRat(0, 1)
	if v-1 >= 0 {
		rCoeff := big.NewRat(0, 1)
		if c, ok := coeffs[v-1]; ok && c != nil {
			rCoeff = c
		}
		sqCoeff := big.NewRat(0, 1)
		for i := 0; i <= v; i++ {
			j := (v - 1) - i
			if j < 0 || j > v {
				continue
			}
			if a[i] == nil || a[j] == nil {
				return nil, nil, nil, false
			}
			sqCoeff.Add(sqCoeff, new(big.Rat).Mul(a[i], a[j]))
		}
		b.Sub(rCoeff, sqCoeff)
	}

	ratio := new(big.Rat).Quo(b, a[v])
	half := big.NewRat(1, 2)
	vRat := big.NewRat(int64(v), 1)
	alphaPlus := new(big.Rat).Mul(new(big.Rat).Sub(ratio, vRat), half)
	alphaMinus := new(big.Rat).Mul(new(big.Rat).Sub(new(big.Rat).Neg(ratio), vRat), half)
	return sqrtInf, alphaPlus, alphaMinus, true
}

func kovacicInfinityDataConstField(r *polynomial.RationalFunc, D *polynomial.DiffOperator, varName string, field *polynomial.DifferentialField) (*polynomial.RationalFunc, *big.Rat, *big.Rat, bool) {
	r = valueOrZero(r).Simplify()
	if r == nil {
		return nil, nil, nil, false
	}
	if r.IsZero() {
		return polynomial.NewRationalZero(), big.NewRat(0, 1), big.NewRat(0, 1), true
	}

	numPOF, err := polynomial.PolyMVToPolyOverFieldByVar(r.Num, varName)
	if err != nil || numPOF == nil {
		return nil, nil, nil, false
	}
	denPOF, err := polynomial.PolyMVToPolyOverFieldByVar(r.Den, varName)
	if err != nil || denPOF == nil {
		return nil, nil, nil, false
	}

	degNum := numPOF.Degree()
	degDen := denPOF.Degree()
	ordInf := degDen - degNum

	if ordInf > 2 {
		return polynomial.NewRationalZero(), big.NewRat(0, 1), big.NewRat(1, 1), true
	}

	if ordInf == 2 {
		lcNum, ok := constValueInField(numPOF.LeadingCoeff(), field)
		if !ok || lcNum == nil {
			return nil, nil, nil, false
		}
		lcDen, ok := constValueInField(denPOF.LeadingCoeff(), field)
		if !ok || lcDen == nil || lcDen.Sign() == 0 {
			return nil, nil, nil, false
		}
		b := new(big.Rat).Quo(lcNum, lcDen)
		disc := new(big.Rat).Mul(big.NewRat(4, 1), b)
		disc.Add(disc, big.NewRat(1, 1))
		sqrtDisc, ok := sqrtRatIfSquare(disc)
		if !ok {
			return nil, nil, nil, false
		}
		half := big.NewRat(1, 2)
		alphaPlus := new(big.Rat).Mul(new(big.Rat).Add(big.NewRat(1, 1), sqrtDisc), half)
		alphaMinus := new(big.Rat).Mul(new(big.Rat).Sub(big.NewRat(1, 1), sqrtDisc), half)
		return polynomial.NewRationalZero(), alphaPlus, alphaMinus, true
	}

	if ordInf%2 != 0 {
		return nil, nil, nil, false
	}

	v := (-ordInf) / 2
	polyPart, _, ok := splitRationalPolyPart(r, varName, field)
	if !ok || polyPart == nil {
		return nil, nil, nil, false
	}
	polyPart = polyPart.Simplify()
	if polyPart.IsZero() {
		return polynomial.NewRationalZero(), big.NewRat(0, 1), big.NewRat(0, 1), true
	}

	denPoly, err := polynomial.PolyMVToPolyOverFieldByVar(polyPart.Den, varName)
	if err != nil || denPoly == nil {
		return nil, nil, nil, false
	}
	if denPoly.Degree() > 0 {
		return nil, nil, nil, false
	}

	coeffs, ok := polyMVUnivariateCoeffMapWithField(polyPart.Num, varName, field)
	if !ok {
		return nil, nil, nil, false
	}
	deg := maxKeyRF(coeffs, field)
	if deg != 2*v {
		return nil, nil, nil, false
	}

	lead := coeffs[2*v]
	if lead == nil || polynomial.IsZeroInField(lead, field) {
		return nil, nil, nil, false
	}
	leadRat, ok := constValueInField(lead, field)
	if !ok || leadRat == nil {
		return nil, nil, nil, false
	}
	leadSqrt, ok := sqrtRatIfSquare(leadRat)
	if !ok || leadSqrt == nil || leadSqrt.Sign() == 0 {
		return nil, nil, nil, false
	}

	a := make([]*polynomial.RationalFunc, v+1)
	a[v] = polynomial.NewRationalConst(leadSqrt)

	for k := 1; k <= v; k++ {
		exp := 2*v - k
		target := polynomial.NewRationalZero()
		if c, ok := coeffs[exp]; ok && c != nil {
			target = c
		}
		sumKnown := polynomial.NewRationalZero()
		unknownIdx := v - k
		for i := v - k + 1; i <= v; i++ {
			j := exp - i
			if j < 0 || j > v {
				continue
			}
			if j == unknownIdx {
				continue
			}
			if a[i] == nil || a[j] == nil {
				return nil, nil, nil, false
			}
			sumKnown = sumKnown.Add(a[i].Mul(a[j]))
		}
		num := target.Sub(sumKnown)
		den := a[v].Mul(polynomial.NewRationalConst(big.NewRat(2, 1)))
		if polynomial.IsZeroInField(den, field) {
			return nil, nil, nil, false
		}
		a[unknownIdx] = num.Div(den).Simplify()
	}

	sqrtPoly := polynomial.NewPolyOverFieldZero()
	for i := 0; i <= v; i++ {
		if a[i] == nil || polynomial.IsZeroInField(a[i], field) {
			continue
		}
		term := polynomial.NewPolyOverFieldMonomial(varName, a[i], i)
		sqrtPoly = sqrtPoly.Add(term)
	}
	sqrtInfRF, err := polynomial.PolyOverFieldToRationalFuncMultivariate(sqrtPoly)
	if err != nil || sqrtInfRF == nil {
		return nil, nil, nil, false
	}
	sqrtInf := sqrtInfRF.Simplify()

	b := polynomial.NewRationalZero()
	if v-1 >= 0 {
		rCoeff := polynomial.NewRationalZero()
		if c, ok := coeffs[v-1]; ok && c != nil {
			rCoeff = c
		}
		sqCoeff := polynomial.NewRationalZero()
		for i := 0; i <= v; i++ {
			j := (v - 1) - i
			if j < 0 || j > v {
				continue
			}
			if a[i] == nil || a[j] == nil {
				return nil, nil, nil, false
			}
			sqCoeff = sqCoeff.Add(a[i].Mul(a[j]))
		}
		b = rCoeff.Sub(sqCoeff)
	}

	ratio := b.Div(a[v]).Simplify()
	ratioRat, ok := constValueInField(ratio, field)
	if !ok || ratioRat == nil {
		return nil, nil, nil, false
	}

	half := big.NewRat(1, 2)
	vRat := big.NewRat(int64(v), 1)
	alphaPlus := new(big.Rat).Mul(new(big.Rat).Sub(ratioRat, vRat), half)
	alphaMinus := new(big.Rat).Mul(new(big.Rat).Sub(new(big.Rat).Neg(ratioRat), vRat), half)
	return sqrtInf, alphaPlus, alphaMinus, true
}

func rfIsUnivariateRationalInVar(r *polynomial.RationalFunc, varName string, field *polynomial.DifferentialField) bool {
	if r == nil || r.IsZero() {
		return true
	}
	if varName == "" {
		return false
	}
	if _, ok := polyMVUnivariateCoeffMapWithField(r.Num, varName, field); !ok {
		return false
	}
	if _, ok := polyMVUnivariateCoeffMapWithField(r.Den, varName, field); !ok {
		return false
	}
	return true
}

func polyMVIsUnivariateInVarWithConstants(p *polynomial.PolyMV, varName string, field *polynomial.DifferentialField) bool {
	if p == nil || p.IsZero() {
		return true
	}
	if p.Var == "" {
		return true
	}
	if p.Var == varName {
		for t := p.Head; t != nil; t = t.Next {
			if t.Coeff == nil {
				continue
			}
			if !polyMVIsConstantInField(t.Coeff, field) {
				return false
			}
		}
		return true
	}
	if !varIsConstantInField(p.Var, field) {
		return false
	}
	for t := p.Head; t != nil; t = t.Next {
		if t.Coeff == nil {
			continue
		}
		if !polyMVIsConstantInField(t.Coeff, field) {
			return false
		}
	}
	return true
}

func polyMVIsConstantInField(p *polynomial.PolyMV, field *polynomial.DifferentialField) bool {
	if p == nil || p.IsZero() {
		return true
	}
	if p.Var == "" {
		return true
	}
	if !varIsConstantInField(p.Var, field) {
		return false
	}
	for t := p.Head; t != nil; t = t.Next {
		if t.Coeff == nil {
			continue
		}
		if !polyMVIsConstantInField(t.Coeff, field) {
			return false
		}
	}
	return true
}

func varIsConstantInField(name string, field *polynomial.DifferentialField) bool {
	if name == "" || field == nil || field.DerivOp == nil || field.DerivOp.VarDeriv == nil {
		return false
	}
	dv, ok := field.DerivOp.VarDeriv[name]
	if !ok || dv == nil {
		return false
	}
	return dv.IsZero()
}

func splitRationalPolyPart(r *polynomial.RationalFunc, varName string, field *polynomial.DifferentialField) (polyPart, proper *polynomial.RationalFunc, ok bool) {
	r = r.Simplify()
	if r == nil || varName == "" {
		return nil, nil, false
	}
	numPOF, err := polynomial.PolyMVToPolyOverFieldByVar(r.Num, varName)
	if err != nil || numPOF == nil {
		return nil, nil, false
	}
	denPOF, err := polynomial.PolyMVToPolyOverFieldByVar(r.Den, varName)
	if err != nil || denPOF == nil {
		return nil, nil, false
	}
	q, rem, err := polynomial.PolyDivide(numPOF, denPOF)
	if err != nil {
		return nil, nil, false
	}
	qRF, err := polynomial.PolyOverFieldToRationalFuncMultivariate(q)
	if err != nil || qRF == nil {
		return nil, nil, false
	}
	if field != nil {
		if reduced, err := polynomial.ReduceRationalFuncModuloField(qRF, field); err == nil && reduced != nil {
			qRF = reduced
		}
	}
	polyPart = qRF.Simplify()

	remRF, err := polynomial.PolyOverFieldToRationalFuncMultivariate(rem)
	if err != nil || remRF == nil {
		return nil, nil, false
	}
	proper = remRF.Div(polynomial.NewRationalFunc(r.Den, polynomial.NewPolyConst(big.NewRat(1, 1)))).Simplify()
	return polyPart, proper, true
}

// solveOmegaPolynomialPart finds polynomial candidates ω_poly ∈ Q[x] satisfying:
//
//	D(ω_poly) + ω_poly^2 = r_poly
//
// where r_poly is a polynomial (rational func with constant denominator).
// It returns up to two candidates corresponding to the sign choice of the leading term.
func solveOmegaPolynomialPart(rPoly *polynomial.RationalFunc, D *polynomial.DiffOperator, varName string, field *polynomial.DifferentialField) ([]*polynomial.RationalFunc, bool) {
	rPoly = valueOrZero(rPoly).Simplify()
	if rPoly.IsZero() {
		return []*polynomial.RationalFunc{polynomial.NewRationalZero()}, true
	}
	if !rPoly.Den.IsConstant() {
		// Should be a polynomial, not a rational with denom.
		return nil, false
	}

	coeffs, ok := polyMVUnivariateCoeffMap(rPoly.Num, varName)
	if !ok {
		return nil, false
	}
	deg := maxKey(coeffs)
	if deg < 0 {
		return []*polynomial.RationalFunc{polynomial.NewRationalZero()}, true
	}
	if deg%2 != 0 {
		// If ω is polynomial of degree n, then ω^2 has degree 2n, so r must have even degree.
		return nil, false
	}

	n := deg / 2
	lead := coeffs[deg]
	if lead == nil || lead.Sign() == 0 {
		return nil, false
	}
	sqrtLead, ok := sqrtRatIfSquare(lead)
	if !ok {
		return nil, false
	}

	onePoly := polynomial.NewPolyConst(big.NewRat(1, 1))

	buildCandidate := func(leadSign int) (*polynomial.RationalFunc, bool) {
		a := make([]*big.Rat, n+1) // a[i] is coeff for x^i

		aN := new(big.Rat).Set(sqrtLead)
		if leadSign < 0 {
			aN.Neg(aN)
		}
		if aN.Sign() == 0 {
			return nil, false
		}
		a[n] = aN

		// Match degrees from 2n-1 down to n using ω^2 only (ω' contributes only up to degree n-1).
		for k := 1; k <= n; k++ {
			mExp := 2*n - k
			target := big.NewRat(0, 1)
			if c, ok := coeffs[mExp]; ok && c != nil {
				target = c
			}

			// Compute sum of known products for degree mExp excluding unknown a[n-k].
			sumKnown := big.NewRat(0, 1)
			unknownIdx := n - k
			for i := n - k + 1; i <= n; i++ {
				j := mExp - i
				if j < 0 || j > n {
					continue
				}
				// Skip the (n, n-k) pair which contains the unknown coefficient.
				// The symmetric (n-k, n) pair is not in this loop's range.
				if j == unknownIdx {
					continue
				}
				if a[i] == nil || a[j] == nil {
					return nil, false
				}
				sumKnown.Add(sumKnown, new(big.Rat).Mul(a[i], a[j]))
			}

			// target = 2*a[n]*a[n-k] + sumKnown
			num := new(big.Rat).Sub(target, sumKnown)
			den := new(big.Rat).Mul(big.NewRat(2, 1), a[n])
			if den.Sign() == 0 {
				return nil, false
			}
			a[n-k] = new(big.Rat).Quo(num, den)
		}

		// Build ω polynomial.
		omegaPoly := polynomial.NewPolyZero()
		for i := 0; i <= n; i++ {
			if a[i] == nil || a[i].Sign() == 0 {
				continue
			}
			term := polynomial.NewPolyMVTerm(varName, i).Mul(polynomial.NewPolyConst(a[i]))
			omegaPoly = omegaPoly.Add(term)
		}
		omega := polynomial.NewRationalFunc(omegaPoly, onePoly).Simplify()

		// Verify full equality with the actual derivation.
		if D == nil {
			return nil, false
		}
		res := D.DerivRationalFunc(omega).Add(omega.Mul(omega)).Sub(rPoly).Simplify()
		if polynomial.IsZeroInField(res, field) {
			return omega, true
		}
		return nil, false
	}

	out := make([]*polynomial.RationalFunc, 0, 2)
	if cand, ok := buildCandidate(1); ok && cand != nil {
		out = append(out, cand)
	}
	if cand, ok := buildCandidate(-1); ok && cand != nil {
		if len(out) == 0 || cand.String() != out[0].String() {
			out = append(out, cand)
		}
	}
	if len(out) == 0 {
		return nil, false
	}
	return out, true
}

func maxKey(m map[int]*big.Rat) int {
	max := -1
	for k := range m {
		if k > max {
			max = k
		}
	}
	return max
}

func maxKeyRF(m map[int]*polynomial.RationalFunc, field *polynomial.DifferentialField) int {
	max := -1
	for k, v := range m {
		if v == nil || polynomial.IsZeroInField(v, field) {
			continue
		}
		if k > max {
			max = k
		}
	}
	return max
}

func polyMVUnivariateCoeffMap(p *polynomial.PolyMV, varName string) (map[int]*big.Rat, bool) {
	if p == nil || p.IsZero() {
		return map[int]*big.Rat{}, true
	}
	if p.Var != "" && p.Var != varName {
		return nil, false
	}
	out := make(map[int]*big.Rat)
	if p.Const != nil && p.Const.Sign() != 0 {
		out[0] = new(big.Rat).Set(p.Const)
	}
	for t := p.Head; t != nil; t = t.Next {
		if t.Coeff == nil || t.Coeff.IsZero() {
			continue
		}
		if t.Coeff.Var != "" || t.Coeff.Const == nil {
			return nil, false
		}
		out[t.Exp] = new(big.Rat).Set(t.Coeff.Const)
	}
	return out, true
}

func polyMVUnivariateCoeffMapWithField(p *polynomial.PolyMV, varName string, field *polynomial.DifferentialField) (map[int]*polynomial.RationalFunc, bool) {
	if p == nil || p.IsZero() {
		return map[int]*polynomial.RationalFunc{}, true
	}
	if varName == "" {
		return nil, false
	}
	pof, err := polynomial.PolyMVToPolyOverFieldByVar(p, varName)
	if err != nil || pof == nil {
		return nil, false
	}

	isConst := func(r *polynomial.RationalFunc) bool {
		if r == nil || r.IsZero() {
			return true
		}
		if field == nil {
			return r.IsConstant()
		}
		return polynomial.IsConstantInField(r, field)
	}
	normalize := func(r *polynomial.RationalFunc) *polynomial.RationalFunc {
		if r == nil {
			return polynomial.NewRationalZero()
		}
		r = r.Simplify()
		if field != nil {
			if reduced, err := polynomial.ReduceRationalFuncModuloField(r, field); err == nil && reduced != nil {
				return reduced.Simplify()
			}
		}
		return r
	}

	out := make(map[int]*polynomial.RationalFunc)
	if pof.Const != nil && !polynomial.IsZeroInField(pof.Const, field) {
		c := normalize(pof.Const)
		if !isConst(c) {
			return nil, false
		}
		out[0] = c
	}
	for t := pof.Head; t != nil; t = t.Next {
		if t.Coeff == nil || polynomial.IsZeroInField(t.Coeff, field) {
			continue
		}
		c := normalize(t.Coeff)
		if !isConst(c) {
			return nil, false
		}
		out[t.Exp] = c
	}
	return out, true
}

func polyMVToUnivariatePOF(p *polynomial.PolyMV, varName string) (*polynomial.PolyOverField, bool) {
	if p == nil || p.IsZero() {
		return polynomial.NewPolyOverFieldZero(), true
	}
	if p.Var == "" {
		if p.Const == nil || p.Const.Sign() == 0 {
			return polynomial.NewPolyOverFieldZero(), true
		}
		return polynomial.NewPolyOverFieldConst(polynomial.NewRationalConst(p.Const)), true
	}
	if p.Var != varName {
		return nil, false
	}
	res := polynomial.NewPolyOverFieldZero()
	if p.Const != nil && p.Const.Sign() != 0 {
		res = res.Add(polynomial.NewPolyOverFieldConst(polynomial.NewRationalConst(p.Const)))
	}
	for t := p.Head; t != nil; t = t.Next {
		if t.Coeff == nil || t.Coeff.IsZero() {
			continue
		}
		if t.Coeff.Var != "" || t.Coeff.Const == nil {
			return nil, false
		}
		coeff := polynomial.NewRationalConst(t.Coeff.Const)
		res = res.Add(polynomial.NewPolyOverFieldMonomial(varName, coeff, t.Exp))
	}
	return res, true
}

func rationalPolesOrderLeq2(rProper *polynomial.RationalFunc, varName string) ([]*big.Rat, bool) {
	rProper = valueOrZero(rProper).Simplify()
	if rProper.IsZero() || rProper.Den == nil || rProper.Den.IsConstant() {
		return nil, true
	}
	denPOF, ok := polyMVToUnivariatePOF(rProper.Den, varName)
	if !ok || denPOF == nil {
		return nil, false
	}
	factors, err := polynomial.FactorUnivariateQ(denPOF)
	if err != nil {
		return nil, false
	}
	mults := make(map[string]int)
	poles := make(map[string]*big.Rat)
	for _, f := range factors {
		if f == nil || f.IsZero() || f.Degree() == 0 {
			continue
		}
		if f.Degree() != 1 || f.Var != varName {
			// Non-linear factor => poles not rational => out of scope for restricted solver.
			return nil, false
		}
		aRat, ok := constValue(f.LeadingCoeff())
		if !ok || aRat.Sign() == 0 {
			return nil, false
		}
		bRF := f.Const
		if bRF == nil {
			bRF = polynomial.NewRationalZero()
		}
		bRat, ok := constValue(bRF)
		if !ok {
			return nil, false
		}
		alpha := new(big.Rat).Neg(new(big.Rat).Quo(bRat, aRat))
		key := alpha.RatString()
		mults[key]++
		poles[key] = alpha
		if mults[key] > 2 {
			return nil, false
		}
	}
	out := make([]*big.Rat, 0, len(poles))
	for _, a := range poles {
		out = append(out, a)
	}
	return out, true
}

func coeffDoublePoleAt(r *polynomial.RationalFunc, varName string, alpha *big.Rat) (*big.Rat, bool) {
	r = valueOrZero(r).Simplify()
	if r.IsZero() {
		return big.NewRat(0, 1), true
	}
	x := polynomial.NewPolyVar(varName)
	aPoly := polynomial.NewPolyConst(alpha)
	diff := x.Sub(aPoly)
	diff2 := diff.Mul(diff)
	scale := polynomial.NewRationalFunc(diff2, polynomial.NewPolyConst(big.NewRat(1, 1)))
	tmp := r.Mul(scale).Simplify()
	val, ok := evalRationalFuncAtRat(tmp, varName, alpha)
	if !ok {
		return nil, false
	}
	return val, true
}

func residuesForDoublePoleCoeff(b2 *big.Rat) []*big.Rat {
	if b2 == nil {
		return nil
	}
	disc := new(big.Rat).Mul(big.NewRat(4, 1), b2)
	disc.Add(disc, big.NewRat(1, 1))
	sqrtDisc, ok := sqrtRatIfSquare(disc)
	if !ok {
		return nil
	}
	half := big.NewRat(1, 2)
	e1 := new(big.Rat).Add(big.NewRat(1, 1), sqrtDisc)
	e1.Mul(e1, half)
	e2 := new(big.Rat).Sub(big.NewRat(1, 1), sqrtDisc)
	e2.Mul(e2, half)
	if e1.Cmp(e2) == 0 {
		return []*big.Rat{e1}
	}
	return []*big.Rat{e1, e2}
}

func evalRationalFuncAtRat(r *polynomial.RationalFunc, varName string, alpha *big.Rat) (*big.Rat, bool) {
	if r == nil || r.IsZero() {
		return big.NewRat(0, 1), true
	}
	num, ok := evalPolyMVAtRatUnivariate(r.Num, varName, alpha)
	if !ok {
		return nil, false
	}
	den, ok := evalPolyMVAtRatUnivariate(r.Den, varName, alpha)
	if !ok || den.Sign() == 0 {
		return nil, false
	}
	return new(big.Rat).Quo(num, den), true
}

func evalPolyMVAtRatUnivariate(p *polynomial.PolyMV, varName string, alpha *big.Rat) (*big.Rat, bool) {
	if p == nil || p.IsZero() {
		return big.NewRat(0, 1), true
	}
	if p.Var == "" {
		if p.Const == nil {
			return big.NewRat(0, 1), true
		}
		return new(big.Rat).Set(p.Const), true
	}
	if p.Var != varName {
		return nil, false
	}
	// Evaluate Σ c_k * alpha^k + const
	sum := big.NewRat(0, 1)
	if p.Const != nil {
		sum.Add(sum, p.Const)
	}
	for t := p.Head; t != nil; t = t.Next {
		if t.Coeff == nil || t.Coeff.IsZero() {
			continue
		}
		if t.Coeff.Var != "" || t.Coeff.Const == nil {
			return nil, false
		}
		pow := powRat(alpha, t.Exp)
		term := new(big.Rat).Mul(t.Coeff.Const, pow)
		sum.Add(sum, term)
	}
	return sum, true
}

func powRat(a *big.Rat, n int) *big.Rat {
	if n == 0 {
		return big.NewRat(1, 1)
	}
	if n < 0 {
		// Not expected for polynomial evaluation.
		return big.NewRat(0, 1)
	}
	res := big.NewRat(1, 1)
	base := new(big.Rat).Set(a)
	exp := n
	for exp > 0 {
		if exp&1 == 1 {
			res.Mul(res, base)
		}
		exp >>= 1
		if exp > 0 {
			base.Mul(base, base)
		}
	}
	return res
}

func solvePolynomialFactorForOmega(phi, A *polynomial.RationalFunc, D *polynomial.DiffOperator, varName string, deg int, field *polynomial.DifferentialField) (*polynomial.RationalFunc, bool) {
	if deg <= 0 {
		return nil, false
	}

	onePoly := polynomial.NewPolyConst(big.NewRat(1, 1))
	two := polynomial.NewRationalConst(big.NewRat(2, 1))

	// Unknown coefficients for x^0..x^(deg-1); leading coefficient of x^deg is fixed to 1.
	unknowns := deg
	E := make([]*polynomial.RationalFunc, 0, deg+1)

	for k := 0; k <= deg; k++ {
		xk := polynomial.NewPolyMVTerm(varName, k)
		xkRF := polynomial.NewRationalFunc(xk, onePoly)
		d1 := D.DerivRationalFunc(xkRF)
		d2 := D.DerivRationalFunc(d1)
		term := d2.Add(two.Mul(phi).Mul(d1)).Add(A.Mul(xkRF)).Simplify()
		E = append(E, term)
	}

	// Build common denominator as product so divisibility is guaranteed.
	commonDen := onePoly
	for _, ek := range E {
		if ek == nil || ek.IsZero() {
			continue
		}
		commonDen = commonDen.Mul(ek.Den)
	}

	// N_k = E_k * commonDen (polynomial numerator).
	N := make([]*polynomial.PolyMV, deg+1)
	for k := 0; k <= deg; k++ {
		ek := E[k]
		if ek == nil || ek.IsZero() {
			N[k] = polynomial.NewPolyZero()
			continue
		}
		quot, err := polynomial.PolyMVExactDiv(commonDen, ek.Den)
		if err != nil {
			return nil, false
		}
		N[k] = ek.Num.Mul(quot)
	}

	// Build linear system Σ_{k<deg} p_k N_k = -N_deg  (since leading coeff is 1).
	coeffMaps := make([]map[int]*polynomial.RationalFunc, deg+1)
	allExps := make(map[int]bool)
	for k := 0; k <= deg; k++ {
		m, ok := polyMVUnivariateCoeffMapWithField(N[k], varName, field)
		if !ok {
			return nil, false
		}
		coeffMaps[k] = m
		for e := range m {
			allExps[e] = true
		}
	}

	exps := make([]int, 0, len(allExps))
	for e := range allExps {
		exps = append(exps, e)
	}
	// Stable order: increasing exponent.
	for i := 0; i < len(exps); i++ {
		for j := i + 1; j < len(exps); j++ {
			if exps[j] < exps[i] {
				exps[i], exps[j] = exps[j], exps[i]
			}
		}
	}

	aug := polynomial.NewRFMatrix(len(exps), unknowns+1)
	for i, e := range exps {
		// RHS = -coeff(N_deg, e)
		rhs := polynomial.NewRationalZero()
		if c, ok := coeffMaps[deg][e]; ok && c != nil {
			rhs = c.Neg()
		}
		aug.Set(i, unknowns, rhs)

		for k := 0; k < deg; k++ {
			ck := polynomial.NewRationalZero()
			if c, ok := coeffMaps[k][e]; ok && c != nil {
				ck = c
			}
			aug.Set(i, k, ck)
		}
	}

	sol, err := polynomial.SolveLinearSystemAugmentedWithField(aug, field)
	if err != nil || len(sol) != unknowns {
		return nil, false
	}

	// Build P(x) = x^deg + Σ_{k=0..deg-1} p_k x^k
	P := polynomial.NewPolyOverFieldMonomial(varName, polynomial.NewRationalOne(), deg)
	for k := 0; k < deg; k++ {
		pk := valueOrZero(sol[k])
		if polynomial.IsZeroInField(pk, field) {
			continue
		}
		term := polynomial.NewPolyOverFieldMonomial(varName, pk, k)
		P = P.Add(term)
	}
	Ppoly, err := polynomial.PolyOverFieldToRationalFuncMultivariate(P)
	if err != nil || Ppoly == nil {
		return nil, false
	}
	return Ppoly.Simplify(), true
}

// solveRiccatiEliminationHeuristic attempts to find a rational elimination multiplier m
// for the Riccati equation:
//
//	D(m) = aij*m^2 + (aii-ajj)*m - aji
//
// by trying a small set of structurally-motivated candidates and verifying them.
//
// This is intentionally conservative: it only returns m when verification succeeds.
func solveRiccatiEliminationHeuristic(aij, aii, ajj, aji *polynomial.RationalFunc, D *polynomial.DiffOperator, field *polynomial.DifferentialField) (*polynomial.RationalFunc, bool) {
	if D == nil {
		return nil, false
	}

	aij = valueOrZero(aij)
	aii = valueOrZero(aii)
	ajj = valueOrZero(ajj)
	aji = valueOrZero(aji)

	a := aij
	b := aii.Sub(ajj)
	c := aji.Neg()

	verify := func(m *polynomial.RationalFunc) bool {
		if m == nil {
			return false
		}
		lhs := D.DerivRationalFunc(m)
		rhs := a.Mul(m).Mul(m).Add(b.Mul(m)).Add(c)
		res := lhs.Sub(rhs).Simplify()
		return polynomial.IsZeroInField(res, field)
	}

	candidates := make([]*polynomial.RationalFunc, 0, 8)
	candidates = append(candidates, polynomial.NewRationalZero())

	// Very common in gauge eliminations: m ≈ aji/aij when that ratio happens to satisfy Riccati.
	if aij != nil && !aij.IsZero() {
		candidates = append(candidates, aji.Div(aij))
	}

	// Some simple linearized guesses.
	if b != nil && !b.IsZero() {
		candidates = append(candidates, aji.Neg().Div(b)) // solves the linear part when aij*m^2 is negligible
	}
	if aij != nil && !aij.IsZero() {
		candidates = append(candidates, b.Neg().Div(aij))
	}

	// Also try ±1 which often appears in constant-coupling rotations.
	candidates = append(candidates, polynomial.NewRationalOne(), polynomial.NewRationalOne().Neg())

	seen := make(map[string]bool, len(candidates))
	for _, m := range candidates {
		if m == nil {
			continue
		}
		key := m.String()
		if seen[key] {
			continue
		}
		seen[key] = true
		if verify(m) {
			return m, true
		}
	}

	return nil, false
}

func solveUpperTriangularMatrix(A [][]*polynomial.RationalFunc, B []*polynomial.RationalFunc, D *polynomial.DiffOperator, field *polynomial.DifferentialField, fieldVar string) ([]*polynomial.RationalFunc, error) {
	n := len(B)
	solutions := make([]*polynomial.RationalFunc, n)

	for i := n - 1; i >= 0; i-- {
		rhs := valueOrZero(B[i])
		for j := i + 1; j < n; j++ {
			aij := valueOrZero(A[i][j])
			if polynomial.IsZeroInField(aij, field) {
				continue
			}
			if solutions[j] == nil {
				return nil, fmt.Errorf("missing solution for component %d needed for %d", j, i)
			}
			rhs = rhs.Sub(aij.Mul(solutions[j]))
		}

		aDiag := valueOrZero(A[i][i])
		y, ok, err := polynomial.RischDEGeneralFromRF(aDiag, rhs, D, field, fieldVar)
		if polynomial.IsZeroInField(aDiag, field) && (!ok || err != nil) {
			y, err = integrateRationalDerivative(rhs, D, fieldVar, field)
			ok = err == nil
		}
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

func integrateRationalDerivative(rhs *polynomial.RationalFunc, D *polynomial.DiffOperator, fieldVar string, field *polynomial.DifferentialField) (*polynomial.RationalFunc, error) {
	if rhs == nil || polynomial.IsZeroInField(rhs, field) {
		return polynomial.NewRationalZero(), nil
	}

	num := polynomial.RationalFuncToPolyOverField(rhs, fieldVar)
	den := polynomial.NewPolyOverFieldConst(polynomial.NewRationalOne())

	if field == nil {
		field = polynomial.NewDifferentialField(fieldVar)
		if D != nil && D.VarDeriv != nil {
			for v, dv := range D.VarDeriv {
				field.DerivOp.VarDeriv[v] = dv
			}
		}
	}

	res, err := polynomial.Integrate(num, den, field)
	if err != nil {
		return nil, err
	}
	if res == nil || !res.IsElementary || res.NonElementaryPart != nil || len(res.LogParts) != 0 || len(res.ExpLogParts) != 0 || len(res.RealLogParts) != 0 || len(res.ArctanParts) != 0 {
		return nil, fmt.Errorf("integral is not a rational function")
	}
	if res.RationalPartNum == nil {
		return nil, fmt.Errorf("missing rational part numerator")
	}
	rDen := res.RationalPartDen
	if rDen == nil {
		rDen = polynomial.NewPolyOverFieldConst(polynomial.NewRationalOne())
	}

	return polynomial.NewRationalFunc(res.RationalPartNum.ToPolyMV(), rDen.ToPolyMV()), nil
}

func solveConstantQuadraticRF(a, b, c *polynomial.RationalFunc) (*polynomial.RationalFunc, bool) {
	aRat, ok := constValue(a)
	if !ok || aRat.Sign() == 0 {
		return nil, false
	}
	bRat, ok := constValue(b)
	if !ok {
		return nil, false
	}
	cRat, ok := constValue(c)
	if !ok {
		return nil, false
	}

	disc := new(big.Rat).Mul(bRat, bRat)
	fourAC := new(big.Rat).Mul(aRat, cRat)
	fourAC.Mul(fourAC, big.NewRat(4, 1))
	disc.Sub(disc, fourAC)

	sqrtDisc, ok := sqrtRatIfSquare(disc)
	if !ok {
		return nil, false
	}

	num := new(big.Rat).Neg(bRat)
	num.Add(num, sqrtDisc)
	den := new(big.Rat).Mul(aRat, big.NewRat(2, 1))
	if den.Sign() == 0 {
		return nil, false
	}
	root := new(big.Rat).Quo(num, den)
	return polynomial.NewRationalConst(root), true
}

func constValue(r *polynomial.RationalFunc) (*big.Rat, bool) {
	if r == nil {
		return big.NewRat(0, 1), true
	}
	if r.IsZero() {
		return big.NewRat(0, 1), true
	}
	if !r.IsConstant() {
		return nil, false
	}
	if r.Num == nil || r.Den == nil || r.Num.Const == nil || r.Den.Const == nil {
		return nil, false
	}
	return new(big.Rat).Quo(r.Num.Const, r.Den.Const), true
}

func constValueInField(r *polynomial.RationalFunc, field *polynomial.DifferentialField) (*big.Rat, bool) {
	if r == nil || r.IsZero() {
		return big.NewRat(0, 1), true
	}
	if field != nil {
		if reduced, err := polynomial.ReduceRationalFuncModuloField(r, field); err == nil && reduced != nil {
			r = reduced.Simplify()
		}
	}
	return constValue(r)
}

func sqrtRatIfSquare(r *big.Rat) (*big.Rat, bool) {
	if r == nil || r.Sign() < 0 {
		return nil, false
	}
	num := new(big.Int).Set(r.Num())
	den := new(big.Int).Set(r.Denom())

	sqrtNum := new(big.Int).Sqrt(num)
	if new(big.Int).Mul(sqrtNum, sqrtNum).Cmp(num) != 0 {
		return nil, false
	}
	sqrtDen := new(big.Int).Sqrt(den)
	if new(big.Int).Mul(sqrtDen, sqrtDen).Cmp(den) != 0 {
		return nil, false
	}
	return new(big.Rat).SetFrac(sqrtNum, sqrtDen), true
}
