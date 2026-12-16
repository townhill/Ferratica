package algebraic

import (
	"ferratica/polynomial"
	"errors"
	"fmt"
)

// QuadraticExprToGeneralTowerElem converts a QuadraticExpr (a + b√Δ) to a GeneralTowerElem.
func QuadraticExprToGeneralTowerElem(q *QuadraticExpr, t *GeneralTower) (*GeneralTowerElem, error) {
	if q == nil {
		return NewGeneralTowerElemZero(t), nil
	}

	// Check if tower has the right quadratic extension
	if len(t.Levels) == 0 {
		// Tower has no extensions - q must be rational
		if q.B != nil && !q.B.IsZero() {
			return nil, fmt.Errorf("QuadraticExprToGeneralTowerElem: tower has no extensions but q has non-zero B")
		}
		return NewGeneralTowerElemFromRF(t, q.A), nil
	}

	// Find matching level
	levelIdx := -1
	for i, level := range t.Levels {
		if level.Type == ExtQuadratic && level.Delta != nil {
			// Compare deltas by string representation (heuristic)
			if level.Delta.String() == q.Delta.String() {
				levelIdx = i
				break
			}
		}
	}

	if levelIdx < 0 && q.B != nil && !q.B.IsZero() {
		// Delta not found in tower - need to adjoin it
		return nil, fmt.Errorf("QuadraticExprToGeneralTowerElem: delta %v not in tower", q.Delta)
	}

	// For single-level quadratic tower
	if len(t.Levels) == 1 && levelIdx == 0 {
		elem := NewGeneralTowerElemZero(t)
		if q.A != nil {
			elem.coeffs[0] = q.A
		}
		if q.B != nil {
			elem.coeffs[1] = q.B
		}
		return elem, nil
	}

	// For multi-level or non-matching towers
	if q.B == nil || q.B.IsZero() {
		return NewGeneralTowerElemFromRF(t, q.A), nil
	}

	return nil, fmt.Errorf("QuadraticExprToGeneralTowerElem: multi-level tower conversion not yet implemented")
}

// GeneralTowerElemToQuadraticExpr converts a GeneralTowerElem back to QuadraticExpr.
// Only works for single-level quadratic towers.
func GeneralTowerElemToQuadraticExpr(e *GeneralTowerElem) (*QuadraticExpr, error) {
	if e == nil || e.Tower == nil {
		return nil, fmt.Errorf("GeneralTowerElemToQuadraticExpr: nil element or tower")
	}

	if len(e.Tower.Levels) == 0 {
		// Base field element
		var a *polynomial.RationalFunc
		if len(e.coeffs) > 0 && e.coeffs[0] != nil {
			a = e.coeffs[0]
		} else {
			a = polynomial.NewRationalZero()
		}
		return &QuadraticExpr{A: a, B: polynomial.NewRationalZero(), Delta: polynomial.NewRationalOne()}, nil
	}

	if len(e.Tower.Levels) != 1 || e.Tower.Levels[0].Type != ExtQuadratic {
		return nil, fmt.Errorf("GeneralTowerElemToQuadraticExpr: not a single-level quadratic tower")
	}

	level := e.Tower.Levels[0]
	var a, b *polynomial.RationalFunc
	if len(e.coeffs) > 0 && e.coeffs[0] != nil {
		a = e.coeffs[0]
	} else {
		a = polynomial.NewRationalZero()
	}
	if len(e.coeffs) > 1 && e.coeffs[1] != nil {
		b = e.coeffs[1]
	} else {
		b = polynomial.NewRationalZero()
	}

	return &QuadraticExpr{A: a, B: b, Delta: level.Delta}, nil
}

// CoupledODESystemGeneralTowerOptions holds options for general tower solving.
type CoupledODESystemGeneralTowerOptions struct {
	MaxTowerDepth int  // Maximum tower depth (default 4)
	MaxDegree     int  // Maximum extension degree per level (default 4)
	UseSqrtFast   bool // Use fast SqrtTower path for quadratic-only (default true)
}

// DefaultGeneralTowerOptions returns the default options.
func DefaultGeneralTowerOptions() *CoupledODESystemGeneralTowerOptions {
	return &CoupledODESystemGeneralTowerOptions{
		MaxTowerDepth: 4,
		MaxDegree:     4,
		UseSqrtFast:   true,
	}
}

// SolveLiouvillianGeneralTower solves D(G) + A·G = B using a GeneralTower.
// This extends SolveLiouvillianTower to support higher-degree extensions.
func (sys *CoupledODESystem) SolveLiouvillianGeneralTower(opts *CoupledODESystemGeneralTowerOptions) ([]*GeneralTowerElem, error) {
	if sys == nil {
		return nil, fmt.Errorf("CoupledODESystem: nil system")
	}
	if sys.D == nil {
		return nil, fmt.Errorf("CoupledODESystem: nil DiffOperator")
	}
	if opts == nil {
		opts = DefaultGeneralTowerOptions()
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

	// Try fast SqrtTower path first for quadratic cases
	if opts.UseSqrtFast {
		sqrtSol, err := sys.SolveLiouvillianTower()
		if err == nil {
			// Convert SqrtTowerElem to GeneralTowerElem
			return convertSqrtSolutionToGeneral(sqrtSol, fieldVar, sys.D)
		}

		// If we got a QuadraticExtensionRequiredError, we can continue
		// Otherwise, propagate the error
		var qErr *QuadraticExtensionRequiredError
		if !errors.As(err, &qErr) {
			// Check for RiccatiTowerUnsupportedError which indicates we need general approach
			var ricErr *RiccatiTowerUnsupportedError
			if !errors.As(err, &ricErr) {
				return nil, err
			}
		}
	}

	// Create a GeneralTower
	tower, err := NewGeneralTower(fieldVar, sys.D)
	if err != nil {
		return nil, err
	}

	// Track requested extensions
	requestedDeltas := make(map[string]bool)

	// Iteratively adjoin extensions
	for step := 0; step <= opts.MaxTowerDepth; step++ {
		// Try to solve with current tower
		solution, err := SolveGeneralTower(sys.A, sys.B, tower, sys.Field)
		if err == nil {
			return solution, nil
		}

		// Check if an extension is needed
		var genErr *GeneralExtensionRequiredError
		if errors.As(err, &genErr) {
			// Adjoin the requested extension
			key := fmt.Sprintf("%v:%s", genErr.Type, genErr.Delta)
			if requestedDeltas[key] {
				return nil, fmt.Errorf("SolveLiouvillianGeneralTower: extension %s already requested", key)
			}
			requestedDeltas[key] = true

			switch genErr.Type {
			case ExtQuadratic:
				tower, err = tower.AdjoinQuadratic(genErr.Delta)
			case ExtCubic:
				tower, err = tower.AdjoinCubic(genErr.Delta)
			case ExtGeneral:
				tower, err = tower.AdjoinGeneral(genErr.MinimalPoly, "")
			}
			if err != nil {
				return nil, fmt.Errorf("SolveLiouvillianGeneralTower: adjoin failed: %w", err)
			}
			continue
		}

		// Check for other extension requests
		var qErr *QuadraticExtensionRequiredError
		if errors.As(err, &qErr) && qErr.M != nil && qErr.M.Delta != nil {
			key := fmt.Sprintf("quadratic:%s", qErr.M.Delta.String())
			if requestedDeltas[key] {
				return nil, fmt.Errorf("SolveLiouvillianGeneralTower: extension %s already requested", key)
			}
			requestedDeltas[key] = true

			tower, err = tower.AdjoinQuadratic(qErr.M.Delta)
			if err != nil {
				return nil, fmt.Errorf("SolveLiouvillianGeneralTower: adjoin quadratic failed: %w", err)
			}
			continue
		}

		// Unknown error
		return nil, err
	}

	return nil, fmt.Errorf("SolveLiouvillianGeneralTower: exceeded max tower depth %d", opts.MaxTowerDepth)
}

// convertSqrtSolutionToGeneral converts SqrtTowerElem solutions to GeneralTowerElem.
func convertSqrtSolutionToGeneral(sqrtSol []*SqrtTowerElem, baseVar string, D *polynomial.DiffOperator) ([]*GeneralTowerElem, error) {
	if len(sqrtSol) == 0 {
		return nil, nil
	}

	// Get the SqrtTower from the first non-nil element
	var sqrtTower *SqrtTower
	for _, s := range sqrtSol {
		if s != nil && s.Tower != nil {
			sqrtTower = s.Tower
			break
		}
	}

	// Create corresponding GeneralTower
	genTower, err := NewGeneralTower(baseVar, D)
	if err != nil {
		return nil, err
	}

	if sqrtTower != nil {
		// Adjoin each delta from SqrtTower
		for _, delta := range sqrtTower.baseDeltas() {
			genTower, err = genTower.AdjoinQuadratic(delta)
			if err != nil {
				return nil, err
			}
		}
	}

	// Convert each element
	result := make([]*GeneralTowerElem, len(sqrtSol))
	for i, s := range sqrtSol {
		if s == nil {
			result[i] = NewGeneralTowerElemZero(genTower)
			continue
		}

		// Copy coefficients
		elem := NewGeneralTowerElemZero(genTower)
		for j := 0; j < len(s.coeffs) && j < len(elem.coeffs); j++ {
			if s.coeffs[j] != nil {
				elem.coeffs[j] = s.coeffs[j]
			}
		}
		result[i] = elem
	}

	return result, nil
}

// SolveWithKovacicCase3 attempts to solve using Kovacic Case-3 (finite groups).
// This is useful for equations with A₄, S₄, or A₅ Galois groups.
func (sys *CoupledODESystem) SolveWithKovacicCase3(field *polynomial.DifferentialField) ([]*GeneralTowerElem, error) {
	// For now, this is a placeholder that tries the existing Kovacic Case-3
	// and wraps the result in GeneralTowerElem

	// Case-3 is for single second-order ODEs: w'' = r*w
	// We need to extract r from the system if possible

	if len(sys.B) != 2 || len(sys.A) != 2 {
		return nil, fmt.Errorf("SolveWithKovacicCase3: requires 2x2 system")
	}

	// Check if this matches the pattern w'' = r*w
	// which is equivalent to [w, w']' = [[0, 1], [r, 0]] [w, w']

	fieldVar := sys.FieldVar
	if fieldVar == "" {
		for v := range sys.D.VarDeriv {
			fieldVar = v
			break
		}
	}

	// Extract r from A[1][0] (if pattern matches)
	a00 := valueOrZero(sys.A[0][0])
	// a01 is not used in the current pattern check
	a10 := valueOrZero(sys.A[1][0])
	a11 := valueOrZero(sys.A[1][1])

	// Pattern: A = [[0, -1], [-r, 0]] for our convention D(G) + A*G = B
	// Or A = [[0, 1], [r, 0]] depending on signs
	if !a00.IsZero() || !a11.IsZero() {
		return nil, fmt.Errorf("SolveWithKovacicCase3: A[0][0] and A[1][1] must be zero")
	}

	r := a10.Neg() // r = -A[1][0]

	// Try Kovacic Case-3
	omegaPoly, caseN, ok := solveRiccatiOmegaCase3(r.Simplify(), sys.D, fieldVar, field)
	if !ok || omegaPoly == nil {
		return nil, fmt.Errorf("SolveWithKovacicCase3: no Case-3 solution found")
	}

	_ = caseN // Could use this to determine the algebraic degree

	// The result is an algebraic extension - create GeneralTower with this extension
	tower, err := NewGeneralTower(fieldVar, sys.D)
	if err != nil {
		return nil, err
	}

	// Adjoin the extension defined by omegaPoly
	tower, err = tower.AdjoinGeneral(omegaPoly, "ω")
	if err != nil {
		return nil, err
	}

	// The solution is related to ω
	// For now, return the omega as the solution indicator
	result := make([]*GeneralTowerElem, len(sys.B))
	for i := range result {
		result[i] = NewGeneralTowerElemZero(tower)
	}

	// First component gets ω
	if len(result) > 0 {
		result[0].coeffs[0] = polynomial.NewRationalOne()
		if len(result[0].coeffs) > 1 {
			result[0].coeffs[1] = polynomial.NewRationalOne()
		}
	}

	return result, nil
}
