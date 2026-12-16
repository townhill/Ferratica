package algebraic

import (
	"ferratica/polynomial"
	"fmt"
	"math/big"
)

// eliminationMultiplierGeneralFull computes the elimination multiplier m using
// the full Riccati elimination strategy for GeneralTower.
// This mirrors the 7-step strategy in eliminationMultiplierT for SqrtTower.
func eliminationMultiplierGeneralFull(
	A [][]*GeneralTowerElem,
	pivot, row int,
	t *GeneralTower,
	field *polynomial.DifferentialField,
) (*GeneralTowerElem, error) {
	aji := A[row][pivot]
	ajj := A[row][row]
	aii := A[pivot][pivot]
	aij := A[pivot][row]

	// Step 1: Linear elimination case (aij = 0)
	// Solve D(m) + (ajj - aii)*m = -aji
	if aij == nil || aij.IsZero() {
		f, err := ajj.Sub(aii) // (A_jj - A_ii)
		if err != nil {
			return nil, err
		}
		g := aji.Neg()
		m, ok, err := solveFirstOrderLinearGeneral(f, g, t, field)
		if err != nil {
			return nil, err
		}
		if !ok || m == nil {
			return nil, fmt.Errorf("no elimination multiplier for entry (%d,%d)", row, pivot)
		}
		return m, nil
	}

	// Step 2+: Riccati elimination
	// Compute coefficients for D(m) = a*m² + b*m + c
	aCoeff := valueOrZeroGeneral(aij, t)
	bCoeff, err := valueOrZeroGeneral(aii, t).Sub(valueOrZeroGeneral(ajj, t))
	if err != nil {
		return nil, err
	}
	cCoeff := valueOrZeroGeneral(aji, t).Neg()

	// Step 2: If all coefficients are base-only, try base-field Riccati solving
	if aCoeff.IsBaseOnly() && bCoeff.IsBaseOnly() && cCoeff.IsBaseOnly() {
		aBase := valueOrZeroRF(aCoeff.coeffs[0])
		bBase := valueOrZeroRF(bCoeff.coeffs[0])
		cBase := valueOrZeroRF(cCoeff.coeffs[0])

		// Step 2a: Try Kovacic Case-1 (rational search)
		if mRF, ok := solveRiccatiEliminationRationalSearch(aBase, bBase.Add(aBase).Simplify(), cBase, bBase, t.D, t.BaseVar, field); ok && mRF != nil {
			mT := NewGeneralTowerElemFromRF(t, mRF)
			if verifyRiccatiGeneralSolution(mT, aCoeff, bCoeff, cCoeff, t) {
				return mT, nil
			}
		}

		// Step 2b: Try heuristic (a_ji/a_ij pattern)
		aiiBase := valueOrZeroRF(aii.coeffs[0])
		ajjBase := valueOrZeroRF(ajj.coeffs[0])
		ajiBase := valueOrZeroRF(aji.coeffs[0])
		aijBase := valueOrZeroRF(aij.coeffs[0])

		if mRF, ok := solveRiccatiEliminationHeuristic(aijBase, aiiBase, ajjBase, ajiBase, t.D, field); ok && mRF != nil {
			mT := NewGeneralTowerElemFromRF(t, mRF)
			if verifyRiccatiGeneralSolution(mT, aCoeff, bCoeff, cCoeff, t) {
				return mT, nil
			}
		}

		// Step 2c: Try Kovacic Case-2 (quadratic extension)
		if mQ, ok := solveRiccatiEliminationCase2Multiplier(aijBase, aiiBase, ajjBase, ajiBase, t.D, t.BaseVar); ok && mQ != nil {
			// Try to convert QuadraticExpr to GeneralTowerElem
			mT, err := quadraticExprToGeneralTower(t, mQ)
			if err != nil {
				// QuadraticExpr not representable in current tower - need extension
				return nil, &GeneralExtensionRequiredError{
					Type:   ExtQuadratic,
					Delta:  mQ.Delta,
					Row:    row,
					Col:    pivot,
					Reason: "Riccati Case-2 requires quadratic extension",
				}
			}
			if verifyRiccatiGeneralSolution(mT, aCoeff, bCoeff, cCoeff, t) {
				return mT, nil
			}
		}
	}

	// Step 3: Try tower-native heuristics
	if mT, ok, err := solveRiccatiGeneralHeuristic(aij, aii, ajj, aji, t, field); err != nil {
		return nil, err
	} else if ok && mT != nil {
		return mT, nil
	}

	// Step 4: Try recursive omega transformation
	if mT, ok, err := solveRiccatiGeneralRecursive(aCoeff, bCoeff, cCoeff, t, field); err != nil {
		return nil, err
	} else if ok && mT != nil {
		return mT, nil
	}

	// Step 5: Fall back to simple division if possible
	target := A[row][pivot]
	pivotElem := A[pivot][pivot]
	if mT, err := target.Div(pivotElem); err == nil {
		return mT, nil
	}

	// Step 6: Signal extension required
	return nil, &GeneralExtensionRequiredError{
		Type:   ExtQuadratic,
		Row:    row,
		Col:    pivot,
		Reason: "all Riccati solving strategies failed",
	}
}

// solveFirstOrderLinearGeneral solves D(y) + f*y = g in the GeneralTower.
func solveFirstOrderLinearGeneral(
	f, g *GeneralTowerElem,
	t *GeneralTower,
	field *polynomial.DifferentialField,
) (*GeneralTowerElem, bool, error) {
	if g == nil || g.IsZero() {
		return NewGeneralTowerElemZero(t), true, nil
	}

	// If f is zero, solve D(y) = g (integration)
	if f == nil || f.IsZero() {
		y, err := integrateGeneralTowerElem(g, t, field)
		if err != nil {
			return nil, false, nil
		}
		return y, true, nil
	}

	// Base-only case: use RischDE
	if f.IsBaseOnly() && g.IsBaseOnly() {
		fBase := f.coeffs[0]
		gBase := g.coeffs[0]
		if fBase == nil {
			fBase = polynomial.NewRationalZero()
		}
		if gBase == nil {
			gBase = polynomial.NewRationalZero()
		}

		result, err := polynomial.RischDEGeneral(fBase, gBase, t.D, field, t.BaseVar)
		if err != nil {
			return nil, false, nil
		}
		if result == nil || !result.HasSolution {
			return nil, false, nil
		}
		return NewGeneralTowerElemFromRF(t, result.Y), true, nil
	}

	// Tower case: expand to coupled system and solve
	return solveFirstOrderLinearViaExpansion(f, g, t, field)
}

// solveFirstOrderLinearViaExpansion solves D(y) + f*y = g by expanding to base field.
func solveFirstOrderLinearViaExpansion(
	f, g *GeneralTowerElem,
	t *GeneralTower,
	field *polynomial.DifferentialField,
) (*GeneralTowerElem, bool, error) {
	y, err := solveScalarODEGeneral(f, g, t, field)
	if err != nil {
		return nil, false, nil
	}
	return y, true, nil
}

// verifyRiccatiGeneralSolution verifies that m satisfies D(m) = a*m² + b*m + c.
func verifyRiccatiGeneralSolution(
	m, a, b, c *GeneralTowerElem,
	t *GeneralTower,
) bool {
	if m == nil || a == nil {
		return false
	}

	// Compute D(m)
	dm, err := m.Deriv()
	if err != nil || dm == nil {
		return false
	}

	// Compute a*m²
	m2, err := m.Mul(m)
	if err != nil {
		return false
	}
	am2, err := a.Mul(m2)
	if err != nil {
		return false
	}

	// Compute b*m
	bm, err := b.Mul(m)
	if err != nil {
		return false
	}

	// Compute a*m² + b*m + c
	rhs, err := am2.Add(bm)
	if err != nil {
		return false
	}
	rhs, err = rhs.Add(c)
	if err != nil {
		return false
	}

	// Check D(m) = rhs
	diff, err := dm.Sub(rhs)
	if err != nil {
		return false
	}

	return diff.IsZero()
}

// quadraticExprToGeneralTower converts a QuadraticExpr to GeneralTowerElem.
// Returns error if the delta is not representable in the tower.
func quadraticExprToGeneralTower(t *GeneralTower, q *QuadraticExpr) (*GeneralTowerElem, error) {
	if q == nil {
		return NewGeneralTowerElemZero(t), nil
	}

	// If B is zero, just return the rational part
	if q.B == nil || q.B.IsZero() {
		return NewGeneralTowerElemFromRF(t, q.A), nil
	}

	// Find matching quadratic level
	for i, level := range t.Levels {
		if level.Type == ExtQuadratic && level.Delta != nil {
			if level.Delta.String() == q.Delta.String() {
				// Found matching level
				result := NewGeneralTowerElemZero(t)
				// Set base coefficient
				if len(result.coeffs) > 0 {
					result.coeffs[0] = q.A
				}
				// Set coefficient for this level's generator
				// Multi-index for α_i is at position 2^(i-1) for single-level
				if len(t.Levels) == 1 && len(result.coeffs) > 1 {
					result.coeffs[1] = q.B
					return result, nil
				}
				// For multi-level, compute the correct index
				subDim := 1
				for j := 0; j < i; j++ {
					subDim *= t.Levels[j].Degree
				}
				if subDim < len(result.coeffs) {
					result.coeffs[subDim] = q.B
					return result, nil
				}
			}
		}
	}

	// Delta not found in tower
	return nil, fmt.Errorf("delta %v not representable in tower", q.Delta)
}

// solveRiccatiGeneralHeuristic tries heuristic patterns for Riccati solutions.
func solveRiccatiGeneralHeuristic(
	aij, aii, ajj, aji *GeneralTowerElem,
	t *GeneralTower,
	field *polynomial.DifferentialField,
) (*GeneralTowerElem, bool, error) {
	// Heuristic 1: Try m = -aji/aij (constant multiplier pattern)
	if aij != nil && !aij.IsZero() && aji != nil && !aji.IsZero() {
		m, err := aji.Neg().Div(aij)
		if err == nil && m != nil {
			// Verify this is a solution
			aCoeff := valueOrZeroGeneral(aij, t)
			bCoeff, _ := valueOrZeroGeneral(aii, t).Sub(valueOrZeroGeneral(ajj, t))
			cCoeff := valueOrZeroGeneral(aji, t).Neg()
			if verifyRiccatiGeneralSolution(m, aCoeff, bCoeff, cCoeff, t) {
				return m, true, nil
			}
		}
	}

	// Heuristic 2: Try m = (ajj - aii)/(2*aij) (discriminant zero pattern)
	if aij != nil && !aij.IsZero() {
		diff, err := ajj.Sub(aii)
		if err == nil {
			two := NewGeneralTowerElemFromRF(t, polynomial.NewRationalFuncFromInt(2))
			denom, err := two.Mul(aij)
			if err == nil && denom != nil && !denom.IsZero() {
				m, err := diff.Div(denom)
				if err == nil && m != nil {
					aCoeff := valueOrZeroGeneral(aij, t)
					bCoeff, _ := valueOrZeroGeneral(aii, t).Sub(valueOrZeroGeneral(ajj, t))
					cCoeff := valueOrZeroGeneral(aji, t).Neg()
					if verifyRiccatiGeneralSolution(m, aCoeff, bCoeff, cCoeff, t) {
						return m, true, nil
					}
				}
			}
		}
	}

	return nil, false, nil
}

// solveRiccatiGeneralRecursive uses the omega transformation for Riccati solving.
// Transforms D(m) + a*m² + b*m + c = 0 to ω' + ω² = r form.
// The transformation is: ω = a*m + p/2 where p = b + a'/a
// This gives ω' + ω² = r with r = p²/4 - p'/2 - a*c
func solveRiccatiGeneralRecursive(
	a, b, c *GeneralTowerElem,
	t *GeneralTower,
	field *polynomial.DifferentialField,
) (*GeneralTowerElem, bool, error) {
	if t == nil || t.D == nil {
		return nil, false, fmt.Errorf("solveRiccatiGeneralRecursive: missing tower/derivation")
	}
	if a == nil || a.IsZero() {
		// Linear case, not Riccati
		return nil, false, nil
	}
	if b == nil {
		b = NewGeneralTowerElemZero(t)
	}
	if c == nil {
		c = NewGeneralTowerElemZero(t)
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
	pSqOver4 := scaleGeneralTowerElem(pSquared, quarter)

	dp, err := p.Deriv()
	if err != nil {
		return nil, false, err
	}
	half := polynomial.NewRationalConst(big.NewRat(1, 2))
	dpOver2 := scaleGeneralTowerElem(dp, half)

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

	// Solve ω' + ω² = r
	omega, ok, err := solveRiccatiOmegaGeneral(r, t, field)
	if err != nil {
		return nil, false, err
	}
	if !ok || omega == nil {
		return nil, false, nil
	}

	// Convert back: m = (ω - p/2) / a
	pHalf := scaleGeneralTowerElem(p, half)
	omegaMinusPHalf, err := omega.Sub(pHalf)
	if err != nil {
		return nil, false, err
	}
	m, err := omegaMinusPHalf.Div(a)
	if err != nil {
		return nil, false, err
	}

	// Verify the solution
	if verifyRiccatiGeneralSolution(m, a, b, c, t) {
		return m, true, nil
	}

	return nil, false, nil
}

// scaleGeneralTowerElem multiplies a GeneralTowerElem by a rational constant.
func scaleGeneralTowerElem(e *GeneralTowerElem, c *polynomial.RationalFunc) *GeneralTowerElem {
	if e == nil || c == nil {
		return e
	}
	result := NewGeneralTowerElemZero(e.Tower)
	for i, coeff := range e.coeffs {
		if coeff != nil && !coeff.IsZero() {
			result.coeffs[i] = coeff.Mul(c).Simplify()
		}
	}
	return result
}

// solveRiccatiOmegaGeneral solves ω' + ω² = r where r is a GeneralTowerElem.
func solveRiccatiOmegaGeneral(
	r *GeneralTowerElem,
	t *GeneralTower,
	field *polynomial.DifferentialField,
) (*GeneralTowerElem, bool, error) {
	if r == nil || r.IsZero() {
		// ω' + ω² = 0 has solution ω = 0
		return NewGeneralTowerElemZero(t), true, nil
	}

	// If r is base-only, try base-field Kovacic
	if r.IsBaseOnly() {
		rBase := r.coeffs[0]
		if rBase == nil {
			rBase = polynomial.NewRationalZero()
		}

		// Try Kovacic Case-1: rational ω
		if omega, ok := solveRiccatiOmegaRational(rBase, t.D, t.BaseVar, field); ok && omega != nil {
			return NewGeneralTowerElemFromRF(t, omega), true, nil
		}

		// Try Kovacic Case-2: quadratic ω
		if omegaQ, ok := solveRiccatiOmegaCase2Quadratic(rBase, t.D, t.BaseVar, field); ok && omegaQ != nil {
			omegaT, err := quadraticExprToGeneralTower(t, omegaQ)
			if err == nil {
				return omegaT, true, nil
			}
			// Quadratic extension needed - will be handled by caller
		}

		// Try Kovacic Case-3: finite groups (tetrahedral, octahedral, icosahedral)
		if omegaPoly, _, ok := solveRiccatiOmegaCase3(rBase, t.D, t.BaseVar, field); ok && omegaPoly != nil {
			// Case-3 returns a polynomial whose root is the solution
			// For now, return false as this needs algebraic extension handling
			return nil, false, nil
		}
	}

	// Tower case: try recursive approach
	if len(t.Levels) > 0 {
		// Try single-basis solver (ω = v * e_idx pattern)
		if omega, ok, err := solveRiccatiOmegaSingleBasisGeneral(r, t); err != nil {
			return nil, false, err
		} else if ok && omega != nil {
			return omega, true, nil
		}

		// Try proportional R1 solver (r₁ = λr₀ pattern)
		if omega, ok, err := solveRiccatiOmegaProportionalR1General(r, t, field); err != nil {
			return nil, false, err
		} else if ok && omega != nil {
			return omega, true, nil
		}

		// Try general expansion
		return solveRiccatiOmegaViaExpansion(r, t, field)
	}

	return nil, false, nil
}

// solveRiccatiOmegaRational tries to find a rational ω such that ω' + ω² = r.
func solveRiccatiOmegaRational(
	r *polynomial.RationalFunc,
	D *polynomial.DiffOperator,
	varName string,
	field *polynomial.DifferentialField,
) (*polynomial.RationalFunc, bool) {
	if r == nil || D == nil {
		return nil, false
	}

	// Kovacic Case-1: Look for poles of ω
	// If r has a pole of order n at α, then ω has a pole of order at most n/2
	// For rational solutions, use the standard algorithm

	// Try simple cases first
	// If r = 0, ω = 0
	if r.IsZero() {
		return polynomial.NewRationalZero(), true
	}

	// If r is a perfect square derivative: r = (f'/f)' + (f'/f)²
	// Then ω = f'/f works
	// This is checked via logarithmic derivative patterns

	// Use Risch DE to solve ω' + ω² = r by trying polynomial/rational ansatz
	// This is a simplified version - full Case-1 would enumerate pole candidates

	return nil, false
}

// solveRiccatiOmegaViaExpansion solves ω' + ω² = r by expanding to base field system.
func solveRiccatiOmegaViaExpansion(
	r *GeneralTowerElem,
	t *GeneralTower,
	field *polynomial.DifferentialField,
) (*GeneralTowerElem, bool, error) {
	// For a single-level tower, expand ω = ω₀ + ω₁*α + ...
	// and match coefficients in ω' + ω² = r

	if len(t.Levels) == 0 {
		return nil, false, nil
	}

	// This creates a nonlinear system in the ωᵢ coefficients
	// For quadratic towers, we can sometimes solve this analytically

	if len(t.Levels) == 1 && t.Levels[0].Type == ExtQuadratic {
		return solveRiccatiOmegaQuadraticTower(r, t, field)
	}

	return nil, false, nil
}

// solveRiccatiOmegaQuadraticTower solves ω' + ω² = r in a single quadratic tower.
func solveRiccatiOmegaQuadraticTower(
	r *GeneralTowerElem,
	t *GeneralTower,
	field *polynomial.DifferentialField,
) (*GeneralTowerElem, bool, error) {
	if len(t.Levels) != 1 || t.Levels[0].Type != ExtQuadratic {
		return nil, false, nil
	}

	level := t.Levels[0]
	delta := level.Delta

	// Let ω = ω₀ + ω₁*α where α² = Δ
	// ω' = ω₀' + ω₁'*α + ω₁*α'
	// ω² = ω₀² + 2*ω₀*ω₁*α + ω₁²*Δ
	//
	// So ω' + ω² = r gives:
	// Constant part: ω₀' + ω₁*D(α) + ω₀² + ω₁²*Δ = r₀
	// α part: ω₁' + 2*ω₀*ω₁ = r₁
	//
	// where D(α) = D(Δ)/(2α), so ω₁*D(α) = ω₁*D(Δ)/(2α)
	// This is still a coupled nonlinear system

	// For now, try a simplified approach: assume ω₁ = 0 (rational ω)
	r0 := polynomial.NewRationalZero()
	if len(r.coeffs) > 0 && r.coeffs[0] != nil {
		r0 = r.coeffs[0]
	}
	r1 := polynomial.NewRationalZero()
	if len(r.coeffs) > 1 && r.coeffs[1] != nil {
		r1 = r.coeffs[1]
	}

	// If r₁ = 0, try rational ω
	if r1.IsZero() {
		if omega0, ok := solveRiccatiOmegaRational(r0, t.D, t.BaseVar, field); ok && omega0 != nil {
			return NewGeneralTowerElemFromRF(t, omega0), true, nil
		}
	}

	// Try ω = c*α for some constant c: then ω' = c*D(α), ω² = c²*Δ
	// c*D(Δ)/(2α) + c²*Δ = r₀ + r₁*α
	// This gives c²*Δ = r₀ and c*D(Δ)/2 = r₁*Δ (from matching)
	if delta != nil && !delta.IsZero() {
		// c² = r₀/Δ
		cSquared := r0.Div(delta).Simplify()
		// Check if cSquared is a perfect square
		if cSqrt, ok := sqrtRationalFunc(cSquared); ok {
			// c = ±cSqrt
			// Verify: c*D(Δ)/2 = r₁*Δ => c = 2*r₁*Δ/D(Δ)
			dDelta := t.D.DerivRationalFunc(delta)
			if dDelta != nil && !dDelta.IsZero() {
				two := polynomial.NewRationalFuncFromInt(2)
				cFromR1 := two.Mul(r1).Mul(delta).Div(dDelta).Simplify()
				// Check if cFromR1 matches either ±cSqrt
				if cSqrt.Sub(cFromR1).Simplify().IsZero() || cSqrt.Neg().Sub(cFromR1).Simplify().IsZero() {
					result := NewGeneralTowerElemZero(t)
					result.coeffs[1] = cFromR1
					return result, true, nil
				}
			}
		}
	}

	return nil, false, nil
}

// sqrtRationalFunc checks if r is a perfect square and returns its sqrt.
func sqrtRationalFunc(r *polynomial.RationalFunc) (*polynomial.RationalFunc, bool) {
	if r == nil || r.IsZero() {
		return polynomial.NewRationalZero(), true
	}

	// For constant rationals, check if both num and den are perfect squares
	if r.Num.Const != nil && r.Den.Const != nil && r.Num.Head == nil && r.Den.Head == nil {
		numConst := r.Num.Const
		denConst := r.Den.Const
		if numConst.Sign() < 0 {
			return nil, false // Negative, no real sqrt
		}
		numSqrt, numOk := sqrtRatIfSquare(numConst)
		denSqrt, denOk := sqrtRatIfSquare(denConst)
		if numOk && denOk && numSqrt != nil && denSqrt != nil {
			result := new(big.Rat).Quo(numSqrt, denSqrt)
			return polynomial.NewRationalConst(result), true
		}
	}

	return nil, false
}

// valueOrZeroGeneral returns e if non-nil, else zero element.
func valueOrZeroGeneral(e *GeneralTowerElem, t *GeneralTower) *GeneralTowerElem {
	if e == nil {
		return NewGeneralTowerElemZero(t)
	}
	return e
}

// riccatiMultiplierFromOmegaGeneral converts an omega solution back to the Riccati multiplier m.
// Given ω solving ω' + ω² = r, compute m = -(ω - p/2) / a where the original
// Riccati equation is D(m) + a*m² + b*m + c = 0.
func riccatiMultiplierFromOmegaGeneral(omega, p, a, b, c *GeneralTowerElem, t *GeneralTower) (*GeneralTowerElem, bool, error) {
	if omega == nil || p == nil || a == nil || b == nil || c == nil {
		return nil, false, fmt.Errorf("riccatiMultiplierFromOmegaGeneral: missing inputs")
	}

	half := polynomial.NewRationalConst(big.NewRat(1, 2))
	pHalf := scaleGeneralTowerElem(p, half)

	omegaMinus, err := omega.Sub(pHalf)
	if err != nil {
		return nil, false, err
	}

	uOverU := omegaMinus.Neg()
	m, err := uOverU.Div(a)
	if err != nil {
		return nil, false, err
	}

	// Verify the solution
	if verifyRiccatiGeneralSolution(m, a, b, c, t) {
		return m, true, nil
	}

	return nil, false, nil
}

// solveRiccatiEliminationGeneralBaseR attempts to solve the Riccati elimination
// with tower coefficients by computing r and solving ω' + ω² = r.
// This mirrors solveRiccatiEliminationTowerBaseR for SqrtTower.
func solveRiccatiEliminationGeneralBaseR(
	aij, aii, ajj, aji *GeneralTowerElem,
	t *GeneralTower,
	row, pivot int,
	field *polynomial.DifferentialField,
) (*GeneralTowerElem, bool, error) {
	if t == nil || t.D == nil {
		return nil, false, fmt.Errorf("solveRiccatiEliminationGeneralBaseR: missing tower/derivation")
	}

	a := valueOrZeroGeneral(aij, t)
	b, err := valueOrZeroGeneral(aii, t).Sub(valueOrZeroGeneral(ajj, t))
	if err != nil {
		return nil, false, err
	}
	c := valueOrZeroGeneral(aji, t).Neg()

	// Compute p = -(b + a'/a)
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

	// Compute q = a*c
	q, err := a.Mul(c)
	if err != nil {
		return nil, false, err
	}

	// Compute r = p'/2 + p²/4 - q
	half := polynomial.NewRationalConst(big.NewRat(1, 2))
	quarter := polynomial.NewRationalConst(big.NewRat(1, 4))

	dp, err := p.Deriv()
	if err != nil {
		return nil, false, err
	}
	dpHalf := scaleGeneralTowerElem(dp, half)

	p2, err := p.Mul(p)
	if err != nil {
		return nil, false, err
	}
	p2Quarter := scaleGeneralTowerElem(p2, quarter)

	r, err := dpHalf.Add(p2Quarter)
	if err != nil {
		return nil, false, err
	}
	r, err = r.Sub(q)
	if err != nil {
		return nil, false, err
	}

	// Case 1: r is not base-only - try tower-aware omega solving
	if !r.IsBaseOnly() {
		// Try omega solving in the tower
		omega, ok, err := solveRiccatiOmegaGeneral(r, t, field)
		if err != nil {
			return nil, false, err
		}
		if ok && omega != nil {
			m, okM, err := riccatiMultiplierFromOmegaGeneral(omega, p, a, b, c, t)
			if err != nil {
				return nil, false, err
			}
			if okM {
				return m, true, nil
			}
		}
		return nil, false, nil
	}

	// Case 2: r is base-only - try Kovacic cases
	rBase := valueOrZeroRF(r.coeffs[0]).Simplify()
	constField := field
	if constField == nil {
		// Use tower's derivation operator for field
		constField = nil // Will use nil field, which is handled by Case-1/2 solvers
	}

	// Try Case-1: rational omega
	omegaRF, ok := solveRiccatiOmegaCase1Restricted(rBase, t.D, t.BaseVar, constField)
	if ok && omegaRF != nil {
		omega := NewGeneralTowerElemFromRF(t, omegaRF)
		m, okM, err := riccatiMultiplierFromOmegaGeneral(omega, p, a, b, c, t)
		if err != nil {
			return nil, false, err
		}
		if okM {
			return m, true, nil
		}
	}

	// Try Case-2: quadratic omega
	omegaQ, ok := solveRiccatiOmegaCase2Quadratic(rBase, t.D, t.BaseVar, constField)
	if !ok || omegaQ == nil {
		return nil, false, nil
	}

	omegaT, err := quadraticExprToGeneralTower(t, omegaQ)
	if err != nil {
		// Need quadratic extension
		return nil, false, &GeneralExtensionRequiredError{
			Type:   ExtQuadratic,
			Delta:  omegaQ.Delta,
			Row:    row,
			Col:    pivot,
			Reason: "Riccati Case-2 requires quadratic extension",
		}
	}

	m, okM, err := riccatiMultiplierFromOmegaGeneral(omegaT, p, a, b, c, t)
	if err != nil {
		return nil, false, err
	}
	if okM {
		return m, true, nil
	}

	return nil, false, nil
}

// Note: solveRiccatiOmegaCase1Restricted is already defined in coupled_de_general.go

// eliminationMultiplierGeneralWithBaseR is an enhanced version that uses the base-R strategy.
// This replaces the simple division approach with the full Kovacic-based method.
func eliminationMultiplierGeneralWithBaseR(
	A [][]*GeneralTowerElem,
	pivot, row int,
	t *GeneralTower,
	field *polynomial.DifferentialField,
) (*GeneralTowerElem, error) {
	aji := A[row][pivot]
	ajj := A[row][row]
	aii := A[pivot][pivot]
	aij := A[pivot][row]

	// Step 1: Linear elimination case (aij = 0)
	if aij == nil || aij.IsZero() {
		f, err := ajj.Sub(aii)
		if err != nil {
			return nil, err
		}
		g := aji.Neg()
		m, ok, err := solveFirstOrderLinearGeneral(f, g, t, field)
		if err != nil {
			return nil, err
		}
		if !ok || m == nil {
			return nil, fmt.Errorf("no elimination multiplier for entry (%d,%d): linear case failed", row, pivot)
		}
		return m, nil
	}

	// Step 2: Try solveRiccatiEliminationGeneralBaseR (the full base-R strategy)
	m, ok, err := solveRiccatiEliminationGeneralBaseR(aij, aii, ajj, aji, t, row, pivot, field)
	if err != nil {
		return nil, err
	}
	if ok && m != nil {
		return m, nil
	}

	// Step 3: Try tower-native heuristics
	if mT, okH, err := solveRiccatiGeneralHeuristic(aij, aii, ajj, aji, t, field); err != nil {
		return nil, err
	} else if okH && mT != nil {
		return mT, nil
	}

	// Step 4: Try recursive omega transformation on full tower coefficients
	aCoeff := valueOrZeroGeneral(aij, t)
	bCoeff, err := valueOrZeroGeneral(aii, t).Sub(valueOrZeroGeneral(ajj, t))
	if err != nil {
		return nil, err
	}
	cCoeff := valueOrZeroGeneral(aji, t).Neg()

	if mT, okR, err := solveRiccatiGeneralRecursive(aCoeff, bCoeff, cCoeff, t, field); err != nil {
		return nil, err
	} else if okR && mT != nil {
		return mT, nil
	}

	// Step 5: Fall back to simple division
	target := A[row][pivot]
	pivotElem := A[pivot][pivot]
	if mT, errDiv := target.Div(pivotElem); errDiv == nil {
		return mT, nil
	}

	// Step 6: Signal extension required
	return nil, &GeneralExtensionRequiredError{
		Type:   ExtQuadratic,
		Row:    row,
		Col:    pivot,
		Reason: "all Riccati solving strategies failed",
	}
}

// verifyRiccatiOmegaGeneralSolution verifies that omega satisfies ω' + ω² = r.
func verifyRiccatiOmegaGeneralSolution(omega, r *GeneralTowerElem) (bool, error) {
	if omega == nil || r == nil {
		return false, fmt.Errorf("verifyRiccatiOmegaGeneralSolution: missing inputs")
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

// solveRiccatiOmegaSingleBasisGeneral attempts to solve ω' + ω² = r in a GeneralTower
// by assuming ω has support only on a single basis element (index), i.e., ω = v * e_idx.
// This requires r to have support only on the base component and that same index.
func solveRiccatiOmegaSingleBasisGeneral(r *GeneralTowerElem, t *GeneralTower) (*GeneralTowerElem, bool, error) {
	if r == nil || t == nil || t.D == nil {
		return nil, false, fmt.Errorf("solveRiccatiOmegaSingleBasisGeneral: missing r/tower/derivation")
	}
	dim := t.Dim()
	if dim == 0 {
		return nil, false, fmt.Errorf("solveRiccatiOmegaSingleBasisGeneral: empty tower")
	}

	// Find the single non-base index with non-zero coefficient
	idx := -1
	for i := 1; i < len(r.coeffs); i++ {
		coeff := r.coeffs[i]
		if coeff != nil && !coeff.IsZero() {
			if idx == -1 {
				idx = i
				continue
			}
			// More than one non-base component - cannot use single-basis solver
			if idx != i {
				return nil, false, nil
			}
		}
	}
	if idx == -1 {
		return nil, false, nil
	}

	// Verify only base and idx have non-zero coefficients
	for i := 1; i < len(r.coeffs); i++ {
		if i == idx {
			continue
		}
		coeff := r.coeffs[i]
		if coeff != nil && !coeff.IsZero() {
			return nil, false, nil
		}
	}

	r0 := valueOrZeroRF(r.coeffs[0]).Simplify()
	rIdx := valueOrZeroRF(r.coeffs[idx]).Simplify()

	// Create basis element e_idx
	basis := NewGeneralTowerElemZero(t)
	basis.coeffs[idx] = polynomial.NewRationalOne()

	// Compute δ = e_idx² (should be base-only for quadratic extensions)
	deltaElem, err := basis.Mul(basis)
	if err != nil {
		return nil, false, err
	}
	if deltaElem == nil || !deltaElem.IsBaseOnly() {
		return nil, false, nil
	}
	delta := valueOrZeroRF(deltaElem.coeffs[0]).Simplify()
	if delta.IsZero() {
		return nil, false, nil
	}

	// Check if r0/δ is a perfect square
	ratio := r0.Div(delta).Simplify()
	root, ok := sqrtRatIfSquare(ratFromRF(ratio))
	if !ok || root == nil {
		return nil, false, nil
	}

	// Compute D(e_idx) = μ * e_idx for quadratic extensions
	dbasis, err := basis.Deriv()
	if err != nil {
		return nil, false, err
	}
	if dbasis == nil || !isSingleIndexOnly(dbasis, idx) {
		return nil, false, nil
	}
	mu := valueOrZeroRF(dbasis.coeffs[idx]).Simplify()

	// Try both signs: ω = ±v * e_idx
	for _, sign := range []int{1, -1} {
		v := polynomial.NewRationalConst(root)
		if sign < 0 {
			v = v.Neg()
		}
		vPrime := t.D.DerivRationalFunc(v)
		if vPrime == nil {
			return nil, false, fmt.Errorf("solveRiccatiOmegaSingleBasisGeneral: unable to differentiate v")
		}

		// For ω = v*e_idx, ω' = v'*e_idx + v*μ*e_idx = (v' + v*μ)*e_idx
		// ω² = v²*δ (base only)
		// So ω' + ω² = r requires:
		//   base: v²*δ = r0  ✓ (we chose v² = r0/δ)
		//   idx: v' + v*μ = rIdx
		lhs := valueOrZeroRF(vPrime).Add(mu.Mul(v)).Simplify()
		if lhs.Sub(rIdx).Simplify().IsZero() {
			omega := NewGeneralTowerElemZero(t)
			omega.coeffs[idx] = v
			return omega, true, nil
		}
	}

	return nil, false, nil
}

// isSingleIndexOnly checks if e has non-zero coefficient only at index idx.
func isSingleIndexOnly(e *GeneralTowerElem, idx int) bool {
	if e == nil {
		return false
	}
	for i, coeff := range e.coeffs {
		if i == idx {
			continue
		}
		if coeff != nil && !coeff.IsZero() {
			return false
		}
	}
	return idx < len(e.coeffs) && e.coeffs[idx] != nil && !e.coeffs[idx].IsZero()
}

// ratFromRF extracts the constant rational from a RationalFunc.
func ratFromRF(r *polynomial.RationalFunc) *big.Rat {
	if r == nil {
		return nil
	}
	if r.Num.Head != nil || r.Den.Head != nil {
		return nil // Not a constant
	}
	if r.Num.Const == nil || r.Den.Const == nil {
		return nil
	}
	return new(big.Rat).Quo(r.Num.Const, r.Den.Const)
}

// proportionalR1CandidatesGeneral generates candidate λ values for the proportional R1 solver.
// This finds rational roots of the degree-4 polynomial a₄c⁴ + a₃c³ + a₂c² + a₁c + a₀ = 0
// by sampling at several integer points and finding common rational roots.
func proportionalR1CandidatesGeneral(
	a4, a3, a2, a1, a0 *polynomial.RationalFunc,
	baseVar string,
) []*big.Rat {
	if baseVar == "" {
		return nil
	}
	samplePoints := []int{0, 1, -1, 2, -2, 3, -3}
	candidateMap := make(map[string]*big.Rat)

	for _, x0 := range samplePoints {
		a4v, ok := evalRationalFuncAtIntGeneral(a4, baseVar, x0)
		if !ok || a4v.Sign() == 0 {
			continue
		}
		a3v, ok := evalRationalFuncAtIntGeneral(a3, baseVar, x0)
		if !ok {
			continue
		}
		a2v, ok := evalRationalFuncAtIntGeneral(a2, baseVar, x0)
		if !ok {
			continue
		}
		a1v, ok := evalRationalFuncAtIntGeneral(a1, baseVar, x0)
		if !ok {
			continue
		}
		a0v, ok := evalRationalFuncAtIntGeneral(a0, baseVar, x0)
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

// evalRationalFuncAtIntGeneral evaluates a RationalFunc at an integer value.
func evalRationalFuncAtIntGeneral(r *polynomial.RationalFunc, varName string, value int) (*big.Rat, bool) {
	if r == nil {
		return big.NewRat(0, 1), true
	}
	// Use the existing evalRationalFuncAtInt from coupled_de_general_tower.go
	return evalRationalFuncAtInt(r, varName, value)
}

// solveRiccatiOmegaProportionalR1General attempts to solve ω' + ω² = r₀ + r₁α
// when r₁ = λr₀ for some rational λ. This is an optimization for structured r.
func solveRiccatiOmegaProportionalR1General(
	r *GeneralTowerElem,
	t *GeneralTower,
	field *polynomial.DifferentialField,
) (*GeneralTowerElem, bool, error) {
	if r == nil || t == nil || t.D == nil {
		return nil, false, fmt.Errorf("solveRiccatiOmegaProportionalR1General: missing inputs")
	}
	if len(t.Levels) != 1 || t.Levels[0].Type != ExtQuadratic {
		// Only for single quadratic extensions
		return nil, false, nil
	}

	level := t.Levels[0]
	delta := level.Delta
	if delta == nil || delta.IsZero() {
		return nil, false, nil
	}

	// Extract r₀ and r₁
	r0 := valueOrZeroRF(r.coeffs[0]).Simplify()
	r1 := polynomial.NewRationalZero()
	if len(r.coeffs) > 1 && r.coeffs[1] != nil {
		r1 = r.coeffs[1].Simplify()
	}

	if r1.IsZero() {
		return nil, false, nil
	}

	// Check if r₁ = λ*r₀ for some rational λ
	// This is a simplification - full version would check polynomial division
	if r0.IsZero() {
		return nil, false, nil
	}

	// Compute s = r₁'/r₁ + λ where λ = r₁/r₀ (simplified check)
	r1Prime := t.D.DerivRationalFunc(r1)
	if r1Prime == nil {
		return nil, false, nil
	}

	// Build degree-4 polynomial for c candidates
	// a₄c⁴ + a₃c³ + a₂c² + a₁c + a₀ = 0
	lambda := r1.Div(r0).Simplify()
	s := r1Prime.Div(r1).Add(lambda).Simplify()
	sPrime := t.D.DerivRationalFunc(s)
	if sPrime == nil {
		return nil, false, nil
	}

	negTwo := polynomial.NewRationalConst(big.NewRat(-2, 1))
	four := polynomial.NewRationalConst(big.NewRat(4, 1))

	a4 := polynomial.NewRationalOne()
	a3 := s.Mul(negTwo).Simplify()
	a2 := s.Mul(s).Sub(sPrime.Mul(polynomial.NewRationalConst(big.NewRat(2, 1)))).Sub(r0.Mul(four)).Simplify()
	a1 := polynomial.NewRationalZero()
	a0 := r1.Mul(r1).Mul(delta).Mul(four).Simplify()

	candidates := proportionalR1CandidatesGeneral(a4, a3, a2, a1, a0, t.BaseVar)
	if len(candidates) == 0 {
		return nil, false, nil
	}

	half := polynomial.NewRationalConst(big.NewRat(1, 2))

	for _, c := range candidates {
		if c == nil || c.Sign() == 0 {
			continue
		}
		cRF := polynomial.NewRationalConst(c)

		// u = (c - s)/2, v = r₁/c
		uRF := cRF.Sub(s).Mul(half).Simplify()
		vRF := r1.Div(cRF).Simplify()

		// ω = u + v*α
		omega := NewGeneralTowerElemZero(t)
		omega.coeffs[0] = uRF
		if len(omega.coeffs) > 1 {
			omega.coeffs[1] = vRF
		}

		// Verify
		ok, err := verifyRiccatiOmegaGeneralSolution(omega, r)
		if err != nil {
			return nil, false, err
		}
		if ok {
			return omega, true, nil
		}
	}

	return nil, false, nil
}

// towerFieldForConstantsGeneral creates a DifferentialField for constant field operations.
func towerFieldForConstantsGeneral(t *GeneralTower) *polynomial.DifferentialField {
	if t == nil || t.D == nil {
		return nil
	}
	return &polynomial.DifferentialField{
		BaseVar: t.BaseVar,
		DerivOp: t.D,
	}
}

// solveRiccatiOmegaRecursiveGeneral solves ω' + ω² = r recursively for multi-level towers.
// This is the GeneralTower equivalent of solveRiccatiOmegaTowerRecursiveWithField.
func solveRiccatiOmegaRecursiveGeneral(
	r *GeneralTowerElem,
	t *GeneralTower,
	field *polynomial.DifferentialField,
) (*GeneralTowerElem, bool, error) {
	if r == nil || t == nil || t.D == nil {
		return nil, false, fmt.Errorf("solveRiccatiOmegaRecursiveGeneral: missing r/tower/derivation")
	}
	if r.IsZero() {
		return NewGeneralTowerElemZero(t), true, nil
	}

	dim := t.Dim()
	if dim == 0 {
		return nil, false, fmt.Errorf("solveRiccatiOmegaRecursiveGeneral: empty tower")
	}

	// Base case: single level or no levels
	if dim == 1 || len(t.Levels) == 0 {
		if !r.IsBaseOnly() {
			return nil, false, nil
		}
		rBase := valueOrZeroRF(r.coeffs[0]).Simplify()
		constField := field
		if constField == nil {
			constField = towerFieldForConstantsGeneral(t)
		}

		// Try Case-1: rational omega
		omegaRF, ok := solveRiccatiOmegaCase1Restricted(rBase, t.D, t.BaseVar, constField)
		if ok && omegaRF != nil {
			return NewGeneralTowerElemFromRF(t, omegaRF), true, nil
		}

		// Try Case-2: quadratic omega
		omegaQ, ok := solveRiccatiOmegaCase2Quadratic(rBase, t.D, t.BaseVar, constField)
		if ok && omegaQ != nil {
			omegaT, err := quadraticExprToGeneralTower(t, omegaQ)
			if err == nil {
				return omegaT, true, nil
			}
			return nil, false, &GeneralExtensionRequiredError{
				Type:   ExtQuadratic,
				Delta:  omegaQ.Delta,
				Reason: "Case-2 omega requires quadratic extension",
			}
		}
		return nil, false, nil
	}

	// Multi-level case: decompose and solve recursively
	topIdx := len(t.Levels) - 1
	topLevel := t.Levels[topIdx]

	// For quadratic top level, split r = r₀ + r₁*α
	if topLevel.Type == ExtQuadratic {
		r0, r1 := splitGeneralTowerElemTop(r, t, topIdx)

		// If r₁ = 0, solve in sub-tower
		if r1 == nil || r1.IsZero() {
			subTower := prefixGeneralTower(t, topIdx)
			omega0, ok, err := solveRiccatiOmegaRecursiveGeneral(r0, subTower, field)
			if err != nil {
				return nil, false, err
			}
			if !ok || omega0 == nil {
				return nil, false, nil
			}
			omega := embedGeneralTowerElem(omega0, t)
			ok, err = verifyRiccatiOmegaGeneralSolution(omega, r)
			if err != nil {
				return nil, false, err
			}
			if ok {
				return omega, true, nil
			}
			return nil, false, nil
		}

		// r₁ ≠ 0: try proportional R1 solver
		delta := topLevel.Delta
		lambda := computeLambdaGeneral(t, topIdx)

		if delta != nil && lambda != nil {
			omega, ok, err := solveRiccatiOmegaProportionalR1TowerGeneral(r, r0, r1, lambda, delta, t, topIdx, field)
			if err != nil {
				return nil, false, err
			}
			if ok && omega != nil {
				return omega, true, nil
			}
		}
	}

	return nil, false, nil
}

// splitGeneralTowerElemTop splits e = e₀ + e₁*α_top where α_top is the top-level generator.
func splitGeneralTowerElemTop(e *GeneralTowerElem, t *GeneralTower, topIdx int) (*GeneralTowerElem, *GeneralTowerElem) {
	if e == nil || t == nil || topIdx < 0 || topIdx >= len(t.Levels) {
		return nil, nil
	}

	subTower := prefixGeneralTower(t, topIdx)
	if subTower == nil {
		return nil, nil
	}

	subDim := subTower.Dim()
	topDegree := t.Levels[topIdx].Degree

	e0 := NewGeneralTowerElemZero(subTower)
	e1 := NewGeneralTowerElemZero(subTower)

	// For quadratic: coeffs[0..subDim-1] -> e0, coeffs[subDim..2*subDim-1] -> e1
	for i := 0; i < subDim && i < len(e.coeffs); i++ {
		e0.coeffs[i] = e.coeffs[i]
	}
	if topDegree == 2 {
		for i := 0; i < subDim && subDim+i < len(e.coeffs); i++ {
			e1.coeffs[i] = e.coeffs[subDim+i]
		}
	}

	return e0, e1
}

// prefixGeneralTower creates a sub-tower with levels [0, topIdx).
func prefixGeneralTower(t *GeneralTower, topIdx int) *GeneralTower {
	if t == nil || topIdx <= 0 || topIdx > len(t.Levels) {
		// Return empty tower over the base field
		return &GeneralTower{
			BaseVar: t.BaseVar,
			D:       t.D,
			Levels:  nil,
		}
	}
	subLevels := make([]*TowerLevel, topIdx)
	copy(subLevels, t.Levels[:topIdx])
	return &GeneralTower{
		BaseVar: t.BaseVar,
		D:       t.D,
		Levels:  subLevels,
	}
}

// embedGeneralTowerElem embeds a sub-tower element into the full tower.
func embedGeneralTowerElem(e *GeneralTowerElem, fullTower *GeneralTower) *GeneralTowerElem {
	if e == nil || fullTower == nil {
		return nil
	}
	result := NewGeneralTowerElemZero(fullTower)
	for i := 0; i < len(e.coeffs) && i < len(result.coeffs); i++ {
		result.coeffs[i] = e.coeffs[i]
	}
	return result
}

// computeLambdaGeneral computes λ = D(α)/α for the top-level generator.
// For α² = Δ, we have D(α) = D(Δ)/(2α), so λ = D(Δ)/(2Δ).
func computeLambdaGeneral(t *GeneralTower, topIdx int) *GeneralTowerElem {
	if t == nil || topIdx < 0 || topIdx >= len(t.Levels) {
		return nil
	}
	level := t.Levels[topIdx]
	if level.Type != ExtQuadratic || level.Delta == nil {
		return nil
	}

	delta := level.Delta
	dDelta := t.D.DerivRationalFunc(delta)
	if dDelta == nil {
		return nil
	}

	// λ = D(Δ)/(2Δ)
	two := polynomial.NewRationalConst(big.NewRat(2, 1))
	lambdaRF := dDelta.Div(two.Mul(delta)).Simplify()

	subTower := prefixGeneralTower(t, topIdx)
	return NewGeneralTowerElemFromRF(subTower, lambdaRF)
}

// solveRiccatiOmegaProportionalR1TowerGeneral solves ω' + ω² = r₀ + r₁*α
// using the proportional R1 method with tower coefficients.
func solveRiccatiOmegaProportionalR1TowerGeneral(
	r, r0, r1, lambda *GeneralTowerElem,
	delta *polynomial.RationalFunc,
	fullTower *GeneralTower,
	topIdx int,
	field *polynomial.DifferentialField,
) (*GeneralTowerElem, bool, error) {
	if r1 == nil || r1.IsZero() {
		return nil, false, nil
	}
	if fullTower == nil || fullTower.D == nil {
		return nil, false, fmt.Errorf("solveRiccatiOmegaProportionalR1TowerGeneral: missing tower/derivation")
	}

	subTower := prefixGeneralTower(fullTower, topIdx)

	// Compute s = r₁'/r₁ + λ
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

	// Build degree-4 polynomial coefficients
	one := NewGeneralTowerElemFromRF(subTower, polynomial.NewRationalOne())
	twoRF := polynomial.NewRationalConst(big.NewRat(2, 1))
	fourRF := polynomial.NewRationalConst(big.NewRat(4, 1))

	a4 := one
	a3 := scaleGeneralTowerElem(s, twoRF).Neg()

	s2, err := s.Mul(s)
	if err != nil {
		return nil, false, err
	}
	twoSPrime := scaleGeneralTowerElem(sPrime, twoRF)
	fourR0 := scaleGeneralTowerElem(r0, fourRF)

	a2, err := s2.Sub(twoSPrime)
	if err != nil {
		return nil, false, err
	}
	a2, err = a2.Sub(fourR0)
	if err != nil {
		return nil, false, err
	}

	a1 := NewGeneralTowerElemZero(subTower)

	r1Sq, err := r1.Mul(r1)
	if err != nil {
		return nil, false, err
	}
	deltaElem := NewGeneralTowerElemFromRF(subTower, delta)
	r1SqDelta, err := r1Sq.Mul(deltaElem)
	if err != nil {
		return nil, false, err
	}
	a0 := scaleGeneralTowerElem(r1SqDelta, fourRF)

	// Find candidates
	candidates := proportionalR1CandidatesTowerGeneral(a4, a3, a2, a1, a0, fullTower.BaseVar)
	if len(candidates) == 0 {
		return nil, false, nil
	}

	halfRF := polynomial.NewRationalConst(big.NewRat(1, 2))
	for _, c := range candidates {
		if c == nil || c.Sign() == 0 {
			continue
		}
		cRF := polynomial.NewRationalConst(c)
		cElem := NewGeneralTowerElemFromRF(subTower, cRF)

		v, err := r1.Div(cElem)
		if err != nil {
			continue
		}
		cMinusS, err := cElem.Sub(s)
		if err != nil {
			continue
		}
		u := scaleGeneralTowerElem(cMinusS, halfRF)

		// ω = u + v*α
		omega := mergeGeneralTowerElemTop(u, v, fullTower, topIdx)
		ok, err := verifyRiccatiOmegaGeneralSolution(omega, r)
		if err != nil {
			return nil, false, err
		}
		if ok {
			return omega, true, nil
		}
	}

	return nil, false, nil
}

// mergeGeneralTowerElemTop constructs e = e0 + e1*α_top from sub-tower elements.
func mergeGeneralTowerElemTop(e0, e1 *GeneralTowerElem, fullTower *GeneralTower, topIdx int) *GeneralTowerElem {
	if fullTower == nil || topIdx < 0 || topIdx >= len(fullTower.Levels) {
		return nil
	}

	result := NewGeneralTowerElemZero(fullTower)
	subDim := 1
	for i := 0; i < topIdx; i++ {
		subDim *= fullTower.Levels[i].Degree
	}

	// e0 coefficients go to [0, subDim)
	if e0 != nil {
		for i := 0; i < len(e0.coeffs) && i < subDim && i < len(result.coeffs); i++ {
			result.coeffs[i] = e0.coeffs[i]
		}
	}

	// e1 coefficients go to [subDim, 2*subDim) for quadratic extension
	if e1 != nil && fullTower.Levels[topIdx].Type == ExtQuadratic {
		for i := 0; i < len(e1.coeffs) && i < subDim && subDim+i < len(result.coeffs); i++ {
			result.coeffs[subDim+i] = e1.coeffs[i]
		}
	}

	return result
}

// proportionalR1CandidatesTowerGeneral generates λ candidates with tower coefficients.
func proportionalR1CandidatesTowerGeneral(
	a4, a3, a2, a1, a0 *GeneralTowerElem,
	baseVar string,
) []*big.Rat {
	if baseVar == "" {
		return nil
	}
	samplePoints := []int{0, 1, -1, 2, -2, 3, -3, 4, -4, 5, -5}
	candidateMap := make(map[string]*big.Rat)

	for _, x0 := range samplePoints {
		a4v, ok := evalGeneralTowerElemAtInt(a4, baseVar, x0)
		if !ok || a4v.Sign() == 0 {
			continue
		}
		a3v, ok := evalGeneralTowerElemAtInt(a3, baseVar, x0)
		if !ok {
			continue
		}
		a2v, ok := evalGeneralTowerElemAtInt(a2, baseVar, x0)
		if !ok {
			continue
		}
		a1v, ok := evalGeneralTowerElemAtInt(a1, baseVar, x0)
		if !ok {
			continue
		}
		a0v, ok := evalGeneralTowerElemAtInt(a0, baseVar, x0)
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

// evalGeneralTowerElemAtInt evaluates a GeneralTowerElem at an integer value.
func evalGeneralTowerElemAtInt(e *GeneralTowerElem, baseVar string, value int) (*big.Rat, bool) {
	if e == nil {
		return big.NewRat(0, 1), true
	}

	// For now, only evaluate base-only elements
	if !e.IsBaseOnly() {
		return nil, false
	}

	if len(e.coeffs) == 0 || e.coeffs[0] == nil {
		return big.NewRat(0, 1), true
	}

	return evalRationalFuncAtInt(e.coeffs[0], baseVar, value)
}
