package polynomial

import (
	"fmt"
	"math/big"
)

// CoupledDESystemResult holds the result of solving a coupled DE system.
type CoupledDESystemResult struct {
	Y1          *PolyOverField
	Y2          *PolyOverField
	HasSolution bool
	// Decision is rdeSolved, or rdeDecidedNoSolution with Certificate set: a PROOF that the
	// system has no solution. An undecided system is reported as an error wrapping
	// errCoupledSystemUndecided, never as HasSolution = false (Ferratica-nesgr).
	Decision    rdeDecision
	Certificate *NoSolutionCertificate
}

// CoupledDESystem solves the coupled system (8.1) of Bronstein Ch.8 (p.257) for (y1, y2) in
// k[t] x k[t], t = fieldVar a monomial over k:
//
//	Dy₁ + f₁*y₁ - f₂*y₂ = g₁
//	Dy₂ + f₂*y₁ + f₁*y₂ = g₂
//
// with deg ≤ n. n ≤ 0 means that no bound is known (every historical caller passed 0); the bound
// is then the one of Sect. 6.3 (Bronstein p.258 takes n from Chapter 6). This is the polynomial
// problem (8.4), solved by coupled_de_ch8_poly.go: a solution, a certified "no solution"
// (HasSolution = false, Certificate set), or, when that is not decided, a VERIFIED solution of the
// legacy search below; otherwise an error wrapping errCoupledSystemUndecided.
func CoupledDESystem(f1, f2, g1, g2 *PolyOverField, field *DifferentialField, fieldVar string, n int) (*CoupledDESystemResult, error) {
	if field == nil {
		return nil, fmt.Errorf("CoupledDESystem: DifferentialField must not be nil")
	}
	bound := n
	if n <= 0 {
		bound = -1
	}
	res := coupledSystemPolyCh8(field, fieldVar, f1, f2, g1, g2, bound)
	switch res.Decision {
	case rdeSolved:
		return &CoupledDESystemResult{Y1: res.Q.p1, Y2: res.Q.p2, HasSolution: true, Decision: rdeSolved}, nil
	case rdeDecidedNoSolution:
		return &CoupledDESystemResult{HasSolution: false, Decision: rdeDecidedNoSolution, Certificate: res.Certificate}, nil
	}
	if legacy, err := legacyCoupledDESystemSearch(f1, f2, g1, g2, field, fieldVar, n); err == nil && legacy != nil && legacy.HasSolution &&
		coupledPolyResidualZero(field.DerivOp, normalizePolyOverFieldInput(f1), normalizePolyOverFieldInput(f2),
			normalizePolyOverFieldInput(g1), normalizePolyOverFieldInput(g2), legacy.Y1, legacy.Y2) {
		legacy.Decision = rdeSolved
		return legacy, nil
	}
	return nil, fmt.Errorf("%w: %s", errCoupledSystemUndecided, res.Reason)
}

// legacyCoupledDESystemSearch is the historical CoupledDESystem, kept only as a SEARCH for a
// solution when Chapter 8 is undecided (a coefficient field above the base, a nonlinear
// cancellation). Its "no solution" is not a decision: it invented the bound n = max(deg g)+1
// (Bronstein p.258 takes n from Chapter 6), and its leading-term loop
// (advanceCoupledCancelByLeadingTerm) solves an algebraic 2x2 system where the boxes of pp.260-265
// solve a coupled differential system over k, so it reported "no solution" for planted
// solutions (TestCoupledDESystemPlantedSolutionsNesgr). Callers accept only its verified
// solutions.
func legacyCoupledDESystemSearch(f1, f2, g1, g2 *PolyOverField, field *DifferentialField, fieldVar string, n int) (*CoupledDESystemResult, error) {
	if field == nil {
		return nil, fmt.Errorf("CoupledDESystem: DifferentialField must not be nil")
	}
	D := field.DerivOp
	f1 = normalizePolyOverFieldInput(f1)
	f2 = normalizePolyOverFieldInput(f2)
	g1 = normalizePolyOverFieldInput(g1)
	g2 = normalizePolyOverFieldInput(g2)

	// Special case: if f2 = 0, the system decouples
	if f2.IsZero() {
		decoupled, err := solveDecoupledCoupledDE(f1, g1, g2, field, fieldVar, n)
		if err != nil {
			return nil, err
		}
		if decoupled != nil {
			return decoupled, nil
		}
		// If scalar-specialized solvers cannot decide this decoupled case, fall
		// back to the generic direct solver.
		return coupledDEDirect(f1, f2, g1, g2, field, fieldVar, n)
	}

	// Special case: if g1 = g2 = 0
	if g1.IsZero() && g2.IsZero() {
		return &CoupledDESystemResult{
			Y1:          NewPolyOverFieldZero(),
			Y2:          NewPolyOverFieldZero(),
			HasSolution: true,
		}, nil
	}

	// Get monomial info
	info, err := AnalyzeMonomial(D, fieldVar)
	if err != nil {
		return nil, err
	}

	// If n is 0 or small, but g1 or g2 have positive degree,
	// we need a proper degree bound for this extension.
	if n <= 0 {
		m := g1.Degree()
		if g2.Degree() > m {
			m = g2.Degree()
		}
		if m > 0 {
			n = m + 1
		}
	}

	// Dispatch based on monomial type
	switch info.Type {
	case MonomialTypePrimitive:
		return CoupledDECancelPrim(f1, f2, g1, g2, field, fieldVar, n)
	case MonomialTypeHyperexponential:
		return CoupledDECancelExp(f1, f2, g1, g2, field, fieldVar, n)
	case MonomialTypeHypertangent:
		return CoupledDECancelTan(f1, f2, g1, g2, field, fieldVar, n)
	default:
		// General nonlinear fallback.
		return coupledDEDirect(f1, f2, g1, g2, field, fieldVar, n)
	}
}

func solveDecoupledCoupledDE(f1, g1, g2 *PolyOverField, field *DifferentialField, fieldVar string, n int) (*CoupledDESystemResult, error) {
	if field == nil || field.DerivOp == nil {
		return nil, nil
	}
	D := field.DerivOp

	solveScalar := func(g *PolyOverField) (*PolyOverField, error) {
		if f1.IsZero() {
			q, err := integratePolynomialDE(g, D, fieldVar)
			if err != nil || q == nil {
				return nil, nil
			}
			return q, nil
		}

		if res, err := PolyRischDENoCancelWithField(f1, g, D, fieldVar, n, field); err == nil {
			if res != nil && res.HasSolution && res.Q != nil {
				return res.Q, nil
			}
		}

		one := NewPolyOverFieldConst(rationalOne)
		q, err := SPDESolveWithField(one, f1, g, D, fieldVar, n, field)
		if err != nil || q == nil {
			return nil, nil
		}
		return q, nil
	}

	y1, err := solveScalar(g1)
	if err != nil {
		return nil, err
	}
	if y1 == nil {
		return nil, nil
	}
	y2, err := solveScalar(g2)
	if err != nil {
		return nil, err
	}
	if y2 == nil {
		return nil, nil
	}

	// Guard soundness: accept the scalar-solver answers only if they satisfy both
	// decoupled equations exactly.
	Dy1, err := D.DerivPolyOverField(y1)
	if err != nil {
		return nil, err
	}
	Dy2, err := D.DerivPolyOverField(y2)
	if err != nil {
		return nil, err
	}
	if !Dy1.Add(f1.Mul(y1)).Sub(g1).IsZero() || !Dy2.Add(f1.Mul(y2)).Sub(g2).IsZero() {
		// Let the generic nonlinear fallback try to solve this case.
		return nil, nil
	}

	return &CoupledDESystemResult{
		Y1:          y1,
		Y2:          y2,
		HasSolution: true,
	}, nil
}

func leadingCoefficientsAtDegree(c1, c2 *PolyOverField, m int) (*RationalFunc, *RationalFunc) {
	s1 := rationalZero
	s2 := rationalZero
	if c1.Degree() == m {
		s1 = c1.LeadingCoeff()
	}
	if c2.Degree() == m {
		s2 = c2.LeadingCoeff()
	}
	return s1, s2
}

func advanceCoupledCancelByLeadingTerm(
	D *DiffOperator,
	bDiag, bOff, q1, q2, currentC1, currentC2 *PolyOverField,
	fieldVar string,
	m int,
	diagonal *RationalFunc,
) (*PolyOverField, *PolyOverField, *PolyOverField, *PolyOverField, bool, error) {
	s1, s2 := leadingCoefficientsAtDegree(currentC1, currentC2, m)
	bDiagCoeff := bDiag.LeadingCoeff()
	bOffCoeff := bOff.LeadingCoeff()

	a11 := diagonal.Add(bDiagCoeff)
	a12 := bOffCoeff.Neg()
	a21 := bOffCoeff
	a22 := diagonal.Add(bDiagCoeff)

	det := a11.Mul(a22).Sub(a12.Mul(a21))
	if det.IsZero() {
		return q1, q2, currentC1, currentC2, false, nil
	}

	p1 := a22.Mul(s1).Sub(a12.Mul(s2)).Div(det)
	p2 := a11.Mul(s2).Sub(a21.Mul(s1)).Div(det)

	term1 := NewPolyOverFieldMonomial(fieldVar, p1, m)
	term2 := NewPolyOverFieldMonomial(fieldVar, p2, m)
	q1 = q1.Add(term1)
	q2 = q2.Add(term2)

	Dterm1, err := D.DerivPolyOverField(term1)
	if err != nil {
		return nil, nil, nil, nil, false, err
	}
	Dterm2, err := D.DerivPolyOverField(term2)
	if err != nil {
		return nil, nil, nil, nil, false, err
	}

	currentC1 = currentC1.Sub(Dterm1).Sub(bDiag.Mul(term1)).Add(bOff.Mul(term2))
	currentC2 = currentC2.Sub(Dterm2).Sub(bOff.Mul(term1)).Sub(bDiag.Mul(term2))
	return q1, q2, currentC1, currentC2, true, nil
}

// CoupledDECancelPrim implements the primitive case cancellation algorithm
// from Bronstein page 260.
func CoupledDECancelPrim(b1, b2, c1, c2 *PolyOverField, field *DifferentialField, fieldVar string, n int) (*CoupledDESystemResult, error) {
	D := field.DerivOp
	b1 = normalizePolyOverFieldInput(b1)
	b2 = normalizePolyOverFieldInput(b2)
	c1 = normalizePolyOverFieldInput(c1)
	c2 = normalizePolyOverFieldInput(c2)

	// Special case: b1 = b2 = 0
	if b1.IsZero() && b2.IsZero() {
		// System becomes Dq₁ = c₁, Dq₂ = c₂
		q1, err := integratePolynomialDE(c1, D, fieldVar)
		if err != nil {
			return nil, fmt.Errorf("CoupledDECancelPrim: integrating first equation failed: %w", err)
		}
		q2, err := integratePolynomialDE(c2, D, fieldVar)
		if err != nil {
			return nil, fmt.Errorf("CoupledDECancelPrim: integrating second equation failed: %w", err)
		}
		return &CoupledDESystemResult{
			Y1:          q1,
			Y2:          q2,
			HasSolution: true,
		}, nil
	}

	if c1.IsZero() && c2.IsZero() {
		return &CoupledDESystemResult{
			Y1:          NewPolyOverFieldZero(),
			Y2:          NewPolyOverFieldZero(),
			HasSolution: true,
		}, nil
	}

	q1 := NewPolyOverFieldZero()
	q2 := NewPolyOverFieldZero()
	currentC1 := c1
	currentC2 := c2

	for !currentC1.IsZero() || !currentC2.IsZero() {
		m := currentC1.Degree()
		if currentC2.Degree() > m {
			m = currentC2.Degree()
		}

		if n < m {
			return &CoupledDESystemResult{HasSolution: false}, nil
		}

		// For m = 0, we need to solve the system in the subfield k.
		if m == 0 {
			subTopVar := getSubTopVar(field, fieldVar)
			if subTopVar != "" {
				subResult, err := legacyCoupledDESystemSearch(b1, b2, currentC1, currentC2, field, subTopVar, 0)
				if err == nil && subResult.HasSolution {
					q1 = q1.Add(subResult.Y1)
					q2 = q2.Add(subResult.Y2)
					Dq1, err := D.DerivPolyOverField(subResult.Y1)
					if err != nil {
						return nil, fmt.Errorf("CoupledDECancelPrim: error computing D(subResult.Y1): %w", err)
					}
					Dq2, err := D.DerivPolyOverField(subResult.Y2)
					if err != nil {
						return nil, fmt.Errorf("CoupledDECancelPrim: error computing D(subResult.Y2): %w", err)
					}
					currentC1 = currentC1.Sub(Dq1).Sub(b1.Mul(subResult.Y1)).Add(b2.Mul(subResult.Y2))
					currentC2 = currentC2.Sub(Dq2).Sub(b2.Mul(subResult.Y1)).Sub(b1.Mul(subResult.Y2))
				}
			}
			break
		}

		eta, err := EtaT(D, fieldVar)
		if err != nil {
			return nil, err
		}
		mRat := NewRationalFuncFromInt(m)
		mEta := mRat.Mul(eta)

		var ok bool
		q1, q2, currentC1, currentC2, ok, err = advanceCoupledCancelByLeadingTerm(
			D, b1, b2, q1, q2, currentC1, currentC2, fieldVar, m, mEta,
		)
		if err != nil {
			return nil, err
		}
		if !ok {
			return &CoupledDESystemResult{HasSolution: false}, nil
		}

		n = m - 1
	}

	if !currentC1.IsZero() || !currentC2.IsZero() {
		return &CoupledDESystemResult{HasSolution: false}, nil
	}

	return &CoupledDESystemResult{
		Y1:          q1,
		Y2:          q2,
		HasSolution: true,
	}, nil
}

// CoupledDECancelExp implements the hyperexponential case cancellation algorithm.
func CoupledDECancelExp(b1, b2, c1, c2 *PolyOverField, field *DifferentialField, fieldVar string, n int) (*CoupledDESystemResult, error) {
	D := field.DerivOp
	b1 = normalizePolyOverFieldInput(b1)
	b2 = normalizePolyOverFieldInput(b2)
	c1 = normalizePolyOverFieldInput(c1)
	c2 = normalizePolyOverFieldInput(c2)

	if c1.IsZero() && c2.IsZero() {
		return &CoupledDESystemResult{
			Y1:          NewPolyOverFieldZero(),
			Y2:          NewPolyOverFieldZero(),
			HasSolution: true,
		}, nil
	}

	lambda, err := LambdaT(D, fieldVar)
	if err != nil {
		return nil, err
	}

	q1 := NewPolyOverFieldZero()
	q2 := NewPolyOverFieldZero()
	currentC1 := c1
	currentC2 := c2

	for !currentC1.IsZero() || !currentC2.IsZero() {
		m := currentC1.Degree()
		if currentC2.Degree() > m {
			m = currentC2.Degree()
		}

		if n < m {
			return &CoupledDESystemResult{HasSolution: false}, nil
		}

		if m == 0 {
			subTopVar := getSubTopVar(field, fieldVar)
			if subTopVar != "" {
				subResult, err := legacyCoupledDESystemSearch(b1, b2, currentC1, currentC2, field, subTopVar, 0)
				if err == nil && subResult.HasSolution {
					q1 = q1.Add(subResult.Y1)
					q2 = q2.Add(subResult.Y2)
					Dq1, err := D.DerivPolyOverField(subResult.Y1)
					if err != nil {
						return nil, fmt.Errorf("CoupledDECancelExp: error computing D(subResult.Y1): %w", err)
					}
					Dq2, err := D.DerivPolyOverField(subResult.Y2)
					if err != nil {
						return nil, fmt.Errorf("CoupledDECancelExp: error computing D(subResult.Y2): %w", err)
					}
					currentC1 = currentC1.Sub(Dq1).Sub(b1.Mul(subResult.Y1)).Add(b2.Mul(subResult.Y2))
					currentC2 = currentC2.Sub(Dq2).Sub(b2.Mul(subResult.Y1)).Sub(b1.Mul(subResult.Y2))
				}
			}
			break
		}

		mRat := NewRationalFuncFromInt(m)
		mLambda := mRat.Mul(lambda)
		q1Next, q2Next, c1Next, c2Next, ok, err := advanceCoupledCancelByLeadingTerm(
			D, b1, b2, q1, q2, currentC1, currentC2, fieldVar, m, mLambda,
		)
		if err != nil {
			return nil, err
		}
		if !ok {
			if m == 0 {
				s1, s2 := leadingCoefficientsAtDegree(currentC1, currentC2, m)
				if !s1.IsZero() || !s2.IsZero() {
					return &CoupledDESystemResult{HasSolution: false}, nil
				}
				break
			}
			return &CoupledDESystemResult{HasSolution: false}, nil
		}
		q1 = q1Next
		q2 = q2Next
		currentC1 = c1Next
		currentC2 = c2Next

		n = m - 1
	}

	if !currentC1.IsZero() || !currentC2.IsZero() {
		return &CoupledDESystemResult{HasSolution: false}, nil
	}

	return &CoupledDESystemResult{
		Y1:          q1,
		Y2:          q2,
		HasSolution: true,
	}, nil
}

// CoupledDECancelTan implements the hypertangent case cancellation algorithm.
func CoupledDECancelTan(b0, b2, c1, c2 *PolyOverField, field *DifferentialField, fieldVar string, n int) (*CoupledDESystemResult, error) {
	D := field.DerivOp
	b0 = normalizePolyOverFieldInput(b0)
	b2 = normalizePolyOverFieldInput(b2)
	c1 = normalizePolyOverFieldInput(c1)
	c2 = normalizePolyOverFieldInput(c2)

	if c1.IsZero() && c2.IsZero() {
		return &CoupledDESystemResult{
			Y1:          NewPolyOverFieldZero(),
			Y2:          NewPolyOverFieldZero(),
			HasSolution: true,
		}, nil
	}

	// Hypertangent cancellation uses λ = Dt/(t^2+1), not η = Dt.
	lambda, err := LambdaT(D, fieldVar)
	if err != nil {
		return nil, err
	}

	q1 := NewPolyOverFieldZero()
	q2 := NewPolyOverFieldZero()
	currentC1 := c1
	currentC2 := c2

	for !currentC1.IsZero() || !currentC2.IsZero() {
		m := currentC1.Degree()
		if currentC2.Degree() > m {
			m = currentC2.Degree()
		}

		if n < m {
			return &CoupledDESystemResult{HasSolution: false}, nil
		}

		if m == 0 {
			// Degree-0 (in fieldVar) case: we need (q1,q2) ∈ k (coefficient field),
			// not a polynomial in some lower tower variable.
			//
			// Source: Trager/images/HyperTan/page_185.png, boxed algorithm "IntegrateHypertangentReduced",
			// Step 7: solve the coupled system (Dc, Dd) with coefficients in k, producing c,d ∈ k.
			applySubResult := func(subResult *CoupledDESystemResult) error {
				q1 = q1.Add(subResult.Y1)
				q2 = q2.Add(subResult.Y2)
				Dq1, err := D.DerivPolyOverField(subResult.Y1)
				if err != nil {
					return fmt.Errorf("CoupledDECancelTan: error computing D(subResult.Y1): %w", err)
				}
				Dq2, err := D.DerivPolyOverField(subResult.Y2)
				if err != nil {
					return fmt.Errorf("CoupledDECancelTan: error computing D(subResult.Y2): %w", err)
				}
				currentC1 = currentC1.Sub(Dq1).Sub(b0.Mul(subResult.Y1)).Add(b2.Mul(subResult.Y2))
				currentC2 = currentC2.Sub(Dq2).Sub(b2.Mul(subResult.Y1)).Sub(b0.Mul(subResult.Y2))
				// Normalize the degree-0 remainder using field relations (e.g. y^2=x).
				if currentC1.Head == nil {
					r := currentC1.Const
					if r == nil {
						r = rationalZero
					}
					if IsZeroInField(r, field) {
						currentC1 = NewPolyOverFieldZero()
					}
				}
				if currentC2.Head == nil {
					r := currentC2.Const
					if r == nil {
						r = rationalZero
					}
					if IsZeroInField(r, field) {
						currentC2 = NewPolyOverFieldZero()
					}
				}
				return nil
			}
			isZeroPolyInField := func(p *PolyOverField) bool {
				p = normalizePolyOverFieldInput(p)
				if p.IsZero() {
					return true
				}
				if p.Head != nil {
					return false
				}
				r := p.Const
				if r == nil {
					r = rationalZero
				}
				return IsZeroInField(r, field)
			}
			isValidSubResult := func(subResult *CoupledDESystemResult) bool {
				if subResult == nil || !subResult.HasSolution {
					return false
				}
				Dy1, err1 := D.DerivPolyOverField(subResult.Y1)
				Dy2, err2 := D.DerivPolyOverField(subResult.Y2)
				if err1 != nil || err2 != nil {
					return false
				}
				res1 := Dy1.Add(b0.Mul(subResult.Y1)).Sub(b2.Mul(subResult.Y2)).Sub(currentC1)
				res2 := Dy2.Add(b2.Mul(subResult.Y1)).Add(b0.Mul(subResult.Y2)).Sub(currentC2)
				return isZeroPolyInField(res1) && isZeroPolyInField(res2)
			}
			if subResult, ok := trySolveCoupledSystemInCoefficientField(b0, b2, currentC1, currentC2, field, fieldVar); ok && subResult != nil && subResult.HasSolution {
				if isValidSubResult(subResult) {
					if err := applySubResult(subResult); err != nil {
						return nil, err
					}
				}
			} else {
				// Fallback to recursive subfield solving when the specialized
				// coefficient-field solver does not support the current tower.
				subTopVar := getSubTopVar(field, fieldVar)
				solved := false
				if subTopVar != "" {
					subResult, err := legacyCoupledDESystemSearch(b0, b2, currentC1, currentC2, field, subTopVar, 0)
					if err == nil && isValidSubResult(subResult) {
						if err := applySubResult(subResult); err != nil {
							return nil, err
						}
						solved = true
					}
				}
				if !solved {
					if subResult, ok := trySolveConstantCoupledSystem(b0, b2, currentC1, currentC2); ok && isValidSubResult(subResult) {
						if err := applySubResult(subResult); err != nil {
							return nil, err
						}
					}
				}
			}
			break
		}

		mRat := NewRationalFuncFromInt(m)
		mLambda := mRat.Mul(lambda)
		var ok bool
		q1, q2, currentC1, currentC2, ok, err = advanceCoupledCancelByLeadingTerm(
			D, b0, b2, q1, q2, currentC1, currentC2, fieldVar, m, mLambda,
		)
		if err != nil {
			return nil, err
		}
		if !ok {
			return &CoupledDESystemResult{HasSolution: false}, nil
		}

		n = m - 1
	}

	if currentC1.Head == nil && currentC2.Head == nil {
		r1 := currentC1.Const
		if r1 == nil {
			r1 = rationalZero
		}
		r2 := currentC2.Const
		if r2 == nil {
			r2 = rationalZero
		}
		if !IsZeroInField(r1, field) || !IsZeroInField(r2, field) {
			return &CoupledDESystemResult{HasSolution: false}, nil
		}
	} else if !currentC1.IsZero() || !currentC2.IsZero() {
		return &CoupledDESystemResult{HasSolution: false}, nil
	}

	return &CoupledDESystemResult{
		Y1:          q1,
		Y2:          q2,
		HasSolution: true,
	}, nil
}

// coupledDEDirect implements a fallback iterative matching algorithm.
func coupledDEDirect(f1, f2, g1, g2 *PolyOverField, field *DifferentialField, fieldVar string, n int) (*CoupledDESystemResult, error) {
	D := field.DerivOp
	f1 = normalizePolyOverFieldInput(f1)
	f2 = normalizePolyOverFieldInput(f2)
	g1 = normalizePolyOverFieldInput(g1)
	g2 = normalizePolyOverFieldInput(g2)

	if g1.IsZero() && g2.IsZero() {
		return &CoupledDESystemResult{
			Y1:          NewPolyOverFieldZero(),
			Y2:          NewPolyOverFieldZero(),
			HasSolution: true,
		}, nil
	}

	q1 := NewPolyOverFieldZero()
	q2 := NewPolyOverFieldZero()
	currentG1 := g1
	currentG2 := g2
	subTopVar := getSubTopVar(field, fieldVar)

	for !currentG1.IsZero() || !currentG2.IsZero() {
		m := currentG1.Degree()
		if currentG2.Degree() > m {
			m = currentG2.Degree()
		}

		if n < m {
			return &CoupledDESystemResult{HasSolution: false}, nil
		}

		if m == 0 {
			subTopVar := getSubTopVar(field, fieldVar)
			if subTopVar != "" {
				subResult, err := legacyCoupledDESystemSearch(f1, f2, currentG1, currentG2, field, subTopVar, 0)
				if err == nil && subResult.HasSolution {
					q1 = q1.Add(subResult.Y1)
					q2 = q2.Add(subResult.Y2)
					Dq1, err := D.DerivPolyOverField(subResult.Y1)
					if err != nil {
						return nil, fmt.Errorf("coupledDEDirect: error computing D(subResult.Y1): %w", err)
					}
					Dq2, err := D.DerivPolyOverField(subResult.Y2)
					if err != nil {
						return nil, fmt.Errorf("coupledDEDirect: error computing D(subResult.Y2): %w", err)
					}
					currentG1 = currentG1.Sub(Dq1).Sub(f1.Mul(subResult.Y1)).Add(f2.Mul(subResult.Y2))
					currentG2 = currentG2.Sub(Dq2).Sub(f2.Mul(subResult.Y1)).Sub(f1.Mul(subResult.Y2))
				}
			}
			if !currentG1.IsZero() || !currentG2.IsZero() {
				if constResult, ok := trySolveConstantCoupledSystem(f1, f2, currentG1, currentG2); ok {
					if constResult.HasSolution {
						q1 = q1.Add(constResult.Y1)
						q2 = q2.Add(constResult.Y2)
						Dq1, err := D.DerivPolyOverField(constResult.Y1)
						if err != nil {
							return nil, fmt.Errorf("coupledDEDirect: error computing D(constResult.Y1): %w", err)
						}
						Dq2, err := D.DerivPolyOverField(constResult.Y2)
						if err != nil {
							return nil, fmt.Errorf("coupledDEDirect: error computing D(constResult.Y2): %w", err)
						}
						currentG1 = currentG1.Sub(Dq1).Sub(f1.Mul(constResult.Y1)).Add(f2.Mul(constResult.Y2))
						currentG2 = currentG2.Sub(Dq2).Sub(f2.Mul(constResult.Y1)).Sub(f1.Mul(constResult.Y2))
					}
				}
			}
			break
		}

		var s1, s2 *RationalFunc
		if currentG1.Degree() == m {
			s1 = currentG1.LeadingCoeff()
		} else {
			s1 = rationalZero
		}
		if currentG2.Degree() == m {
			s2 = currentG2.LeadingCoeff()
		} else {
			s2 = rationalZero
		}

		coeffDtm := computeDtmCoeffAtDegree(D, fieldVar, m)
		f1Coeff := f1.LeadingCoeff()
		f2Coeff := f2.LeadingCoeff()

		b0Lead := coeffDtm.Add(f1Coeff)
		b2Lead := f2Coeff

		var p1, p2 *RationalFunc
		solvedLead := false

		// Full leading-coefficient step in the coefficient field:
		// solve (Du, Dv)^T + [[b0,-b2],[b2,b0]](u,v)^T = (s1,s2)^T.
		if subTopVar != "" {
			subField := field.GetSubField()
			if subField != nil && subField.DerivOp != nil {
				A := [][]*RationalFunc{
					{b0Lead, b2Lead.Neg()},
					{b2Lead, b0Lead},
				}
				G := []*RationalFunc{s1, s2}
				if sol, err := solveCoupledRDESystem(A, G, subField.DerivOp, subTopVar, subField); err == nil &&
					len(sol) == 2 && sol[0] != nil && sol[1] != nil {
					p1 = sol[0].Simplify()
					p2 = sol[1].Simplify()
					solvedLead = true
				}
			}
		}

		if !solvedLead {
			// Algebraic fallback: ignores Du/Dv terms but is useful when subfield
			// solving is unavailable. Exact residual checks below guard soundness.
			a11 := b0Lead
			a12 := b2Lead.Neg()
			a21 := b2Lead
			a22 := b0Lead

			det := a11.Mul(a22).Sub(a12.Mul(a21))
			if det.IsZero() {
				return &CoupledDESystemResult{HasSolution: false}, nil
			}
			p1 = a22.Mul(s1).Sub(a12.Mul(s2)).Div(det)
			p2 = a11.Mul(s2).Sub(a21.Mul(s1)).Div(det)
		}

		q1Term := NewPolyOverFieldMonomial(fieldVar, p1, m)
		q2Term := NewPolyOverFieldMonomial(fieldVar, p2, m)
		q1 = q1.Add(q1Term)
		q2 = q2.Add(q2Term)

		Dterm1, err := D.DerivPolyOverField(q1Term)
		if err != nil {
			return nil, fmt.Errorf("coupledDEDirect: error computing D(term1): %w", err)
		}
		Dterm2, err := D.DerivPolyOverField(q2Term)
		if err != nil {
			return nil, fmt.Errorf("coupledDEDirect: error computing D(term2): %w", err)
		}

		currentG1 = currentG1.Sub(Dterm1).Sub(f1.Mul(q1Term)).Add(f2.Mul(q2Term))
		currentG2 = currentG2.Sub(Dterm2).Sub(f2.Mul(q1Term)).Sub(f1.Mul(q2Term))
	}

	if !currentG1.IsZero() || !currentG2.IsZero() {
		return &CoupledDESystemResult{HasSolution: false}, nil
	}

	return &CoupledDESystemResult{
		Y1:          q1,
		Y2:          q2,
		HasSolution: true,
	}, nil
}

func getSubTopVar(field *DifferentialField, fieldVar string) string {
	if field == nil {
		return ""
	}
	level := field.GetLevel(fieldVar)
	if level <= 0 {
		return ""
	}
	// Subfield is the variable at level-1
	if level == 1 {
		return field.BaseVar
	}
	return field.Extensions[level-2].Var
}

func polyOverFieldConstRational(p *PolyOverField) (*RationalFunc, bool) {
	p = normalizePolyOverFieldInput(p)
	if p.IsZero() {
		return rationalZero, true
	}
	if p.Head != nil {
		return nil, false
	}
	if p.Const == nil {
		return rationalZero, true
	}
	if !p.Const.IsConstant() {
		return nil, false
	}
	return p.Const, true
}

// trySolveCoupledSystemInCoefficientField attempts to solve the coupled system when all inputs
// are degree-0 in the hypertangent variable (i.e. unknowns are in the coefficient field k).
//
// Source: Trager/images/HyperTan/page_185.png, boxed algorithm "IntegrateHypertangentReduced", Step 7
// (and eq. (5.20) just above on Trager/images/HyperTan/page_185.png): solve for c,d ∈ k from
// (Dc, Dd)^T + [[0, -2mα],[2mα, 0]](c,d)^T = (a,b)^T.
func trySolveCoupledSystemInCoefficientField(b0, b2, g1, g2 *PolyOverField, field *DifferentialField, fieldVar string) (*CoupledDESystemResult, bool) {
	if field == nil || field.DerivOp == nil {
		return nil, false
	}

	// Only handle degree-0 in the monomial variable: no t-terms.
	// (In our representation, degree-0 means Head == nil.)
	isDeg0 := func(p *PolyOverField) bool {
		p = normalizePolyOverFieldInput(p)
		return p.Head == nil
	}
	if !isDeg0(b0) || !isDeg0(b2) || !isDeg0(g1) || !isDeg0(g2) {
		return nil, false
	}

	// Extract the degree-0 coefficients as RationalFunc elements of k.
	coeff0 := func(p *PolyOverField) *RationalFunc {
		p = normalizePolyOverFieldInput(p)
		if p.IsZero() || p.Const == nil {
			return rationalZero
		}
		return p.Const
	}
	rb0 := coeff0(b0)
	rb2 := coeff0(b2)
	rg1 := coeff0(g1)
	rg2 := coeff0(g2)

	// Solve in the coefficient field (drop the top extension, which is fieldVar in this use).
	subField := field.GetSubField()
	if subField == nil || subField.DerivOp == nil || subField.DerivOp.VarDeriv == nil {
		return nil, false
	}

	// Generic exact path for the decoupled case (b2 = 0):
	//   Dy1 + b0*y1 = g1
	//   Dy2 + b0*y2 = g2
	// This is valid for arbitrary coefficient fields (including algebraic degree > 2).
	if rb2.IsZero() {
		solveScalar := func(rhs *RationalFunc) (*RationalFunc, bool) {
			y, ok, err := RischDEInKRecursiveWithField(rb0, rhs, subField.DerivOp, subField, 0)
			if err != nil || !ok || y == nil {
				return nil, false
			}
			return y, true
		}

		y1RF, ok1 := solveScalar(rg1)
		y2RF, ok2 := solveScalar(rg2)
		if !ok1 || !ok2 {
			return &CoupledDESystemResult{HasSolution: false}, true
		}

		y1 := NewPolyOverFieldConst(y1RF)
		y2 := NewPolyOverFieldConst(y2RF)

		D := field.DerivOp
		Dy1, err1 := D.DerivPolyOverField(y1)
		Dy2, err2 := D.DerivPolyOverField(y2)
		if err1 != nil || err2 != nil {
			return nil, false
		}
		diff1 := Dy1.Add(b0.Mul(y1)).Sub(b2.Mul(y2)).Sub(g1)
		diff2 := Dy2.Add(b2.Mul(y1)).Add(b0.Mul(y2)).Sub(g2)
		if diff1.Head == nil && diff2.Head == nil {
			d1 := diff1.Const
			if d1 == nil {
				d1 = rationalZero
			}
			d2 := diff2.Const
			if d2 == nil {
				d2 = rationalZero
			}
			if !IsZeroInField(d1, field) || !IsZeroInField(d2, field) {
				return nil, false
			}
		} else if !diff1.IsZero() || !diff2.IsZero() {
			return nil, false
		}

		return &CoupledDESystemResult{
			Y1:          y1,
			Y2:          y2,
			HasSolution: true,
		}, true
	}

	// Generic non-decoupled degree-0 path in the coefficient field:
	// solve D(Y) + A·Y = G with
	//   A = [[b0, -b2], [b2, b0]], Y=(y1,y2)^T, G=(g1,g2)^T.
	A := [][]*RationalFunc{
		{rb0, rb2.Neg()},
		{rb2, rb0},
	}
	G := []*RationalFunc{rg1, rg2}
	baseVar := subField.GetTopVariable()
	if baseVar == "" {
		baseVar = findBaseVar(subField.DerivOp)
	}
	if baseVar != "" {
		if sol, err := solveCoupledRDESystem(A, G, subField.DerivOp, baseVar, subField); err == nil && len(sol) == 2 &&
			sol[0] != nil && sol[1] != nil {
			y1 := NewPolyOverFieldConst(sol[0])
			y2 := NewPolyOverFieldConst(sol[1])
			D := field.DerivOp
			Dy1, err1 := D.DerivPolyOverField(y1)
			Dy2, err2 := D.DerivPolyOverField(y2)
			if err1 == nil && err2 == nil {
				diff1 := Dy1.Add(b0.Mul(y1)).Sub(b2.Mul(y2)).Sub(g1)
				diff2 := Dy2.Add(b2.Mul(y1)).Add(b0.Mul(y2)).Sub(g2)
				if diff1.Head == nil && diff2.Head == nil {
					d1 := diff1.Const
					if d1 == nil {
						d1 = rationalZero
					}
					d2 := diff2.Const
					if d2 == nil {
						d2 = rationalZero
					}
					if IsZeroInField(d1, field) && IsZeroInField(d2, field) {
						return &CoupledDESystemResult{
							Y1:          y1,
							Y2:          y2,
							HasSolution: true,
						}, true
					}
				} else if diff1.IsZero() && diff2.IsZero() {
					return &CoupledDESystemResult{
						Y1:          y1,
						Y2:          y2,
						HasSolution: true,
					}, true
				}
			}
		}
	}

	// Algebraic coefficient-field fallback:
	// solve in a finite-dimensional algebraic basis with constant-coefficient x-polynomial ansatz,
	// then verify exactly in the original system.
	//
	// This covers non-decoupled degree-0 equations where the coefficient field is a single
	// algebraic extension k = K(y), deg(minPoly(y)) >= 2.
	if len(subField.Extensions) != 1 || subField.Extensions[0] == nil || subField.Extensions[0].Type != ExtensionAlgebraic {
		return nil, false
	}
	algExt := subField.Extensions[0]
	if algExt.MinimalPoly == nil || algExt.MinimalPoly.Degree() < 2 {
		return nil, false
	}

	yVar := algExt.Var
	xVar := subField.BaseVar
	if xVar == "" || yVar == "" {
		return nil, false
	}

	var y1, y2 *PolyOverField
	ok := false
	if algExt.MinimalPoly.Degree() == 2 {
		y1, y2, ok = solveCoupledSystemQuadraticCoeffFieldByConstPolyAnsatz(
			rb0, rb2, rg1, rg2,
			subField, xVar, yVar, algExt.MinimalPoly,
		)
	}
	if !ok {
		y1, y2, ok = solveCoupledSystemAlgebraicCoeffFieldByConstPolyAnsatz(
			rb0, rb2, rg1, rg2,
			subField, xVar, yVar, algExt.MinimalPoly,
		)
	}
	if !ok {
		return nil, false
	}

	// Verify in the original system (using the full derivation).
	D := field.DerivOp
	Dy1, err1 := D.DerivPolyOverField(y1)
	Dy2, err2 := D.DerivPolyOverField(y2)
	if err1 != nil || err2 != nil {
		return nil, false
	}
	lhs1 := Dy1.Add(b0.Mul(y1)).Sub(b2.Mul(y2))
	lhs2 := Dy2.Add(b2.Mul(y1)).Add(b0.Mul(y2))
	diff1 := lhs1.Sub(g1)
	diff2 := lhs2.Sub(g2)
	// In algebraic coefficient fields, syntactic zero checks are insufficient because
	// coefficients may only reduce to 0 after applying minimal polynomial relations.
	// For the degree-0 case (no fieldVar terms), validate using IsZeroInField on the constants.
	if diff1.Head == nil && diff2.Head == nil {
		d1 := diff1.Const
		if d1 == nil {
			d1 = rationalZero
		}
		d2 := diff2.Const
		if d2 == nil {
			d2 = rationalZero
		}
		if !IsZeroInField(d1, field) || !IsZeroInField(d2, field) {
			return nil, false
		}
	} else {
		if !diff1.IsZero() || !diff2.IsZero() {
			return nil, false
		}
	}

	return &CoupledDESystemResult{
		Y1:          y1,
		Y2:          y2,
		HasSolution: true,
	}, true
}

func polyMVUnivariateCoeffRat(p *PolyMV, varName string, degree int) (*big.Rat, bool) {
	if p == nil || p.IsZero() {
		return big.NewRat(0, 1), true
	}
	if p.Var == "" {
		if degree == 0 {
			if p.Const == nil {
				return big.NewRat(0, 1), true
			}
			return new(big.Rat).Set(p.Const), true
		}
		return big.NewRat(0, 1), true
	}
	if p.Var != varName {
		// Not univariate in varName.
		return nil, false
	}
	if degree == 0 {
		if p.Const == nil {
			return big.NewRat(0, 1), true
		}
		return new(big.Rat).Set(p.Const), true
	}
	for t := p.Head; t != nil; t = t.Next {
		if t.Exp != degree {
			continue
		}
		if t.Coeff == nil || !t.Coeff.IsConstant() || t.Coeff.Const == nil {
			return nil, false
		}
		return new(big.Rat).Set(t.Coeff.Const), true
	}
	return big.NewRat(0, 1), true
}

func rfDenAsPolyMV(r *RationalFunc) *PolyMV {
	if r == nil || r.IsZero() {
		return polyOne
	}
	if r.Den == nil || r.Den.IsZero() {
		return polyOne
	}
	return r.Den
}

func rfNumAsPolyMV(r *RationalFunc) *PolyMV {
	if r == nil || r.IsZero() {
		return polyZero
	}
	if r.Num == nil {
		return polyZero
	}
	return r.Num
}

func polyMVFromVarPow(varName string, exp int) (*PolyMV, error) {
	if exp < 0 {
		return nil, fmt.Errorf("polyMVFromVarPow: negative exponent %d (PolyMV cannot represent 1/%s)", exp, varName)
	}
	if exp == 0 {
		return polyOne, nil
	}
	return NewPolyMVTerm(varName, exp), nil
}

func solveCoupledSystemAlgebraicCoeffFieldByConstPolyAnsatz(
	b0, b2, g1, g2 *RationalFunc,
	subField *DifferentialField,
	xVar, yVar string,
	minPoly *PolyOverField,
) (*PolyOverField, *PolyOverField, bool) {
	if subField == nil || subField.DerivOp == nil || subField.DerivOp.VarDeriv == nil {
		return nil, nil, false
	}
	if xVar == "" || yVar == "" || minPoly == nil || minPoly.Degree() < 2 {
		return nil, nil, false
	}
	D := subField.DerivOp
	d := minPoly.Degree()

	reduceToBasis := func(r *RationalFunc) ([]*RationalFunc, bool) {
		coeffs := make([]*RationalFunc, d)
		for i := 0; i < d; i++ {
			coeffs[i] = rationalZero
		}
		if r == nil || r.IsZero() {
			return coeffs, true
		}

		pof, err := rationalFuncToAlgebraicElementPOF(r, yVar, minPoly)
		if err != nil || pof == nil {
			return nil, false
		}
		pof = normalizePolyOverFieldInput(pof)
		if pof.Const != nil && !pof.Const.IsZero() {
			coeffs[0] = pof.Const
		}
		for t := pof.Head; t != nil; t = t.Next {
			if t.Coeff == nil || t.Coeff.IsZero() {
				continue
			}
			if t.Exp < 0 || t.Exp >= d {
				return nil, false
			}
			coeffs[t.Exp] = coeffs[t.Exp].Add(t.Coeff).Simplify()
		}
		for i := 0; i < d; i++ {
			if coeffs[i] == nil {
				coeffs[i] = rationalZero
			}
			coeffs[i] = coeffs[i].Simplify()
			if rationalFuncDependsOnVar(coeffs[i], yVar) {
				return nil, false
			}
		}
		return coeffs, true
	}

	buildConstraints := func(nVars int, coeffs []*RationalFunc, constTerm *RationalFunc) ([][]*big.Rat, bool) {
		return buildLinearConstraintsFromCoeffs(nVars, coeffs, constTerm, xVar)
	}

	for degX := 0; degX <= 2; degX++ {
		nPerBasis := degX + 1
		nBasis := d * nPerBasis
		nVars := 2 * nBasis // a_{k,i}, b_{k,i}

		basis := make([]*RationalFunc, nBasis)
		dbasis := make([]*RationalFunc, nBasis)
		for k := 0; k < d; k++ {
			for i := 0; i < nPerBasis; i++ {
				idx := k*nPerBasis + i
				xPow, err1 := polyMVFromVarPow(xVar, i)
				yPow, err2 := polyMVFromVarPow(yVar, k)
				if err1 != nil || err2 != nil {
					return nil, nil, false
				}
				mon := xPow.Mul(yPow)
				basis[idx] = NewRationalFunc(mon, polyOne)
				dbasis[idx] = D.DerivRationalFunc(basis[idx]).Simplify()
			}
		}

		addEquationRows := func(eqCoeffs []*RationalFunc, constTerm *RationalFunc, rows *[][]*big.Rat) bool {
			coeffByBasis := make([][]*RationalFunc, nVars)
			for i := 0; i < nVars; i++ {
				dec, ok := reduceToBasis(eqCoeffs[i])
				if !ok {
					return false
				}
				coeffByBasis[i] = dec
			}
			constDec, ok := reduceToBasis(constTerm)
			if !ok {
				return false
			}
			for j := 0; j < d; j++ {
				oneEqCoeffs := make([]*RationalFunc, nVars)
				for i := 0; i < nVars; i++ {
					oneEqCoeffs[i] = coeffByBasis[i][j]
				}
				rs, ok := buildConstraints(nVars, oneEqCoeffs, constDec[j])
				if !ok {
					return false
				}
				*rows = append(*rows, rs...)
			}
			return true
		}

		rows := [][]*big.Rat{}

		// Eq1: D(c) + b0*c - b2*d - g1 = 0
		eq1Coeffs := make([]*RationalFunc, nVars)
		for idx := 0; idx < nBasis; idx++ {
			eq1Coeffs[idx] = dbasis[idx].Add(b0.Mul(basis[idx])).Simplify()
			eq1Coeffs[nBasis+idx] = b2.Mul(basis[idx]).Neg().Simplify()
		}
		if !addEquationRows(eq1Coeffs, g1.Neg().Simplify(), &rows) {
			continue
		}

		// Eq2: D(d) + b2*c + b0*d - g2 = 0
		eq2Coeffs := make([]*RationalFunc, nVars)
		for idx := 0; idx < nBasis; idx++ {
			eq2Coeffs[idx] = b2.Mul(basis[idx]).Simplify()
			eq2Coeffs[nBasis+idx] = dbasis[idx].Add(b0.Mul(basis[idx])).Simplify()
		}
		if !addEquationRows(eq2Coeffs, g2.Neg().Simplify(), &rows) {
			continue
		}

		if len(rows) == 0 {
			continue
		}
		sol, ok := solveRatLinearSystem(rows, nVars)
		if !ok || len(sol) != nVars {
			continue
		}

		cRF := rationalZero
		dRF := rationalZero
		for idx := 0; idx < nBasis; idx++ {
			if sol[idx] != nil && sol[idx].Sign() != 0 {
				cRF = cRF.Add(NewRationalConst(sol[idx]).Mul(basis[idx])).Simplify()
			}
			if sol[nBasis+idx] != nil && sol[nBasis+idx].Sign() != 0 {
				dRF = dRF.Add(NewRationalConst(sol[nBasis+idx]).Mul(basis[idx])).Simplify()
			}
		}

		cPOF, err := rationalFuncToAlgebraicElementPOF(cRF, yVar, minPoly)
		if err != nil {
			continue
		}
		dPOF, err := rationalFuncToAlgebraicElementPOF(dRF, yVar, minPoly)
		if err != nil {
			continue
		}
		cFinal, err := polyOverFieldToRationalFuncMultivariate(cPOF)
		if err != nil {
			continue
		}
		dFinal, err := polyOverFieldToRationalFuncMultivariate(dPOF)
		if err != nil {
			continue
		}

		return NewPolyOverFieldConst(cFinal), NewPolyOverFieldConst(dFinal), true
	}

	return nil, nil, false
}

func solveCoupledSystemQuadraticCoeffFieldByConstPolyAnsatz(
	b0, b2, g1, g2 *RationalFunc,
	subField *DifferentialField,
	xVar, yVar string,
	minPoly *PolyOverField,
) (*PolyOverField, *PolyOverField, bool) {
	if subField == nil || subField.DerivOp == nil || subField.DerivOp.VarDeriv == nil {
		return nil, nil, false
	}
	if xVar == "" || yVar == "" || minPoly == nil || minPoly.Degree() != 2 {
		return nil, nil, false
	}

	D := subField.DerivOp

	// Reduce a RationalFunc in the quadratic algebraic field to coeffs in {1, y}.
	reduceToY := func(r *RationalFunc) (*RationalFunc, *RationalFunc, bool) {
		pof, err := rationalFuncToAlgebraicElementPOF(r, yVar, minPoly)
		if err != nil {
			return nil, nil, false
		}
		c0 := rationalZero
		if pof.Const != nil {
			c0 = pof.Const
		}
		c1 := rationalZero
		if pof.Head != nil {
			for t := pof.Head; t != nil; t = t.Next {
				if t.Exp == 1 {
					c1 = t.Coeff
					break
				}
			}
		}
		// Expect coefficients in Q(x): no y dependence.
		if rationalFuncDependsOnVar(c0, yVar) || rationalFuncDependsOnVar(c1, yVar) {
			return nil, nil, false
		}
		return c0.Simplify(), c1.Simplify(), true
	}

	// Supported quadratic relation: y^2 = Z (no linear term).
	if minPoly.Const == nil || minPoly.Head == nil || minPoly.Head.Exp != 2 {
		return nil, nil, false
	}
	if coeffAtPolyOverField(minPoly, 1) != nil && !coeffAtPolyOverField(minPoly, 1).IsZero() {
		return nil, nil, false
	}
	a2 := minPoly.LeadingCoeff()
	a0 := minPoly.Const
	if a2 == nil || a2.IsZero() || a0 == nil {
		return nil, nil, false
	}
	Z := a0.Neg().Div(a2).Simplify() // y^2 = Z

	// b0 = β (even), b2 = μ*y (odd), Dy = λ*y (odd).
	b0c0, b0c1, ok := reduceToY(b0)
	if !ok || !b0c1.IsZero() {
		return nil, nil, false
	}
	b2c0, b2c1, ok := reduceToY(b2)
	if !ok || !b2c0.IsZero() {
		return nil, nil, false
	}
	dyRF := subField.DerivOp.VarDeriv[yVar]
	if dyRF == nil {
		return nil, nil, false
	}
	dy0, dy1, ok := reduceToY(dyRF)
	if !ok || !dy0.IsZero() {
		return nil, nil, false
	}
	lambda := dy1

	g1c0, g1c1, ok := reduceToY(g1)
	if !ok {
		return nil, nil, false
	}
	g2c0, g2c1, ok := reduceToY(g2)
	if !ok {
		return nil, nil, false
	}

	beta := b0c0
	mu := b2c1

	// Build constraints for equations over Q(x):
	// Even/odd parts of:
	//  Eq1: D(c)+βc - (μy)d = g1
	//  Eq2: D(d)+(μy)c + βd = g2
	// with c=C0+C1 y and d=D0+D1 y, where C0,C1,D0,D1 are polynomials in x with constant coefficients.
	//
	// Using Dy = λ y and y^2 = Z:
	//  Eq1_even: D(C0) + β C0 - μ Z D1 = g1_even
	//  Eq1_odd : D(C1) + (λ+β) C1 - μ D0 = g1_odd
	//  Eq2_even: D(D0) + β D0 + μ Z C1 = g2_even
	//  Eq2_odd : D(D1) + (λ+β) D1 + μ C0 = g2_odd

	for degX := 0; degX <= 2; degX++ {
		c, d, ok := tryQuadraticAnsatzAtDegree(degX, D, beta, mu, lambda, Z,
			g1c0, g1c1, g2c0, g2c1, xVar, yVar, minPoly)
		if ok {
			return c, d, true
		}
	}

	return nil, nil, false
}

func tryQuadraticAnsatzAtDegree(
	degX int, D *DiffOperator,
	beta, mu, lambda, Z, g1c0, g1c1, g2c0, g2c1 *RationalFunc,
	xVar, yVar string, minPoly *PolyOverField,
) (*PolyOverField, *PolyOverField, bool) {
	nPer := degX + 1
	nVars := 4 * nPer

	basisX := make([]*RationalFunc, nPer)
	dbasisX := make([]*RationalFunc, nPer)
	for i := 0; i < nPer; i++ {
		xPow, err := polyMVFromVarPow(xVar, i)
		if err != nil {
			return nil, nil, false
		}
		basisX[i] = NewRationalFunc(xPow, polyOne)
		dbasisX[i] = D.DerivRationalFunc(basisX[i]).Simplify()
	}

	rows := buildQuadraticAnsatzRows(nPer, nVars, basisX, dbasisX,
		beta, mu, lambda, Z, g1c0, g1c1, g2c0, g2c1, xVar)
	if rows == nil {
		return nil, nil, false
	}

	sol, ok := solveRatLinearSystem(rows, nVars)
	if !ok || len(sol) != nVars {
		return nil, nil, false
	}

	return reconstructQuadraticAnsatzSolution(sol, nPer, xVar, yVar, minPoly)
}

func buildQuadraticAnsatzRows(
	nPer, nVars int,
	basisX, dbasisX []*RationalFunc,
	beta, mu, lambda, Z, g1c0, g1c1, g2c0, g2c1 *RationalFunc,
	xVar string,
) [][]*big.Rat {
	newCoeffVec := func() []*RationalFunc {
		out := make([]*RationalFunc, nVars)
		for i := range out {
			out[i] = rationalZero
		}
		return out
	}

	var rows [][]*big.Rat

	// Eq1_even: D(C0) + β C0 - μ Z D1 = g1_even
	coeffs := newCoeffVec()
	for i := 0; i < nPer; i++ {
		coeffs[i] = dbasisX[i].Add(beta.Mul(basisX[i])).Simplify()
		coeffs[3*nPer+i] = mu.Mul(Z).Mul(basisX[i]).Neg().Simplify()
	}
	rs, ok := buildLinearConstraintsFromCoeffs(nVars, coeffs, g1c0.Neg(), xVar)
	if !ok {
		return nil
	}
	rows = append(rows, rs...)

	// Eq1_odd: D(C1) + (λ+β) C1 - μ D0 = g1_odd
	coeffs = newCoeffVec()
	for i := 0; i < nPer; i++ {
		coeffs[nPer+i] = dbasisX[i].Add(lambda.Add(beta).Mul(basisX[i])).Simplify()
		coeffs[2*nPer+i] = mu.Mul(basisX[i]).Neg().Simplify()
	}
	rs, ok = buildLinearConstraintsFromCoeffs(nVars, coeffs, g1c1.Neg(), xVar)
	if !ok {
		return nil
	}
	rows = append(rows, rs...)

	// Eq2_even: D(D0) + β D0 + μ Z C1 = g2_even
	coeffs = newCoeffVec()
	for i := 0; i < nPer; i++ {
		coeffs[2*nPer+i] = dbasisX[i].Add(beta.Mul(basisX[i])).Simplify()
		coeffs[nPer+i] = mu.Mul(Z).Mul(basisX[i]).Simplify()
	}
	rs, ok = buildLinearConstraintsFromCoeffs(nVars, coeffs, g2c0.Neg(), xVar)
	if !ok {
		return nil
	}
	rows = append(rows, rs...)

	// Eq2_odd: D(D1) + (λ+β) D1 + μ C0 = g2_odd
	coeffs = newCoeffVec()
	for i := 0; i < nPer; i++ {
		coeffs[3*nPer+i] = dbasisX[i].Add(lambda.Add(beta).Mul(basisX[i])).Simplify()
		coeffs[i] = mu.Mul(basisX[i]).Simplify()
	}
	rs, ok = buildLinearConstraintsFromCoeffs(nVars, coeffs, g2c1.Neg(), xVar)
	if !ok {
		return nil
	}
	rows = append(rows, rs...)

	if len(rows) == 0 {
		return nil
	}
	return rows
}

func reconstructQuadraticAnsatzSolution(sol []*big.Rat, nPer int, xVar, yVar string, minPoly *PolyOverField) (*PolyOverField, *PolyOverField, bool) {
	buildPolyX := func(offset int) *PolyMV {
		out := polyZero
		for i := 0; i < nPer; i++ {
			coeff := sol[offset+i]
			if coeff == nil || coeff.Sign() == 0 {
				continue
			}
			xPow, err := polyMVFromVarPow(xVar, i)
			if err != nil {
				continue
			}
			out = out.Add(xPow.Mul(NewPolyConst(coeff)))
		}
		return out
	}

	C0 := buildPolyX(0)
	C1 := buildPolyX(nPer)
	D0 := buildPolyX(2 * nPer)
	D1 := buildPolyX(3 * nPer)
	yPoly, yErr := polyMVFromVarPow(yVar, 1)
	if yErr != nil {
		return nil, nil, false
	}
	cRF := NewRationalFunc(C0.Add(C1.Mul(yPoly)), polyOne)
	dRF := NewRationalFunc(D0.Add(D1.Mul(yPoly)), polyOne)

	cPOF, err := rationalFuncToAlgebraicElementPOF(cRF, yVar, minPoly)
	if err != nil {
		return nil, nil, false
	}
	dPOF, err := rationalFuncToAlgebraicElementPOF(dRF, yVar, minPoly)
	if err != nil {
		return nil, nil, false
	}
	cFinal, err := polyOverFieldToRationalFuncMultivariate(cPOF)
	if err != nil {
		return nil, nil, false
	}
	dFinal, err := polyOverFieldToRationalFuncMultivariate(dPOF)
	if err != nil {
		return nil, nil, false
	}
	return NewPolyOverFieldConst(cFinal), NewPolyOverFieldConst(dFinal), true
}

func trySolveConstantCoupledSystem(f1, f2, g1, g2 *PolyOverField) (*CoupledDESystemResult, bool) {
	rf1, ok := polyOverFieldConstRational(f1)
	if !ok {
		return nil, false
	}
	rf2, ok := polyOverFieldConstRational(f2)
	if !ok {
		return nil, false
	}
	rg1, ok := polyOverFieldConstRational(g1)
	if !ok {
		return nil, false
	}
	rg2, ok := polyOverFieldConstRational(g2)
	if !ok {
		return nil, false
	}

	if rf1.IsZero() && rf2.IsZero() {
		if rg1.IsZero() && rg2.IsZero() {
			return &CoupledDESystemResult{
				Y1:          NewPolyOverFieldZero(),
				Y2:          NewPolyOverFieldZero(),
				HasSolution: true,
			}, true
		}
		return &CoupledDESystemResult{HasSolution: false}, true
	}

	det := rf1.Mul(rf1).Add(rf2.Mul(rf2))
	if det.IsZero() {
		return &CoupledDESystemResult{HasSolution: false}, true
	}

	y1 := rf1.Mul(rg1).Add(rf2.Mul(rg2)).Div(det)
	y2 := rf1.Mul(rg2).Sub(rf2.Mul(rg1)).Div(det)
	return &CoupledDESystemResult{
		Y1:          NewPolyOverFieldConst(y1),
		Y2:          NewPolyOverFieldConst(y2),
		HasSolution: true,
	}, true
}

// computeDtmCoeffAtDegree computes the coefficient of t^m in D(t^m).
func computeDtmCoeffAtDegree(D *DiffOperator, fieldVar string, m int) *RationalFunc {
	if m <= 0 {
		return rationalZero
	}

	Dt := D.VarDeriv[fieldVar]
	if Dt == nil || Dt.IsZero() {
		return rationalZero
	}

	mRat := NewRationalFuncFromInt(m)
	coeffT1 := extractPolyCoeffAtDegree(Dt.Num, fieldVar, 1)
	if Dt.Den != nil && !Dt.Den.IsOne() {
		coeffT1Den := extractPolyCoeffAtDegree(Dt.Den, fieldVar, 0)
		if coeffT1Den != nil && !coeffT1Den.IsZero() {
			coeffT1 = coeffT1.Div(coeffT1Den)
		}
	}

	return mRat.Mul(coeffT1)
}

func extractPolyCoeffAtDegree(p *PolyMV, varName string, degree int) *RationalFunc {
	if p == nil || p.IsZero() {
		return rationalZero
	}
	if p.Var == "" {
		if degree == 0 && p.Const != nil {
			return NewRationalConst(p.Const)
		}
		return rationalZero
	}
	if p.Var != varName {
		if degree == 0 {
			return NewRationalFunc(p, polyOne)
		}
		return rationalZero
	}
	for t := p.Head; t != nil; t = t.Next {
		if t.Exp == degree {
			return NewRationalFunc(t.Coeff, polyOne)
		}
	}
	return rationalZero
}

// buildLinearConstraintsFromCoeffs clears denominators from a linear equation
//
//	coeffs[0]*v_0 + coeffs[1]*v_1 + ... = constTerm
//
// and extracts an augmented matrix over Q by matching coefficients of xVar^k.
// Returns (rows, true) on success, or (nil, false) if any denominator is
// zero or a coefficient is not a univariate rational in xVar.
func buildLinearConstraintsFromCoeffs(nVars int, coeffs []*RationalFunc, constTerm *RationalFunc, xVar string) ([][]*big.Rat, bool) {
	denoms := make([]*PolyMV, 0, len(coeffs)+1)
	for _, c := range coeffs {
		denoms = append(denoms, rfDenAsPolyMV(c))
	}
	denoms = append(denoms, rfDenAsPolyMV(constTerm))
	for _, dp := range denoms {
		if dp == nil || dp.IsZero() {
			return nil, false
		}
	}

	scaled := make([]*PolyMV, len(coeffs))
	maxDeg := 0
	for i, c := range coeffs {
		ni := rfNumAsPolyMV(c)
		prodOthers := polyOne
		for j := 0; j < len(coeffs); j++ {
			if j == i {
				continue
			}
			prodOthers = prodOthers.Mul(denoms[j])
		}
		prodOthers = prodOthers.Mul(denoms[len(denoms)-1])
		scaled[i] = ni.Mul(prodOthers)
		if scaled[i] != nil {
			if deg := scaled[i].Degree(); deg > maxDeg {
				maxDeg = deg
			}
		}
	}
	nc := rfNumAsPolyMV(constTerm)
	prodAllCoeffDen := polyOne
	for j := 0; j < len(coeffs); j++ {
		prodAllCoeffDen = prodAllCoeffDen.Mul(denoms[j])
	}
	scaledConst := nc.Mul(prodAllCoeffDen)
	if scaledConst != nil {
		if deg := scaledConst.Degree(); deg > maxDeg {
			maxDeg = deg
		}
	}

	rows := [][]*big.Rat{}
	for k := 0; k <= maxDeg; k++ {
		row := make([]*big.Rat, nVars+1)
		allZero := true
		for i := 0; i < nVars; i++ {
			cr, ok := polyMVUnivariateCoeffRat(scaled[i], xVar, k)
			if !ok {
				return nil, false
			}
			row[i] = cr
			if cr.Sign() != 0 {
				allZero = false
			}
		}
		cc, ok := polyMVUnivariateCoeffRat(scaledConst, xVar, k)
		if !ok {
			return nil, false
		}
		row[nVars] = new(big.Rat).Neg(cc)
		if row[nVars].Sign() != 0 {
			allZero = false
		}
		if !allZero {
			rows = append(rows, row)
		}
	}
	return rows, true
}
