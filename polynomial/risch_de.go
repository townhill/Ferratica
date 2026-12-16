package polynomial

import (
	"errors"
	"fmt"
)

// RischDEResult holds the result of solving a Risch differential equation.
type RischDEResult struct {
	Y           *PolyOverField // Solution y when it is a polynomial in the field variable
	HasSolution bool           // True if a solution was found
	// YRational is the solution as an element of k(t). RischDE and RischDERational set it on
	// every solution; Y is nil when the solution is not a polynomial in t (a pole at a normal or
	// special polynomial, Bronstein Sects. 6.1-6.2).
	YRational *RationalFunc
	// Certificate says why there is no solution, when the Chapter 6 driver decided it (steps
	// mode); nil otherwise. It is data: HasSolution is the decision.
	Certificate *NoSolutionCertificate
}

// RischDE solves the Risch differential equation Dy + f*y = g for y in k(t), t = fieldVar.
//
// It runs the Chapter 6 driver of Bronstein (rischDEChapter6, rde_driver.go): weak normalization,
// normal denominator, special denominator, degree bound, SPDE, bounded polynomial solutions. A
// polynomial f and g do not make y a polynomial: a solution may still have a special pole
// (pp.190, 192; Dy + (1 + x*t)y = x over Dt = t has y = 1/t). HasSolution = false is returned
// only when every step is a decided theorem step; an equation that could not be decided is an
// error wrapping ErrRischDEUndecided.
func RischDE(fNum, fDen, gNum, gDen *PolyOverField, D *DiffOperator, fieldVar string) (*RischDEResult, error) {
	return RischDERational(fNum, fDen, gNum, gDen, D, fieldVar)
}

// RischDERational solves Dy + f*y = g with f = fNum/fDen and g = gNum/gDen in k(t), for y in k(t).
// See RischDE.
func RischDERational(fNum, fDen, gNum, gDen *PolyOverField, D *DiffOperator, fieldVar string) (*RischDEResult, error) {
	return RischDERationalWithField(fNum, fDen, gNum, gDen, D, fieldVar, nil)
}

// RischDERationalWithField is RischDERational with the coefficient field available (algebraic
// constants, the tower below fieldVar).
//
// Before Ferratica-rjcsr.3 this function discarded its weak normalizer, cleared
// denominators with their LCM and searched only POLYNOMIAL y with the base-case degree bound plus
// two for every monomial type, so a solution with a normal or special pole, or with a
// cancellation index above that margin (Dy + ((-5t-9/2)/(t+1))y = -5t^2/(32(t+1)) over Dt = t has
// y = t^5 + ..., index 5), was reported as "no solution".
func RischDERationalWithField(fNum, fDen, gNum, gDen *PolyOverField, D *DiffOperator, fieldVar string, field *DifferentialField) (*RischDEResult, error) {
	fNum = normalizePolyOverFieldInput(fNum)
	fDen = normalizePolyOverFieldInput(fDen)
	gNum = normalizePolyOverFieldInput(gNum)
	gDen = normalizePolyOverFieldInput(gDen)
	if fDen.IsZero() || gDen.IsZero() {
		return nil, fmt.Errorf("RischDERational: zero denominator")
	}
	if gNum.IsZero() {
		return &RischDEResult{Y: NewPolyOverFieldZero(), YRational: rationalZero, HasSolution: true}, nil
	}
	f, err := polyOverFieldFracToRationalFuncMultivariate(fNum, fDen)
	if err != nil {
		return nil, fmt.Errorf("RischDERational: f: %w", err)
	}
	g, err := polyOverFieldFracToRationalFuncMultivariate(gNum, gDen)
	if err != nil {
		return nil, fmt.Errorf("RischDERational: g: %w", err)
	}
	y, decision, reason, cert, err := rischDEChapter6(f, g, D, field, fieldVar, 0)
	if err != nil && errors.Is(err, errRischDEAlgebraicCoefficientField) {
		return nil, err
	}
	switch decision {
	case rdeSolved:
		return rischDEResultFromRational(y, fieldVar), nil
	case rdeDecidedNoSolution:
		return &RischDEResult{HasSolution: false, Certificate: cert}, nil
	}
	// Not decided: a verified polynomial solution from the historic search is still a solution.
	if res, ok := rischDERationalPolynomialSearch(fNum, fDen, gNum, gDen, D, fieldVar, field); ok {
		return res, nil
	}
	if err != nil {
		return nil, fmt.Errorf("%w: RischDERational: %s: %v", ErrRischDEUndecided, reason, err)
	}
	return nil, rdeUndecidedError("RischDERational: %s", reason)
}

// rischDEResultFromRational packages a solution y in k(t).
func rischDEResultFromRational(y *RationalFunc, fieldVar string) *RischDEResult {
	res := &RischDEResult{YRational: y, HasSolution: true}
	if y == nil || y.IsZero() {
		res.Y = NewPolyOverFieldZero()
		res.YRational = rationalZero
		return res
	}
	if p := rischDERationalFuncToPolyOverField(y, fieldVar); p != nil {
		res.Y = normalizePolyOverFieldInput(p)
	}
	return res
}

// historicSearchSPDEWeightLimit bounds the SPDE recursion of rischDERationalPolynomialSearch: an
// equation a*Dq + b*q = c whose coefficients together have more than this many terms ends the
// search (spdeWithFieldWeightBudget).
//
// CLAUDE.md section 7 override (Ferratica-t6er8). What is bounded is the HISTORIC search,
// which is not an algorithm of Bronstein Chapter 6: its denominator and degree bound are heuristic,
// it is tried only after the Chapter 6 driver returned "not decided", and its failure already means
// "not decided". The driver's own SPDE (SPDEWithField) is not bounded. Cutting the search can
// therefore lose a verified positive, never produce a verdict. The complete version decides the
// equation in the driver: for the rows below, the weak normalizer's positive integer roots of a
// resultant (p.183) and RdeBoundDegreeExp's question whether -n*eta = m*eta + Dz/z for an integer
// m (p.200), both with a symbolic exponent n, i.e. questions about integer values of a parameter.
//
// The value is from measurement on all 709 rows of the RUBI 2.2 table: every search that returned
// a verified solution (180 of them) stayed at or below 146 terms; the searches that did not return,
// or returned "nothing found" after 15 s, entered an equation of 3159, 3852 or 12702 terms on the way to 290586
// (RUBI 2.2 lines 542 and 549, (a+b*F^(c*sqrt(d+e*x)/sqrt(f+g*x)))^n/(d*f+(e*f+d*g)*x+e*g*x^2)).
const historicSearchSPDEWeightLimit = 2000

// rischDERationalPolynomialSearch is the historic RischDERational: it clears denominators with
// their LCM and looks for a POLYNOMIAL y with a heuristic degree bound. It is a SEARCH, kept only
// for verified positives where the Chapter 6 driver is not decided; its failures prove nothing.
func rischDERationalPolynomialSearch(fNum, fDen, gNum, gDen *PolyOverField, D *DiffOperator, fieldVar string, field *DifferentialField) (*RischDEResult, bool) {
	d, err := PolyLCMList([]*PolyOverField{fDen, gDen})
	if err != nil {
		return nil, false
	}
	dOverFDen, rem, err := PolyDivide(d, fDen)
	if err != nil || !rem.IsZero() {
		return nil, false
	}
	dOverGDen, rem, err := PolyDivide(d, gDen)
	if err != nil || !rem.IsZero() {
		return nil, false
	}
	// d*Dy + a*y = b
	a := fNum.Mul(dOverFDen)
	b := gNum.Mul(dOverGDen)
	degD, degA, degB := d.Degree(), a.Degree(), b.Degree()
	degreeBound := 0
	if degA > degD-1 {
		degreeBound = maxInt(degA, degB) - degD + 1
	} else {
		degreeBound = maxInt(degB-degD+1, degA+1)
	}
	if degreeBound < 0 {
		degreeBound = 0
	}
	degreeBound += 2
	if bound, berr := RdeBoundDegree(d, a, b, D, fieldVar); berr == nil && bound != nil && !bound.IsInfinite && !bound.NoSolution && bound.Bound > degreeBound {
		degreeBound = bound.Bound
	}
	spdeResult, err := spdeWithFieldWeightBudget(d, a, b, D, fieldVar, degreeBound, field, historicSearchSPDEWeightLimit)
	if err != nil || !spdeResult.HasSolution {
		return nil, false
	}
	polyResult, err := RischDEPolyWithField(spdeResult.BBar, spdeResult.CBar, D, fieldVar, field)
	if err != nil || polyResult == nil || !polyResult.HasSolution {
		return nil, false
	}
	y := normalizePolyOverFieldInput(spdeResult.Alpha.Mul(polyResult.Y).Add(spdeResult.Beta))
	f, err := polyOverFieldFracToRationalFuncMultivariate(fNum, fDen)
	if err != nil {
		return nil, false
	}
	g, err := polyOverFieldFracToRationalFuncMultivariate(gNum, gDen)
	if err != nil {
		return nil, false
	}
	yRF, err := PolyOverFieldToRationalFuncMultivariate(y)
	if err != nil {
		return nil, false
	}
	residual := D.DerivRationalFunc(yRF).Add(f.Mul(yRF)).Sub(g).Simplify()
	if !residual.IsZero() && (field == nil || !IsZeroInField(residual, field)) {
		return nil, false
	}
	return &RischDEResult{Y: y, YRational: yRF, HasSolution: true}, true
}

// RischDEPoly solves the polynomial Risch differential equation Dy + b*y = c
// where b, c ∈ k[t] and we seek y ∈ k[t].
//
// This is the core polynomial solver that dispatches to the appropriate
// algorithm based on the monomial type and coefficient structure.
func RischDEPoly(b, c *PolyOverField, D *DiffOperator, fieldVar string) (*RischDEResult, error) {
	return RischDEPolyWithField(b, c, D, fieldVar, nil)
}

// RischDEPolyWithField is RischDEPoly with the tower, which the §6.6 cancellation cases need
// to pose their coefficient equations in k (Ferratica-cgs9b).
//
// It runs steps 3 and 5 of the Chapter 6 driver (Bronstein p.181): the degree bound of Sect. 6.3
// (RdeBoundDegreePrim p.198, RdeBoundDegreeExp p.200, RdeBoundDegreeNonLinear p.201) and the
// bounded polynomial solutions of Sects. 6.5-6.6 (rdeDriver.degreeBound, rdeDriver.polyRDE).
// HasSolution = false is returned only when every step was decided. Otherwise the historic search
// (rischDEPolyHistoricSearch) is tried for a verified positive, and failing that the result is an
// error wrapping ErrRischDEUndecided (Ferratica-0y53q.9): the historic code reported "no
// solution" after eight doublings of an infinite bound, and from a cancellation bound below the
// degree of an existing solution.
func RischDEPolyWithField(b, c *PolyOverField, D *DiffOperator, fieldVar string, field *DifferentialField) (*RischDEResult, error) {
	b = normalizePolyOverFieldInput(b)
	c = normalizePolyOverFieldInput(c)
	if c.IsZero() {
		return &RischDEResult{Y: NewPolyOverFieldZero(), YRational: rationalZero, HasSolution: true}, nil
	}
	verified := func(y *PolyOverField) *PolyOverField {
		if y == nil {
			return nil
		}
		y = normalizePolyOverFieldInput(y)
		if polyOverFieldCoeffsDependOnVar(y, fieldVar) {
			rf, err := polyOverFieldToRationalFuncMultivariate(y)
			if err != nil || rf == nil || polyMVDependsOnVar(rf.Simplify().Den, fieldVar) {
				return nil
			}
			y = normalizePolyOverFieldInput(RationalFuncToPolyOverField(rf.Simplify(), fieldVar))
			if polyOverFieldCoeffsDependOnVar(y, fieldVar) {
				return nil
			}
		}
		ok, err := VerifyRischDESolutionWithField(y, b, c, D, field)
		if err != nil || !ok {
			return nil
		}
		return y
	}

	reason := ""
	d, derr := newRDEDriverForStep(D, field, fieldVar)
	if derr != nil {
		reason = derr.Error()
	} else {
		n, err := d.degreeBound(NewPolyOverFieldConst(rationalOne), b, c)
		if err == nil {
			var q *PolyOverField
			var dec rdeDecision
			q, dec, err = d.polyRDE(b, c, n)
			if err == nil {
				switch {
				case dec == rdeSolved:
					if y := verified(q); y != nil {
						return &RischDEResult{Y: y, HasSolution: true}, nil
					}
					reason = fmt.Sprintf("the driver's solution %v failed verification", q)
				case dec == rdeDecidedNoSolution && d.decided():
					return &RischDEResult{HasSolution: false, Certificate: d.provenCertificate()}, nil
				default:
					reason = d.reason()
				}
			}
		}
		if err != nil {
			if errors.Is(err, errRischDEAlgebraicCoefficientField) {
				return nil, err
			}
			reason = err.Error()
		}
	}

	// Not decided: a verified solution from the historic search is still a solution.
	res, err := rischDEPolyHistoricSearch(b, c, D, fieldVar, field)
	if err != nil && errors.Is(err, errRischDEAlgebraicCoefficientField) {
		return nil, err
	}
	if err == nil && res != nil && res.HasSolution {
		if y := verified(res.Y); y != nil {
			return &RischDEResult{Y: y, HasSolution: true}, nil
		}
	}
	if reason == "" {
		reason = "not decided"
	}
	return nil, rdeUndecidedError("RischDEPoly: Dy + (%v)y = %v over %s: %s", b, c, fieldVar, reason)
}

// rischDEPolyHistoricSearch is the historic RischDEPolyWithField body: the legacy degree bound,
// then PolyRischDENoCancel / PolyRischDECancel, with a doubling search when the bound was not
// finite. It is a SEARCH: RischDEPolyWithField uses only its verified positives, because the
// doubling search stops after eight bounds and its "no solution" was never a proof (review finding
// D9(b), Ferratica-0y53q.9).
func rischDEPolyHistoricSearch(b, c *PolyOverField, D *DiffOperator, fieldVar string, field *DifferentialField) (*RischDEResult, error) {
	b = normalizePolyOverFieldInput(b)
	c = normalizePolyOverFieldInput(c)

	// If c = 0, solution is y = 0
	if c.IsZero() {
		return &RischDEResult{
			Y:           NewPolyOverFieldZero(),
			HasSolution: true,
		}, nil
	}

	// Step 1: Compute degree bound
	// For the equation Dq + bq = c, we need an upper bound on deg(q)
	boundResult, err := RdeBoundDegree(NewPolyOverFieldConst(rationalOne), b, c, D, fieldVar)
	if err != nil {
		return nil, fmt.Errorf("RischDEPoly: error computing degree bound: %w", err)
	}

	if boundResult.NoSolution {
		return &RischDEResult{HasSolution: false}, nil
	}

	// Step 2: Check if this is a non-cancellation or cancellation case
	isNonCancel, err := IsNonCancellationCase(b, D, fieldVar)
	if err != nil {
		return nil, err
	}

	solveWithBound := func(n int) (*RischDEResult, error) {
		if isNonCancel {
			// PolyRischDENoCancelWithField finishes NoCancel2's (h, b0, c0) and NoCancel3's
			// (h, m, c̄) continuations itself (Bronstein pp.209-210; Ferratica-rjcsr.1).
			// An undecided sub-problem is an error, never "no solution" and never y = 0.
			result, err := PolyRischDENoCancelWithField(b, c, D, fieldVar, n, field)
			if err != nil {
				if errors.Is(err, ErrRischDEUndecided) || errors.Is(err, errRischDEAlgebraicCoefficientField) {
					return nil, err
				}
				// Precondition errors of the dispatcher: fall through to the cancellation
				// algorithms, as before.
			} else {
				if result.HasSolution {
					return &RischDEResult{Y: result.Q, HasSolution: true}, nil
				}
				return &RischDEResult{HasSolution: false}, nil
			}
		}

		result, err := PolyRischDECancelWithField(b, c, D, fieldVar, n, field)
		if err != nil {
			return nil, err
		}
		if result.HasSolution {
			return &RischDEResult{Y: result.Q, HasSolution: true}, nil
		}
		return &RischDEResult{HasSolution: false}, nil
	}

	if !boundResult.IsInfinite {
		return solveWithBound(boundResult.Bound)
	}

	// Infinite bound: search over increasing finite bounds instead of using
	// an undocumented fixed offset.
	n := max(1, c.Degree())
	// The monomial kind is analysed once, exactly as PolyRischDECancelWithField does, so that a
	// final "no solution" can end the search (Ferratica-dw4ii).
	var info *MonomialInfo
	if !isNonCancel {
		var infoErr error
		if field != nil {
			info, infoErr = AnalyzeMonomialWithField(D, fieldVar, field)
		} else {
			info, infoErr = AnalyzeMonomial(D, fieldVar)
		}
		if infoErr != nil {
			info = nil
		}
	}
	for attempt := 0; attempt < 8; attempt++ {
		result, err := solveWithBound(n)
		if err != nil {
			return nil, err
		}
		if result != nil && result.HasSolution {
			return result, nil
		}
		if historicNoSolutionIsFinal(isNonCancel, info, n, c.Degree()) {
			break
		}
		n = 2*n + 1
		if n > 1<<20 {
			break
		}
	}

	return &RischDEResult{HasSolution: false}, nil
}

// historicNoSolutionIsFinal reports that a "no solution" from the cancellation dispatch at degree
// bound n holds for every larger bound, so the doubling search can stop (Ferratica-dw4ii).
//
//   - Hyperexponential (Bronstein, Symbolic Integration I, PolyRischDECancelExp, p.213): n is used
//     only in "n < 0 or m > n" at the first greedy step (later n = m-1 and deg c strictly drops)
//     and in "deg q > n" in the logarithmic-derivative branch, where deg q <= deg c. So for every
//     n >= deg c the result is the same.
//   - Primitive (PolyRischDECancelPrim, p.212): HasSolution = false is reported only when decided,
//     and every solution has degree <= deg c + 1 (the b = 0 and b = Dz/z branches integrate in
//     k[t]). So for n >= deg c + 1 a "no solution" is final.
//   - Hypertangent, nonlinear and the non-cancellation dispatch (which can fall through to the
//     cancellation one on a precondition error) can depend on n, so the full search is kept.
func historicNoSolutionIsFinal(isNonCancel bool, info *MonomialInfo, n, degC int) bool {
	if isNonCancel || info == nil {
		return false
	}
	switch info.Type {
	case MonomialTypeHyperexponential:
		return n >= degC
	case MonomialTypePrimitive:
		return n >= degC+1
	}
	return false
}

// RischDEParametric solves the parametric Risch DE a*Dy + b*y = g + Σ c_i*w_i for a polynomial
// y ∈ k[t] with deg(y) <= n and constants c_i ∈ Const(k), with the forcing coefficient of g pinned
// to 1 (Bronstein, Symbolic Integration I, Chapter 7 §7.1; the implementation is
// rischDEParametricCh7 in param_rde_ch7.go, Ferratica-vut4j).
//
// Parameters:
//   - a, b: Coefficients in the DE a*Dy + b*y = RHS (a != 0)
//   - g: Fixed (non-parametric) right-hand side polynomial; its coefficient is 1
//   - cList: The polynomials w_i that multiply the parameters c_i
//   - D: The derivation operator
//   - fieldVar: The monomial variable (e.g., "t")
//   - n: Degree bound for the solution y (supplied by the caller)
//   - field: The differential field tower, or nil
//
// Returns (y, c, true, nil) for a solution, verified against the original equation, with every
// c_i a constant (Dc_i = 0); (nil, nil, false, nil) only when it is PROVED that no y of degree at
// most n and no constants c_i exist; and an error wrapping ErrRischDEUndecided when a step was not
// decided (CLAUDE.md: declining is not a proof). A negative is relative to the bound n: it is a
// proof that the equation has no solution only if n is a proved degree bound.
func RischDEParametric(a, b, g *PolyOverField, cList []*PolyOverField, D *DiffOperator, fieldVar string, n int, field *DifferentialField) (*PolyOverField, []*RationalFunc, bool, error) {
	return rischDEParametricCh7(a, b, g, cList, D, fieldVar, n, field)
}

// rischDEParametricGeneral is RischDEParametric without the historic hypertangent redispatch; the
// Chapter 7 driver treats every monomial kind itself, so the two are now the same.
func rischDEParametricGeneral(a, b, g *PolyOverField, cList []*PolyOverField, D *DiffOperator, fieldVar string, n int, field *DifferentialField) (*PolyOverField, []*RationalFunc, bool, error) {
	return rischDEParametricCh7(a, b, g, cList, D, fieldVar, n, field)
}

// getCoeffAtDegree extracts the coefficient of t^deg from a PolyOverField.
// Returns rationalZero if the degree is not present.
func getCoeffAtDegree(p *PolyOverField, deg int) *RationalFunc {
	if p == nil || p.IsZero() {
		return rationalZero
	}

	if deg == 0 {
		if p.Const != nil {
			return p.Const
		}
		return rationalZero
	}

	for t := p.Head; t != nil; t = t.Next {
		if t.Exp == deg {
			if t.Coeff != nil {
				return t.Coeff
			}
			return rationalZero
		}
	}
	return rationalZero
}

// rischDERationalFuncToPolyOverField converts a RationalFunc to a PolyOverField for RischDE.
// If the rational function has the specified variable, it creates the appropriate polynomial.
// Otherwise, it creates a constant polynomial.
func rischDERationalFuncToPolyOverField(r *RationalFunc, fieldVar string) *PolyOverField {
	if r == nil || r.IsZero() {
		return NewPolyOverFieldZero()
	}

	// Check if the numerator or denominator contains the field variable
	numHasVar := polyMVContainsVar(r.Num, fieldVar)
	denHasVar := polyMVContainsVar(r.Den, fieldVar)

	if !numHasVar && !denHasVar {
		// Pure constant in the field
		return NewPolyOverFieldConst(r)
	}

	// If denominator contains the field variable, we can't represent this as a
	// polynomial in fieldVar. Return nil to signal failure (caller must check).
	if denHasVar {
		return nil
	}

	// Numerator contains fieldVar, denominator is constant
	// Convert numerator to PolyOverField and divide by denominator
	numPoly := rischDEPolyMVToPolyOverField(r.Num, fieldVar)
	denConst := NewPolyOverFieldConst(NewRationalFunc(r.Den, polyOne))
	denInv := NewPolyOverFieldConst(denConst.LeadingCoeff().Inv())
	return numPoly.Mul(denInv)
}

// rischDEPolyMVToPolyOverField converts a PolyMV to a PolyOverField with the given field variable.
func rischDEPolyMVToPolyOverField(p *PolyMV, fieldVar string) *PolyOverField {
	if p == nil || p.IsZero() {
		return NewPolyOverFieldZero()
	}

	// If this polynomial is not in the field variable, treat as constant
	if p.Var != fieldVar {
		if p.Var == "" {
			// Constant polynomial
			return NewPolyOverFieldConst(NewRationalConst(p.Const))
		}
		// Polynomial in a different variable - treat as constant
		return NewPolyOverFieldConst(NewRationalFunc(p, polyOne))
	}

	// This polynomial is in the field variable
	result := NewPolyOverFieldZero()
	for t := p.Head; t != nil; t = t.Next {
		// Convert coefficient to RationalFunc
		coeffRF := NewRationalFunc(t.Coeff, polyOne)
		term := NewPolyOverFieldMonomial(fieldVar, coeffRF, t.Exp)
		result = result.Add(term)
	}
	return result
}

// VerifyRischDESolution verifies that y is a solution of Dy + b*y = c.
func VerifyRischDESolution(y, b, c *PolyOverField, D *DiffOperator) (bool, error) {
	return VerifyRischDESolutionWithField(y, b, c, D, nil)
}

// VerifyRischDESolutionWithField is the field-aware variant of VerifyRischDESolution.
func VerifyRischDESolutionWithField(y, b, c *PolyOverField, D *DiffOperator, field *DifferentialField) (bool, error) {
	y = normalizePolyOverFieldInput(y)
	b = normalizePolyOverFieldInput(b)
	c = normalizePolyOverFieldInput(c)

	// Compute Dy
	Dy, err := D.DerivPolyOverField(y)
	if err != nil {
		return false, err
	}

	// Compute Dy + b*y
	by := b.Mul(y)
	lhs := Dy.Add(by)

	// Check if lhs = c
	diff := lhs.Sub(c)
	if field == nil {
		return diff.IsZero(), nil
	}
	rf, err := polyOverFieldToRationalFuncMultivariate(diff)
	if err != nil {
		return false, err
	}
	cert := CertifyZeroInField(rf, field)
	if cert.Status == ZeroInFieldUnknown {
		if cert.Err != nil {
			return false, fmt.Errorf("VerifyRischDESolutionWithField: zero equivalence unknown: %w", cert.Err)
		}
		return false, fmt.Errorf("VerifyRischDESolutionWithField: zero equivalence unknown: %s", cert.Reason)
	}
	return cert.Status == ZeroInFieldZero, nil
}

// CreatePrimitiveDiffOperator creates a DiffOperator for a primitive monomial.
// A primitive monomial t satisfies Dt = η ∈ k.
// For example, t = log(x) has Dt = 1/x.
func CreatePrimitiveDiffOperator(fieldVar string, eta *RationalFunc) *DiffOperator {
	return &DiffOperator{
		VarDeriv: map[string]*RationalFunc{
			fieldVar: eta,
		},
	}
}

// CreateHyperexponentialDiffOperator creates a DiffOperator for a hyperexponential monomial.
// A hyperexponential monomial t satisfies Dt/t = η ∈ k, i.e., Dt = η*t.
// For example, t = exp(x) has Dt = t (η = 1).
func CreateHyperexponentialDiffOperator(fieldVar string, eta *RationalFunc) *DiffOperator {
	// Dt = η * t
	tPoly := NewPolyVar(fieldVar)
	Dt := eta.Mul(NewRationalFunc(tPoly, polyOne))
	return &DiffOperator{
		VarDeriv: map[string]*RationalFunc{
			fieldVar: Dt,
		},
	}
}

// CreateHypertangentDiffOperator creates a DiffOperator for a hypertangent monomial.
// A hypertangent monomial t satisfies Dt/(t²+1) = η ∈ k, i.e., Dt = η*(t²+1).
// For example, t = tan(x) has Dt = t² + 1 (η = 1).
func CreateHypertangentDiffOperator(fieldVar string, eta *RationalFunc) *DiffOperator {
	// Dt = η * (t² + 1)
	tPoly := NewPolyVar(fieldVar)
	tSquared := tPoly.Mul(tPoly)
	tSquaredPlusOne := tSquared.Add(polyOne)
	Dt := eta.Mul(NewRationalFunc(tSquaredPlusOne, polyOne))
	return &DiffOperator{
		VarDeriv: map[string]*RationalFunc{
			fieldVar: Dt,
		},
	}
}

// CreateBaseDiffOperator creates a DiffOperator for the base case D = d/dx.
// This is used when we have a simple polynomial ring k[x] with D = d/dx.
func CreateBaseDiffOperator(baseVar string) *DiffOperator {
	// D(x) = 1
	return &DiffOperator{
		VarDeriv: map[string]*RationalFunc{
			baseVar: rationalOne,
		},
	}
}

// RischDERecursiveResult holds the result of recursive RDE solving.
type RischDERecursiveResult struct {
	Y           *PolyOverField
	HasSolution bool
}

// RischDERecursive solves the Risch differential equation by properly
// descending the field tower K = Q(x, t₁, ..., tₙ).
//
// For each level i from n down to 0:
// 1. Express the equation in k_{i-1}(tᵢ)[y]
// 2. Determine if it's a cancellation or non-cancellation case
// 3. Apply the appropriate algorithm
// 4. If cancellation occurs, recursively solve in k_{i-1}
//
// Parameters:
//   - b, c: coefficients in Dy + b*y = c
//   - D: the full derivation operator
//   - field: the differential field tower
//   - depth: current recursion depth (for loop prevention)
func RischDERecursive(b, c *PolyOverField, D *DiffOperator, field *DifferentialField, depth int) (*RischDERecursiveResult, error) {
	// Prevent infinite recursion
	if depth > maxRDERecursionDepth {
		return nil, fmt.Errorf("RischDERecursive: max recursion depth %d exceeded", maxRDERecursionDepth)
	}

	b = normalizePolyOverFieldInput(b)
	c = normalizePolyOverFieldInput(c)

	// Base case: c = 0 implies y = 0
	if c.IsZero() {
		return &RischDERecursiveResult{
			Y:           NewPolyOverFieldZero(),
			HasSolution: true,
		}, nil
	}

	// If field has no extensions, we're at the base field Q(x)
	if field == nil || len(field.Extensions) == 0 {
		// Solve in Q(x) using direct methods
		bRat := extractConstantRationalFuncFromPOF(b)
		cRat := extractConstantRationalFuncFromPOF(c)

		y, hasSol, err := RischDEInKRecursive(bRat, cRat, D, depth+1)
		if err != nil {
			return nil, err
		}
		if !hasSol {
			return &RischDERecursiveResult{HasSolution: false}, nil
		}

		return &RischDERecursiveResult{
			Y:           NewPolyOverFieldConst(y),
			HasSolution: true,
		}, nil
	}

	// Get the top extension variable
	topVar := field.GetTopVariable()

	// Analyze the monomial type (use field-aware version to detect algebraic extensions)
	info, err := AnalyzeMonomialWithField(D, topVar, field)
	if err != nil {
		return nil, err
	}

	solveWithBound := func(n int) (*RischDERecursiveResult, error) {
		// Dispatch based on monomial type
		switch info.Type {
		case MonomialTypePrimitive:
			result, err := PolyRischDECancelPrimWithField(b, c, D, topVar, n, field)
			if err != nil {
				return nil, err
			}
			return &RischDERecursiveResult{
				Y:           result.Q,
				HasSolution: result.HasSolution,
			}, nil

		case MonomialTypeHyperexponential:
			result, err := PolyRischDECancelExpWithField(b, c, D, topVar, n, field)
			if err != nil {
				return nil, err
			}
			return &RischDERecursiveResult{
				Y:           result.Q,
				HasSolution: result.HasSolution,
			}, nil

		case MonomialTypeHypertangent:
			bCoeff := b.LeadingCoeff()
			result, err := PolyRischDECancelTanWithField(bCoeff, c, D, topVar, n, field)
			if err != nil {
				return nil, err
			}
			return &RischDERecursiveResult{
				Y:           result.Q,
				HasSolution: result.HasSolution,
			}, nil

		case MonomialTypeAlgebraic:
			// Find the minimal polynomial for this algebraic extension
			ext := field.GetExtension(topVar)
			if ext == nil || ext.MinimalPoly == nil {
				return nil, fmt.Errorf("RischDERecursive: algebraic extension %s has no minimal polynomial", topVar)
			}
			result, err := RischDEAlgebraic(b, c, ext.MinimalPoly, topVar, D, field)
			if err != nil {
				return nil, err
			}
			return &RischDERecursiveResult{
				Y:           result.Y,
				HasSolution: result.HasSolution,
			}, nil

		default:
			// Nonlinear or unknown case
			// Try the general polynomial RDE solver
			result, err := RischDEPoly(b, c, D, topVar)
			if err != nil {
				return nil, err
			}
			return &RischDERecursiveResult{
				Y:           result.Y,
				HasSolution: result.HasSolution,
			}, nil
		}
	}

	// Compute degree bound
	boundResult, err := RdeBoundDegree(NewPolyOverFieldConst(rationalOne), b, c, D, topVar)
	if err != nil {
		return nil, fmt.Errorf("RischDERecursive: degree bound computation failed: %w", err)
	}

	if boundResult.NoSolution {
		return &RischDERecursiveResult{HasSolution: false}, nil
	}

	if !boundResult.IsInfinite {
		return solveWithBound(boundResult.Bound)
	}

	// Infinite bound: search over increasing finite bounds instead of
	// introducing an undocumented fixed offset.
	n := max(1, c.Degree())
	for attempt := 0; attempt < 8; attempt++ {
		result, err := solveWithBound(n)
		if err != nil {
			return nil, err
		}
		if result != nil && result.HasSolution {
			return result, nil
		}
		n = 2*n + 1
		if n > 1<<20 {
			break
		}
	}

	// The search stopped at a finite bound below an unproved (infinite) one: that proves nothing
	// about solutions of higher degree (review finding D9(b), Ferratica-0y53q.9).
	return nil, rdeUndecidedError("RischDERecursive: no solution of degree <= %d found for Dy + (%v)y = %v, and no finite degree bound is proved", n, b, c)
}

// extractConstantRationalFuncFromPOF extracts the constant coefficient
// from a PolyOverField, assuming it represents an element of k.
func extractConstantRationalFuncFromPOF(p *PolyOverField) *RationalFunc {
	if p == nil || p.IsZero() {
		return rationalZero
	}

	// If p is a constant (no variable), return its Const field
	if p.Var == "" {
		if p.Const == nil {
			return rationalZero
		}
		return p.Const
	}

	// If p has degree 0, extract the constant term
	if p.Degree() == 0 {
		if p.Const == nil {
			return rationalZero
		}
		return p.Const
	}

	// For non-constant p, we can't extract a single RationalFunc
	// Return the constant term anyway
	if p.Const != nil {
		return p.Const
	}
	return rationalZero
}

// maxRDERecursionDepth is defined in rde_cancel.go
// const maxRDERecursionDepth = 10

// RischDEResultRational holds the result of solving a rational RDE.
// Unlike RischDEResult, the solution Y is a RationalFunc.
type RischDEResultRational struct {
	Y           *RationalFunc // Solution y = z/q, if found
	HasSolution bool          // True if a solution was found
	// Certificate says why there is no solution, when the Chapter 6 driver decided it (steps
	// mode); nil otherwise. It is data: HasSolution is the decision.
	Certificate *NoSolutionCertificate
}

// RischDEGeneral solves the Risch differential equation Dy + f*y = g
// where f and g are RationalFuncs in k(t).
//
// This is the main entry point for rational RDEs. For a monomial t it runs the Chapter 6 driver
// of Bronstein (rischDEChapter6, rde_driver.go; p.181): weak normalization (p.183), the normal
// part of the denominator (p.185), the special part (pp.190, 192), the degree bound (pp.198-201),
// SPDE (p.203) and the bounded polynomial solutions (pp.208-215). An algebraic top generator keeps
// its own route (RischDEAlgebraic).
//
// HasSolution = false is returned only when the driver PROVED that no solution exists in k(t).
// When some step could not be decided, the historic predicted-denominator search is tried for a
// verified solution, and otherwise the result is an error wrapping ErrRischDEUndecided
// (Ferratica-rjcsr.3). Every returned solution satisfies Dy + f*y = g exactly.
//
// Parameters:
//   - f, g: Coefficients in Dy + f*y = g (as RationalFuncs)
//   - D: The derivation operator
//   - field: The differential field
//   - fieldVar: The monomial variable
func RischDEGeneral(f, g *RationalFunc, D *DiffOperator, field *DifferentialField, fieldVar string) (*RischDEResultRational, error) {
	// Handle trivial case
	if g == nil || g.IsZero() {
		return &RischDEResultRational{
			Y:           rationalZero,
			HasSolution: true,
		}, nil
	}
	if f == nil {
		f = rationalZero
	}

	if lowerResult, ok := trySolveRDEGeneralInUnusedTopSubfield(f, g, D, field); ok {
		return lowerResult, nil
	}

	// Check if the field variable is an algebraic extension.
	//
	// In an algebraic extension K(θ) with minimal polynomial m(θ), every element of K(θ)
	// can be represented as a polynomial in θ of degree < deg(m) by reducing modulo m
	// (using modular inversion for denominators). That means the "rational vs polynomial"
	// distinction in θ disappears, and we can solve the RDE directly in the quotient field.
	if field != nil {
		ext := field.GetExtension(fieldVar)
		if ext != nil && ext.Type == ExtensionAlgebraic && ext.MinimalPoly != nil {
			fAlg, err := rationalFuncToAlgebraicElementPOF(f, fieldVar, ext.MinimalPoly)
			if err != nil {
				return nil, fmt.Errorf("RischDEGeneral: algebraic conversion of f failed: %w", err)
			}
			gAlg, err := rationalFuncToAlgebraicElementPOF(g, fieldVar, ext.MinimalPoly)
			if err != nil {
				return nil, fmt.Errorf("RischDEGeneral: algebraic conversion of g failed: %w", err)
			}

			result, err := RischDEAlgebraic(fAlg, gAlg, ext.MinimalPoly, fieldVar, D, field)
			if err != nil {
				return nil, fmt.Errorf("RischDEGeneral: algebraic RDE failed: %w", err)
			}
			if !result.HasSolution {
				// The algebraic solver's negative is a proof only when it carries a certificate
				// (rde_quadratic_split_certificate.go): rischDEQuadraticCoupled and
				// rischDEAlgebraicGeneral also answer "no" when a bounded search fails, or when
				// the inputs are outside their domain. Such a negative is UNDECIDED, never
				// HasSolution = false: callers read that as a decision, and the hyperexponential
				// case turned it into a Theorem 5.9.1 non-elementarity certificate for an exact
				// derivative (Ferratica-izv0b; PART3_INVESTIGATION.md §4.3).
				if result.Certificate == nil {
					return nil, rdeUndecidedError("RischDEGeneral(%v, %v) over the algebraic generator %s: the algebraic solver found no solution and holds no certificate that none exists", f, g, fieldVar)
				}
				return &RischDEResultRational{HasSolution: false, Certificate: result.Certificate}, nil
			}
			yRat, err := PolyOverFieldToRationalFuncMultivariate(result.Y)
			if err != nil {
				return nil, fmt.Errorf("RischDEGeneral: failed to convert algebraic RDE solution to rational function: %w", err)
			}
			return &RischDEResultRational{Y: yRat, HasSolution: true}, nil
		}
	}

	if g.Den == nil || g.Den.IsZero() {
		return nil, fmt.Errorf("RischDEGeneral: g has zero denominator")
	}

	y, decision, reason, cert, err := rischDEChapter6(f, g, D, field, fieldVar, 0)
	if err != nil && errors.Is(err, errRischDEAlgebraicCoefficientField) {
		return nil, err
	}
	switch decision {
	case rdeSolved:
		return &RischDEResultRational{Y: y, HasSolution: true}, nil
	case rdeDecidedNoSolution:
		return &RischDEResultRational{HasSolution: false, Certificate: cert}, nil
	}

	// Not decided. The historic predicted-denominator search may still find a solution; only a
	// solution verified against the original equation is accepted, and its failure proves nothing.
	if legacy, ok := legacyRischDEGeneralSearch(f, g, D, field, fieldVar); ok {
		return legacy, nil
	}
	if err != nil {
		return nil, fmt.Errorf("%w: RischDEGeneral(%v, %v) over %s: %s: %v", ErrRischDEUndecided, f, g, fieldVar, reason, err)
	}
	return nil, rdeUndecidedError("RischDEGeneral(%v, %v) over %s: %s", f, g, fieldVar, reason)
}

// legacyRischDEGeneralSearch is the historic RischDEGeneral body: it predicts the denominator as
// the squarefree part of den(g) (then den(g) itself) and searches for a solution. It is NOT a
// decision procedure (it misses special poles and normal poles of f, Bronstein pp.184-192), so it
// is used only for a verified positive when the Chapter 6 driver is undecided.
func legacyRischDEGeneralSearch(f, g *RationalFunc, D *DiffOperator, field *DifferentialField, fieldVar string) (*RischDEResultRational, bool) {
	verified := func(res *RischDEResultRational) bool {
		if res == nil || !res.HasSolution || res.Y == nil {
			return false
		}
		residual := D.DerivRationalFunc(res.Y).Add(f.Mul(res.Y)).Sub(g).Simplify()
		return residual.IsZero() || (field != nil && IsZeroInField(residual, field))
	}
	q, err := squarefreePartPolyMVInVar(g.Den, fieldVar)
	if err != nil {
		return nil, false
	}
	res, err := solveRischDEGeneralWithDenominatorFallback(q, g.Den, func(predicted *PolyMV) (*RischDEResultRational, error) {
		return solveRischDEGeneralWithPredictedDenominator(f, g, D, field, fieldVar, predicted)
	})
	if err == nil && verified(res) {
		return res, true
	}
	return nil, false
}

// solveRischDEGeneralWithDenominatorFallback tries the squarefree denominator first and retries
// with the full denominator only when that is a genuinely different polynomial.  A squarefree
// forcing denominator makes q == fullDen, so repeating the solve cannot change the verdict; it
// merely repeats the same exact SPDE/extended-Euclidean computation.
func solveRischDEGeneralWithDenominatorFallback(
	q, fullDen *PolyMV,
	solve func(*PolyMV) (*RischDEResultRational, error),
) (*RischDEResultRational, error) {
	result, err := solve(q)
	if err == nil && result != nil && result.HasSolution {
		return result, nil
	}
	if polyMVEqual(q, fullDen) {
		return result, err
	}

	fullResult, fullErr := solve(fullDen)
	if fullErr == nil {
		return fullResult, nil
	}
	if err != nil {
		return nil, err
	}
	return nil, fullErr
}

// trySolveRDEGeneralInUnusedTopSubfield solves Dy + f*y = g in the subfield below the top
// generator when f and g do not mention it (Bronstein's coefficient equations are posed in the
// smallest field containing their coefficients). A verified solution there is a solution in
// k(t). A PROVED negative there is a negative in k(t) only for a hyperexponential top: with f, g in
// k, f is weakly normalized and Theorem 6.1.2 gives h = 1, so y lies in k<t> = k[t, 1/t]; and
// D(y_j t^j) = (Dy_j + j*eta*y_j)t^j, so the coefficient y_0 in k would solve Dy + fy = g.
//
// Before Ferratica-rjcsr.3 a failed lower solve was also reported as "no solution" for a
// PRIMITIVE top, on the claim that the leading t-coefficient of Dy + fy is f*lc(y). It is
// D(lc y) + f*lc(y), which vanishes when -f is a logarithmic derivative: Dy - y/x = 1 over
// Dt = 1/x has y = x*log(x) = x*t (finding D8).
func trySolveRDEGeneralInUnusedTopSubfield(f, g *RationalFunc, D *DiffOperator, field *DifferentialField) (*RischDEResultRational, bool) {
	if field == nil || len(field.Extensions) == 0 || D == nil {
		return nil, false
	}
	topExt := field.GetTopExtension()
	if topExt == nil {
		return nil, false
	}
	topVar := field.GetTopVariable()
	if topVar == "" {
		return nil, false
	}
	if rationalFuncDependsOnVar(f, topVar) || rationalFuncDependsOnVar(g, topVar) {
		return nil, false
	}
	subField := field.GetSubField()
	if subField == nil {
		return nil, false
	}
	subVar := subField.GetTopVariable()
	if subVar == "" {
		return nil, false
	}

	subD := subField.DerivOp
	if subD == nil {
		subD = D
	}
	result, err := RischDEGeneral(f, g, subD, subField, subVar)
	if err != nil || result == nil {
		return nil, false
	}
	if !result.HasSolution {
		if topExt.Type != ExtensionAlgebraic {
			if info, aerr := AnalyzeMonomialWithField(D, topVar, field); aerr == nil && info.Type == MonomialTypeHyperexponential {
				return &RischDEResultRational{HasSolution: false, Certificate: result.Certificate}, true
			}
		}
		return nil, false
	}
	if result.Y == nil {
		return nil, false
	}
	residual := D.DerivRationalFunc(result.Y).Add(f.Mul(result.Y)).Sub(g).Simplify()
	if !IsZeroInField(residual, field) && !IsZeroConstant(residual) {
		return nil, false
	}
	return result, true
}

// solveRischDEGeneralWithPredictedDenominator is the historic search of legacyRischDEGeneralSearch:
// y = z/q with q predicted from den(g) only. Its "no solution" answers are not proofs.
func solveRischDEGeneralWithPredictedDenominator(
	f, g *RationalFunc,
	D *DiffOperator,
	field *DifferentialField,
	fieldVar string,
	q *PolyMV,
) (*RischDEResultRational, error) {

	// Step 2: Compute transformed equation Dz + F*z = G.
	qPOF := convertPolyMVToPolyOverField(q, fieldVar)
	DqPOF, err := D.DerivPolyOverField(qPOF)
	if err != nil {
		return nil, fmt.Errorf("RischDEGeneral: failed to compute Dq: %w", err)
	}
	DqRF, err := PolyOverFieldToRationalFuncMultivariate(DqPOF)
	if err != nil {
		return nil, fmt.Errorf("RischDEGeneral: failed to convert Dq to rational function: %w", err)
	}
	DqRat := DqRF.Div(NewRationalFunc(q, polyOne)).Simplify()
	F := f.Sub(DqRat)
	GRat := g.Mul(NewRationalFunc(q, polyOne)).Simplify()

	// Step 3: Solve Dz + F*z = G.
	if !F.Den.IsOne() || !GRat.Den.IsOne() {
		// Bronstein §6.1 normal denominator pre-check (non-parametric):
		// if e_n ∤ d_n h², there is provably no solution in k(t).
		normalReduced, nErr := RdeNormalDenominatorWithField(F, GRat, D, fieldVar, field)
		if nErr == nil && normalReduced != nil && normalReduced.NoSolution {
			return &RischDEResultRational{HasSolution: false}, nil
		}

		// Bronstein Ch.6 special-denominator step for hyperexponential/hypertangent.
		specialY, ok, sErr := trySolveRischDEGeneralViaSpecialDenominator(F, GRat, D, field, fieldVar, q)
		if sErr == nil && ok {
			return &RischDEResultRational{
				Y:           specialY,
				HasSolution: true,
			}, nil
		}

		FdenPoly := convertPolyMVToPolyOverField(F.Den, fieldVar)
		FnumPoly := convertPolyMVToPolyOverField(F.Num, fieldVar)
		gNumPoly := convertPolyMVToPolyOverField(GRat.Num, fieldVar)
		gDenPoly := convertPolyMVToPolyOverField(GRat.Den, fieldVar)

		result, found := rischDERationalPolynomialSearch(FnumPoly, FdenPoly, gNumPoly, gDenPoly, D, fieldVar, field)
		if !found {
			return &RischDEResultRational{HasSolution: false}, nil
		}
		z := result.Y
		zRF, err := PolyOverFieldToRationalFuncMultivariate(z)
		if err != nil {
			return nil, fmt.Errorf("RischDEGeneral: failed to convert rational RDE solution to rational function: %w", err)
		}
		return &RischDEResultRational{
			Y:           zRF.Div(NewRationalFunc(q, polyOne)).Simplify(),
			HasSolution: true,
		}, nil
	}

	FPoly := convertPolyMVToPolyOverField(F.Num, fieldVar)
	GPoly := convertPolyMVToPolyOverField(GRat.Num, fieldVar)
	result, err := RischDEPoly(FPoly, GPoly, D, fieldVar)
	if err != nil {
		return nil, fmt.Errorf("RischDEGeneral: polynomial RDE failed: %w", err)
	}
	if !result.HasSolution {
		return &RischDEResultRational{HasSolution: false}, nil
	}
	z := result.Y
	zRF, err := PolyOverFieldToRationalFuncMultivariate(z)
	if err != nil {
		return nil, fmt.Errorf("RischDEGeneral: failed to convert polynomial RDE solution to rational function: %w", err)
	}
	return &RischDEResultRational{
		Y:           zRF.Div(NewRationalFunc(q, polyOne)).Simplify(),
		HasSolution: true,
	}, nil
}

func squarefreePartPolyMVInVar(p *PolyMV, varName string) (*PolyMV, error) {
	if p == nil || p.IsZero() {
		return nil, fmt.Errorf("squarefreePartPolyMVInVar: zero polynomial")
	}

	pPOF, err := PolyMVToPolyOverFieldSafe(p, varName)
	if err != nil {
		return nil, err
	}
	if pPOF.IsZero() {
		return nil, fmt.Errorf("squarefreePartPolyMVInVar: zero polynomial")
	}

	sf, err := Squarefree(pPOF)
	if err != nil {
		return nil, err
	}

	sqf := NewPolyOverFieldConst(rationalOne)
	for i := 1; i < len(sf); i++ {
		fi := normalizePolyOverFieldInput(sf[i])
		if fi.IsZero() || fi.Degree() <= 0 {
			continue
		}
		sqf = sqf.Mul(fi)
	}
	mv, ok := sqf.ToPolyMVOK()
	if !ok {
		return nil, fmt.Errorf("square-free part has non-polynomial coefficients")
	}
	return mv, nil
}

// RischDEGeneralFromRF is a convenience wrapper for RischDEGeneral that
// takes f and g directly as RationalFuncs.
func RischDEGeneralFromRF(f, g *RationalFunc, D *DiffOperator, field *DifferentialField, fieldVar string) (*RationalFunc, bool, error) {
	result, err := RischDEGeneral(f, g, D, field, fieldVar)
	if err != nil {
		return nil, false, err
	}
	return result.Y, result.HasSolution, nil
}

func polyModPOF(p, mod *PolyOverField) (*PolyOverField, error) {
	p = normalizePolyOverFieldInput(p)
	mod = normalizePolyOverFieldInput(mod)
	if p.IsZero() {
		return NewPolyOverFieldZero(), nil
	}
	if mod.IsZero() {
		return nil, fmt.Errorf("polyModPOF: zero modulus")
	}
	if p.Var == "" {
		return p, nil
	}
	_, rem, err := PolyDivide(p, mod)
	if err != nil {
		return nil, err
	}
	return rem, nil
}

// rationalFuncToAlgebraicElementPOF converts r ∈ K(fieldVar) to its canonical representative
// in the algebraic extension K(fieldVar) = K[θ]/⟨minPoly⟩ by reducing numerator/denominator
// modulo minPoly and replacing division by a modular inverse.
func rationalFuncToAlgebraicElementPOF(r *RationalFunc, fieldVar string, minPoly *PolyOverField) (*PolyOverField, error) {
	if r == nil || r.IsZero() {
		return NewPolyOverFieldZero(), nil
	}
	minPoly = normalizePolyOverFieldInput(minPoly)
	if minPoly.IsZero() {
		return nil, fmt.Errorf("rationalFuncToAlgebraicElementPOF: zero minimal polynomial")
	}

	numPoly := convertPolyMVToPolyOverField(r.Num, fieldVar)
	denPoly := convertPolyMVToPolyOverField(r.Den, fieldVar)

	var err error
	numPoly, err = polyModPOF(numPoly, minPoly)
	if err != nil {
		return nil, fmt.Errorf("rationalFuncToAlgebraicElementPOF: reducing numerator failed: %w", err)
	}
	denPoly, err = polyModPOF(denPoly, minPoly)
	if err != nil {
		return nil, fmt.Errorf("rationalFuncToAlgebraicElementPOF: reducing denominator failed: %w", err)
	}
	if denPoly.IsZero() {
		return nil, fmt.Errorf("rationalFuncToAlgebraicElementPOF: denominator is zero in algebraic extension")
	}

	// Constant denominator (in K): just scale.
	if denPoly.Var == "" {
		if denPoly.Const == nil || denPoly.Const.IsZero() {
			return nil, fmt.Errorf("rationalFuncToAlgebraicElementPOF: denominator is zero constant")
		}
		inv := denPoly.Const.Inv()
		scaled := numPoly.Mul(NewPolyOverFieldConst(inv))
		return polyModPOF(scaled, minPoly)
	}

	// General case: invert denPoly modulo minPoly.
	invDen, err := PolyModInverse(denPoly, minPoly)
	if err != nil {
		return nil, fmt.Errorf("rationalFuncToAlgebraicElementPOF: modular inverse failed: %w", err)
	}
	prod := numPoly.Mul(invDen)
	return polyModPOF(prod, minPoly)
}

// ============================================================================
// Phase 1: Helper Infrastructure for Recursive Coefficient Matching
// ============================================================================

// extractBetaForDegree computes the coefficient equation parameter β for degree j.
//
// When solving Dh + b̄·h = RHS where h = Σ hⱼ·tʲ, the coefficient of tʲ gives:
//
//	D(hⱼ) + β·hⱼ = (coeff of tʲ in RHS) - (contributions from higher terms)
//
// For a primitive extension (δ=0, Dt ∈ k):
//
//	β = coeff(b̄, 0)
//
// For a hyperexponential extension (δ=1, Dt = η·t where η ∈ k):
//
//	β = coeff(b̄, 0) + j·η
//
// For a hypertangent/nonlinear extension (δ≥2):
//
//	β depends on the monomial analysis
func extractBetaForDegree(bBar *PolyOverField, D *DiffOperator, fieldVar string, j int) *RationalFunc {
	// Get constant term of bBar
	bBarConst := rationalZero
	if bBar != nil && bBar.Const != nil {
		bBarConst = bBar.Const
	}

	// Analyze the monomial type to determine the correction term
	info, err := AnalyzeMonomial(D, fieldVar)
	if err != nil || info == nil {
		// Fallback: just use bBar constant term
		return bBarConst
	}

	// For primitive extensions, no correction needed
	if info.Delta == 0 || info.Type == MonomialTypePrimitive {
		return bBarConst
	}

	// For hyperexponential: β = bBar_0 + j·λ where λ = Dt/t
	if info.Delta == 1 || info.Type == MonomialTypeHyperexponential {
		if info.Lambda != nil && j > 0 {
			// j * λ
			jRat := NewRationalFuncFromInt(j)
			jLambda := jRat.Mul(info.Lambda)
			return bBarConst.Add(jLambda)
		}
		return bBarConst
	}

	// For nonlinear cases (δ ≥ 2), coefficient matching at degree j includes
	// the t^1 coefficient of Dt:
	//   D(h_j t^j) = D(h_j)t^j + j*h_j*t^(j-1)Dt
	// so β gets correction j * coeff_t(Dt).
	if j > 0 && D != nil && D.VarDeriv != nil {
		if Dt := D.VarDeriv[fieldVar]; Dt != nil && !Dt.IsZero() {
			if Dt.Den == nil || !polyMVContainsVar(Dt.Den, fieldVar) {
				eta1Num := extractPolyCoeffAtDegree(Dt.Num, fieldVar, 1)
				eta1Den := extractPolyCoeffAtDegree(Dt.Den, fieldVar, 0)
				if eta1Den != nil && !eta1Den.IsZero() {
					eta1 := eta1Num.Div(eta1Den).Simplify()
					if eta1 != nil && !eta1.IsZero() {
						return bBarConst.Add(NewRationalFuncFromInt(j).Mul(eta1))
					}
				}
			}
		}
	}

	return bBarConst
}

// RischDEParametricRecursiveStep solves D(h_j) + β·h_j = rhsG + Σ cᵢ·rhsWᵢ
// in the base field k.
//
// This is called recursively during degree descent. It handles:
// - Field tower descent (finding the next variable down)
// - Type conversion (RationalFunc to PolyOverField)
// - Base case (constant field ℚ where D=0)
//
// Parameters:
//   - beta: Coefficient of h_j in the DE
//   - rhsG: Non-parametric part of RHS (element of k)
//   - rhsW: Parametric coefficients (elements of k)
//   - D: Derivation operator for current field
//   - field: The differential field (for field tower navigation)
//
// Returns:
//   - h_j: Solution (element of k)
//   - fixedParams: If any cᵢ were determined, their values
//   - hasSolution: True if solution exists
//   - error
func RischDEParametricRecursiveStep(beta, rhsG *RationalFunc, rhsW []*RationalFunc, D *DiffOperator, field *DifferentialField) (*RationalFunc, []*RationalFunc, bool, error) {
	// Handle nil inputs
	if rhsG == nil {
		rhsG = rationalZero
	}

	numParams := len(rhsW)

	// Base case: If we're at the constant field (D is trivial), solve algebraically
	// D(h_j) = 0 in constant field, so: β·h_j = rhsG + Σ cᵢ·rhsWᵢ
	if isConstantField(D, field) {
		return solveConstantFieldRDE(beta, rhsG, rhsW, field)
	}

	// Get the subfield (one level down in the tower)
	subField := field.GetSubField()
	if subField == nil {
		// No subfield - treat as constant field
		return solveConstantFieldRDE(beta, rhsG, rhsW, field)
	}

	// Get the top variable of the subfield for recursion
	subVar := subField.GetTopVariable()
	if subVar == "" {
		// Subfield has no extensions - base field
		return solveConstantFieldRDE(beta, rhsG, rhsW, field)
	}

	// Convert RationalFuncs to PolyOverField in subVar
	betaPoly := rischDERationalFuncToPolyOverField(beta, subVar)
	rhsGPoly := rischDERationalFuncToPolyOverField(rhsG, subVar)
	wPolyList := make([]*PolyOverField, numParams)
	needsNormalDenomReduction := betaPoly == nil || rhsGPoly == nil
	for i, w := range rhsW {
		if w == nil {
			wPolyList[i] = NewPolyOverFieldZero()
		} else {
			wPolyList[i] = rischDERationalFuncToPolyOverField(w, subVar)
			if wPolyList[i] == nil {
				needsNormalDenomReduction = true
			}
		}
	}

	// If direct polynomial conversion failed (usually because of denominators in subVar),
	// reduce the normal denominator first and recurse on the transformed polynomial equation.
	if needsNormalDenomReduction {
		reduced, redErr := ParamRdeNormalDenominator(beta, rhsG, rhsW, subField.DerivOp, subVar)
		if redErr != nil {
			return nil, nil, false, nil
		}

		// Bronstein Ch.7 special-denominator step for hyperexponential/hypertangent towers.
		aWork := reduced.A
		bWork := reduced.B
		gWork := reduced.G
		wWork := reduced.W
		hWork := reduced.H
		bRat, bErr := polyOverFieldToRationalFuncMultivariate(bWork)
		gRat, gErr := polyOverFieldToRationalFuncMultivariate(gWork)
		if bErr == nil && gErr == nil && bRat != nil && gRat != nil {
			rhsTerms := make([]*RationalFunc, 0, len(wWork)+1)
			rhsTerms = append(rhsTerms, gRat)
			canApplySpecial := true
			for _, w := range wWork {
				wRat, wErr := polyOverFieldToRationalFuncMultivariate(w)
				if wErr != nil || wRat == nil {
					canApplySpecial = false
					break
				}
				rhsTerms = append(rhsTerms, wRat)
			}
			if canApplySpecial {
				if specialReduced, ok, sErr := specialParamDenomDispatch(aWork, bRat, rhsTerms, subField.DerivOp, subField, subVar); sErr == nil && ok && specialReduced != nil && len(specialReduced.G) == len(rhsTerms) {
					gPoly, gConvErr := rationalToPolyOverFieldExact(specialReduced.G[0], subVar)
					wPolys := make([]*PolyOverField, len(specialReduced.G)-1)
					allConverted := gConvErr == nil
					for i := 1; allConverted && i < len(specialReduced.G); i++ {
						wPolys[i-1], gConvErr = rationalToPolyOverFieldExact(specialReduced.G[i], subVar)
						if gConvErr != nil {
							allConverted = false
						}
					}
					if allConverted {
						aWork = specialReduced.A
						bWork = specialReduced.B
						gWork = gPoly
						wWork = wPolys
						hWork = hWork.Mul(specialReduced.H)
					}
				}
			}
		}

		// Compute degree bound on the transformed unknown q = h_j * H.
		degreeBound := gWork.Degree()
		if degreeBound < 0 {
			degreeBound = 0
		}
		cForBound := make([]*PolyOverField, 0, len(wWork)+1)
		cForBound = append(cForBound, gWork)
		for _, w := range wWork {
			cForBound = append(cForBound, w)
			if deg := w.Degree(); deg > degreeBound {
				degreeBound = deg
			}
		}
		boundProved := false
		if nBound, bErr := ParametricRdeBoundDegree(aWork, bWork, cForBound, subField.DerivOp, subVar); bErr == nil && nBound >= 0 {
			boundProved = true
			if nBound > degreeBound {
				degreeBound = nBound
			}
		}

		qPoly, paramVals, hasSol, err := RischDEParametric(
			aWork,
			bWork,
			gWork,
			wWork,
			subField.DerivOp,
			subVar,
			degreeBound,
			subField,
		)
		if err == nil && !hasSol && !boundProved {
			// No solution below a heuristic bound proves nothing (Ferratica-0y53q.9).
			return nil, nil, false, rdeUndecidedError("RischDEParametricRecursiveStep: no solution of degree <= %d, and no degree bound is proved", degreeBound)
		}
		if err != nil || !hasSol {
			return nil, nil, false, err
		}

		qRat, err := polyOverFieldToRationalFuncMultivariate(qPoly)
		if err != nil {
			return nil, nil, false, err
		}
		hRat, err := polyOverFieldToRationalFuncMultivariate(hWork)
		if err != nil {
			return nil, nil, false, err
		}
		if hRat == nil || hRat.IsZero() {
			return nil, nil, false, nil
		}

		return qRat.Div(hRat).Simplify(), paramVals, true, nil
	}

	// Recursive call to RischDEParametric on the subfield
	// Equation: D(h_j) + beta*h_j = rhsG + Σ cᵢ*rhsWᵢ
	// Rewritten as: 1*D(h_j) + beta*h_j = rhsG + Σ cᵢ*rhsWᵢ
	// a=1, b=beta, g=rhsG

	// Compute degree bound for h_j in subVar.
	// Use the RDE bound algorithm first; fall back to RHS max-degree only if
	// a decisive finite bound is unavailable.
	degreeBound := rhsGPoly.Degree()
	if degreeBound < 0 {
		degreeBound = 0
	}
	for _, w := range wPolyList {
		if deg := w.Degree(); deg > degreeBound {
			degreeBound = deg
		}
	}
	cForBound := make([]*PolyOverField, 0, len(wPolyList)+1)
	cForBound = append(cForBound, rhsGPoly)
	cForBound = append(cForBound, wPolyList...)
	boundProved := false
	if nBound, bErr := ParametricRdeBoundDegree(NewPolyOverFieldConst(rationalOne), betaPoly, cForBound, subField.DerivOp, subVar); bErr == nil && nBound >= 0 {
		boundProved = true
		if nBound > degreeBound {
			degreeBound = nBound
		}
	}

	hPoly, paramVals, hasSol, err := RischDEParametric(
		NewPolyOverFieldConst(rationalOne), // a = 1
		betaPoly,                           // b = beta (as polynomial)
		rhsGPoly,                           // g = rhsG (non-parametric RHS)
		wPolyList,                          // parametric terms
		subField.DerivOp,                   // derivation on subfield
		subVar,                             // variable
		degreeBound,                        // degree bound
		subField,                           // field for recursive descent
	)

	if err == nil && !hasSol && !boundProved {
		// No solution below a heuristic bound proves nothing (Ferratica-0y53q.9).
		return nil, nil, false, rdeUndecidedError("RischDEParametricRecursiveStep: no solution of degree <= %d, and no degree bound is proved", degreeBound)
	}
	if err != nil || !hasSol {
		return nil, nil, false, err
	}

	// Convert result back to RationalFunc
	hRat, err := polyOverFieldToRationalFuncMultivariate(hPoly)
	if err != nil {
		return nil, nil, false, err
	}

	return hRat, paramVals, true, nil
}

// isConstantField checks if D is trivial (all derivatives are zero).
func isConstantField(D *DiffOperator, field *DifferentialField) bool {
	if D == nil || D.VarDeriv == nil {
		return true
	}
	for _, dv := range D.VarDeriv {
		if dv != nil && !dv.IsZero() {
			return false
		}
	}
	return true
}

// solveConstantFieldRDE solves β·h_j = rhsG + Σ cᵢ·rhsWᵢ in the constant field.
// When D=0, the DE reduces to a purely algebraic equation.
func solveConstantFieldRDE(beta, rhsG *RationalFunc, rhsW []*RationalFunc, field *DifferentialField) (*RationalFunc, []*RationalFunc, bool, error) {
	numParams := len(rhsW)
	if rhsG == nil {
		rhsG = rationalZero
	}

	if beta == nil || beta.IsZero() {
		// β = 0: solve Σ cᵢ·rhsWᵢ = -rhsG in constants.
		fixedParams := make([]*RationalFunc, numParams)
		for i := range fixedParams {
			fixedParams[i] = rationalZero
		}
		if numParams == 0 {
			if rhsG.IsZero() {
				return rationalZero, fixedParams, true, nil
			}
			return nil, nil, false, nil
		}

		Dconst := &DiffOperator{VarDeriv: map[string]*RationalFunc{}}
		coeffs, ok, err := solveConstantLinearCombinationRF(rhsG.Neg(), rhsW, Dconst, field)
		if err != nil || !ok {
			return nil, nil, false, err
		}
		for i := 0; i < numParams && i < len(coeffs); i++ {
			if coeffs[i] != nil {
				fixedParams[i] = coeffs[i]
			}
		}
		return rationalZero, fixedParams, true, nil
	}

	// β ≠ 0: solve β·h_j - Σ cᵢ·rhsWᵢ = rhsG in constants.
	// This returns a particular solution (free parameters set to 0).
	basis := make([]*RationalFunc, 0, numParams+1)
	basis = append(basis, beta)
	for _, w := range rhsW {
		if w == nil {
			basis = append(basis, rationalZero)
		} else {
			basis = append(basis, w.Neg())
		}
	}

	Dconst := &DiffOperator{VarDeriv: map[string]*RationalFunc{}}
	solution, ok, err := solveConstantLinearCombinationRF(rhsG, basis, Dconst, field)
	if err != nil || !ok || len(solution) == 0 {
		return nil, nil, false, err
	}

	h := solution[0]
	if h == nil {
		h = rationalZero
	}
	fixedParams := make([]*RationalFunc, numParams)
	for i := range fixedParams {
		fixedParams[i] = rationalZero
		if i+1 < len(solution) && solution[i+1] != nil {
			fixedParams[i] = solution[i+1]
		}
	}
	return h, fixedParams, true, nil
}

// mergeFixedParamAssignments merges parameter values fixed at a recursive
// coefficient step into the global assignment slice.
//
// Returns:
//   - newlyFixed: assignments that were newly fixed at this merge (others nil)
//   - ok: false iff a conflicting assignment was detected.
func mergeFixedParamAssignments(current, fixed []*RationalFunc) ([]*RationalFunc, bool) {
	if len(current) == 0 {
		return nil, true
	}
	newlyFixed := make([]*RationalFunc, len(current))
	for i := 0; i < len(current) && i < len(fixed); i++ {
		fp := fixed[i]
		if fp == nil {
			continue
		}
		if current[i] == nil {
			current[i] = fp
			newlyFixed[i] = fp
			continue
		}
		if !current[i].Sub(fp).Simplify().IsZero() {
			return nil, false
		}
	}
	return newlyFixed, true
}

// updateConstraints updates the RHS polynomials when parameters are fixed.
//
// When solving for coefficient hⱼ fixes parameter cᵢ = vᵢ, we need to:
// 1. Move cᵢ's contribution from parametric to non-parametric RHS: g' = g + vᵢ·wᵢ
// 2. Remove wᵢ from the parametric list (or set to zero)
//
// Parameters:
//   - g: Current non-parametric RHS polynomial
//   - wList: Current parametric term polynomials
//   - fixedParams: Values for each fixed parameter (nil if not yet fixed)
//
// Returns:
//   - Updated g (with fixed parameter contributions absorbed)
//   - Updated wList (with fixed parameters zeroed out)
func updateConstraints(g *PolyOverField, wList []*PolyOverField, fixedParams []*RationalFunc) (*PolyOverField, []*PolyOverField) {
	if g == nil {
		g = NewPolyOverFieldZero()
	}

	newG := g
	newW := make([]*PolyOverField, len(wList))
	copy(newW, wList)

	for i, fixed := range fixedParams {
		if fixed == nil || fixed.IsZero() {
			// Parameter not fixed or is zero - no change needed
			continue
		}

		if i >= len(wList) {
			continue
		}

		wi := wList[i]
		if wi == nil || wi.IsZero() {
			continue
		}

		// Absorb contribution: g' = g + fixed·wᵢ
		contribution := wi.Mul(NewPolyOverFieldConst(fixed))
		newG = newG.Add(contribution)

		// Zero out this parametric term (it's now absorbed)
		newW[i] = NewPolyOverFieldZero()
	}

	return newG, newW
}

// rdeHasConstantBaseCoefficients proves that Corollary 6.3.1 applies.
// Parameters are allowed, but generators with nonzero derivation are not.
func rdeHasConstantBaseCoefficients(a, b, c *PolyOverField, D *DiffOperator, variable string) bool {
	if D == nil || D.VarDeriv[variable] == nil || !D.VarDeriv[variable].IsOne() {
		return false
	}
	for _, p := range []*PolyOverField{a, b, c} {
		if p.Const != nil && !primitiveCancellationStaticCoeffVars(p.Const, D, variable) {
			return false
		}
		for term := p.Head; term != nil; term = term.Next {
			if !primitiveCancellationStaticCoeffVars(term.Coeff, D, variable) {
				return false
			}
		}
	}
	return true
}
