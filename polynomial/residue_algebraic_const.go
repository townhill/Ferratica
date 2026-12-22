package polynomial

import (
	"fmt"
	"math/big"
)

// AlgebraicResidueResult represents the result of residue computation
// where residues may lie in an algebraic extension of ℚ.
type AlgebraicResidueResult struct {
	// LogParts contains the computed log terms, possibly with AlgebraicCoeff
	LogParts []LogPart
	// IsElementary indicates if the integral is elementary
	IsElementary bool
}

// ResidueReduceWithAlgebraicConstants performs Rothstein-Trager residue
// computation where residues may lie in an algebraic extension of ℚ.
//
// When the field has algebraic constants (e.g., √2), the resultant
// Res_t(a, D - z·b) is factored over ℚ(α), and residues are computed
// as elements of the algebraic constant field.
//
// This handles integrals like:
//
//	∫ exp(x*√2) dx = exp(x*√2) / √2
//
// where the residue 1/√2 is an algebraic constant.
func ResidueReduceWithAlgebraicConstants(
	num, den *PolyOverField,
	D *DiffOperator,
	field *DifferentialField,
) (*AlgebraicResidueResult, error) {
	if field == nil || !field.HasAlgebraicConstants() {
		// No algebraic constants - use standard residue reduction
		logParts, isElem, err := ResidueReduce(num, den, D)
		if err != nil {
			return nil, err
		}
		return &AlgebraicResidueResult{
			LogParts:     logParts,
			IsElementary: isElem,
		}, nil
	}

	// Get the constant field specification
	constField := field.ConstField
	if constField == nil || len(constField.AlgebraicConstants) == 0 {
		// Fallback to standard
		logParts, isElem, err := ResidueReduce(num, den, D)
		if err != nil {
			return nil, err
		}
		return &AlgebraicResidueResult{
			LogParts:     logParts,
			IsElementary: isElem,
		}, nil
	}

	// For now, handle the single algebraic constant case
	algConst := constField.AlgebraicConstants[0]
	if algConst == nil || algConst.MinimalPoly == nil {
		// Fallback
		logParts, isElem, err := ResidueReduce(num, den, D)
		if err != nil {
			return nil, err
		}
		return &AlgebraicResidueResult{
			LogParts:     logParts,
			IsElementary: isElem,
		}, nil
	}

	// Standard Rothstein-Trager setup
	_, a, err := PolyDivide(num, den)
	if err != nil {
		return nil, fmt.Errorf("ResidueReduceWithAlgebraicConstants: division failed: %w", err)
	}

	if a.IsZero() {
		return &AlgebraicResidueResult{
			LogParts:     nil,
			IsElementary: true,
		}, nil
	}

	// Compute D(den)
	Dd, err := D.DerivPolyOverField(den)
	if err != nil {
		return nil, fmt.Errorf("ResidueReduceWithAlgebraicConstants: derivation failed: %w", err)
	}

	// Construct the resultant polynomial
	zVar := generateUniqueVarName(num, den, "z")
	zTerm := newTermMV(NewPolyConst(big.NewRat(1, 1)), 1, nil)
	zPolyMV := &PolyMV{
		Var:   zVar,
		Head:  zTerm,
		Const: nil,
	}
	zRatFunc := &RationalFunc{
		Num: zPolyMV,
		Den: NewPolyConst(big.NewRat(1, 1)),
	}
	zPoly := NewPolyOverFieldConst(zRatFunc)
	term := Dd.Mul(zPoly)
	poly := a.Sub(term)

	// Compute subresultant PRS
	prs, err := SubresultantPRS(den, poly)
	if err != nil {
		prs, err = SubresultantPRSIntegralDomain(den, poly, zVar)
		if err != nil {
			return nil, fmt.Errorf("ResidueReduceWithAlgebraicConstants: subresultant PRS failed: %w", err)
		}
	}

	// Get the resultant
	var r *PolyOverField
	for i := len(prs) - 1; i >= 0; i-- {
		if !prs[i].IsZero() {
			r = prs[i]
			break
		}
	}

	if r == nil {
		return nil, fmt.Errorf("ResidueReduceWithAlgebraicConstants: empty PRS")
	}

	// Convert to polynomial in z
	r_z, err := convertToZPoly(r, zVar)
	if err != nil {
		return nil, fmt.Errorf("ResidueReduceWithAlgebraicConstants: conversion failed: %w", err)
	}

	// Try to factor the resultant over the algebraic constant field
	// For now, we look for linear factors that might have algebraic constant roots
	logParts, foundAlgebraic := tryFactorOverAlgebraicConstants(r_z, den, a, Dd, algConst, zVar, D, field)

	if foundAlgebraic {
		return &AlgebraicResidueResult{
			LogParts:     logParts,
			IsElementary: true,
		}, nil
	}

	// Fallback to standard processing
	r_n, r_s, err := SplitFactor(r_z, D)
	if err != nil {
		return nil, fmt.Errorf("ResidueReduceWithAlgebraicConstants: SplitFactor failed: %w", err)
	}

	sqFactors, err := Squarefree(r_s)
	if err != nil {
		return nil, fmt.Errorf("ResidueReduceWithAlgebraicConstants: Squarefree failed: %w", err)
	}

	var standardLogParts []LogPart
	for mult := 1; mult < len(sqFactors); mult++ {
		s_mult := sqFactors[mult]
		if s_mult.Degree() < 1 {
			continue
		}

		subFactors, err := FactorUnivariateQ(s_mult)
		if err != nil {
			standardLogParts = append(standardLogParts, LogPart{
				CoeffPoly: s_mult,
				ArgPoly:   den,
			})
			continue
		}

		for _, factor := range subFactors {
			if factor.Degree() < 1 {
				continue
			}
			standardLogParts = append(standardLogParts, LogPart{
				CoeffPoly: factor,
				ArgPoly:   den,
			})
		}
	}

	isElementary := r_n.Degree() == 0
	normalizedLogParts := splitLogPartContent(standardLogParts, D)

	return &AlgebraicResidueResult{
		LogParts:     normalizedLogParts,
		IsElementary: isElementary,
	}, nil
}

// tryFactorOverAlgebraicConstants attempts to find linear factors of the resultant
// whose roots are algebraic constants (elements of ℚ(α)).
//
// For example, if α² = 2 (so α = √2), and the resultant is z² - 2,
// then z = ±√2 = ±α, and we can express the residues as algebraic numbers.
func tryFactorOverAlgebraicConstants(
	resultant *PolyOverField,
	den, a, Dd *PolyOverField,
	algConst *AlgebraicNumber,
	zVar string,
	D *DiffOperator,
	field *DifferentialField,
) ([]LogPart, bool) {
	if resultant == nil || resultant.IsZero() || algConst == nil {
		return nil, false
	}

	minPoly := algConst.MinimalPoly
	if minPoly == nil {
		return nil, false
	}

	// Get degree
	deg := resultant.Degree()
	if deg < 1 {
		return nil, false
	}

	// Try factorization using FactorOverNumberField
	// Convert minPoly (PolyMV) to PolyOverField for factorization
	minPolyPOF := convertMinPolyMVToPOF(minPoly, minPoly.Var)
	if minPolyPOF != nil && minPolyPOF.Degree() == 2 {
		// The minimal polynomial variable becomes the algVar
		algVar := minPoly.Var
		if algVar == "" {
			algVar = "α"
		}

		factors, err := FactorOverNumberField(resultant, minPolyPOF, algVar, zVar)
		if err == nil && len(factors) > 1 {
			// Factorization succeeded! Extract LogParts from linear factors
			logParts := extractLogPartsFromFactors(factors, den, a, Dd, algConst, D)
			if len(logParts) > 0 {
				return logParts, true
			}
		}
	}

	// Fallback: Special case - degree 2 resultant of form z² - c
	if deg == 2 {
		lp, ok := tryQuadraticAlgebraicFactor(resultant, den, algConst, zVar, D)
		if ok {
			return lp, true
		}
	}

	// Fallback: Check if the resultant has ±α as roots by substituting
	alphaValue := algConst.Rep
	if alphaValue == nil {
		return nil, false
	}

	alphaRF := NewRationalFunc(alphaValue, polyOne)

	resAtAlpha := evaluatePolyOverFieldAtConstant(resultant, zVar, alphaRF)
	if resAtAlpha != nil && !resAtAlpha.IsZero() {
		negAlphaRF := alphaRF.Neg()
		resAtNegAlpha := evaluatePolyOverFieldAtConstant(resultant, zVar, negAlphaRF)
		if resAtNegAlpha != nil && !resAtNegAlpha.IsZero() {
			return nil, false
		}
	}

	logArg := computeLogArgumentForAlgebraicResidue(den, a, Dd, alphaRF, D)
	if logArg == nil || logArg.IsZero() {
		return nil, false
	}

	invAlpha := algConst.Inv()
	if invAlpha == nil {
		return []LogPart{{
			AlgebraicCoeff: algConst,
			ArgPoly:        logArg,
		}}, true
	}

	return []LogPart{{
		AlgebraicCoeff: invAlpha,
		ArgPoly:        logArg,
	}}, true
}

// convertMinPolyMVToPolyOverField converts a PolyMV to PolyOverField
func convertMinPolyMVToPOF(p *PolyMV, varName string) *PolyOverField {
	if p == nil || p.IsZero() {
		return NewPolyOverFieldZero()
	}

	result := NewPolyOverFieldZero()

	if p.Const != nil {
		result = result.Add(NewPolyOverFieldConst(NewRationalFunc(NewPolyConst(p.Const), polyOne)))
	}

	for t := p.Head; t != nil; t = t.Next {
		if t.Coeff != nil {
			coeffRat := NewRationalFunc(t.Coeff, polyOne)
			result = result.Add(NewPolyOverFieldMonomial(varName, coeffRat, t.Exp))
		}
	}

	return result
}

// extractLogPartsFromFactors builds LogParts from the linear factors found
func extractLogPartsFromFactors(
	factors []*PolyOverField,
	den, a, Dd *PolyOverField,
	algConst *AlgebraicNumber,
	D *DiffOperator,
) []LogPart {
	var logParts []LogPart

	for _, factor := range factors {
		if factor.Degree() != 1 {
			continue // Only process linear factors
		}

		// Linear factor: x - r where r is the root (residue)
		// Extract the root from the factor
		root := extractRootFromLinearFactor(factor)
		if root == nil {
			continue
		}

		// Compute log argument: gcd(den, a - root*Dd)
		logArg := computeLogArgumentForAlgebraicResidue(den, a, Dd, root, D)
		if logArg == nil || logArg.IsZero() {
			continue
		}

		// Create LogPart with the root as algebraic coefficient
		// The coefficient is the root value itself
		algNum := createAlgebraicNumberFromRationalFunc(root, algConst)

		logParts = append(logParts, LogPart{
			AlgebraicCoeff: algNum,
			ArgPoly:        logArg,
		})
	}

	return logParts
}

// extractRootFromLinearFactor extracts the root r from a linear factor (x - r)
func extractRootFromLinearFactor(factor *PolyOverField) *RationalFunc {
	if factor == nil || factor.Degree() != 1 {
		return nil
	}

	if factor.Const == nil {
		return NewRationalZero()
	}

	// a*x + b has the root -b/a. A factorization over a field may put its unit on any factor, so a
	// need not be 1 (Ferratica-uyla5).
	root := factor.Const.Neg()
	if lead := factor.LeadingCoeff(); lead != nil && !lead.IsOne() {
		return root.Div(lead)
	}
	return root
}

// createAlgebraicNumberFromRationalFunc creates an AlgebraicNumber from a RationalFunc
// that represents an element of the algebraic extension
func createAlgebraicNumberFromRationalFunc(rf *RationalFunc, baseAlgConst *AlgebraicNumber) *AlgebraicNumber {
	if rf == nil || baseAlgConst == nil {
		return nil
	}

	// Check if it's the same as the base algebraic constant
	if rf.Num != nil && baseAlgConst.Rep != nil {
		if polyMVEquals(rf.Num, baseAlgConst.Rep) {
			return baseAlgConst
		}
		// Check for negative
		if polyMVEquals(rf.Num.Neg(), baseAlgConst.Rep) {
			return NewAlgebraicNumber(baseAlgConst.MinimalPoly, baseAlgConst.Rep.Neg(), baseAlgConst.RootIndex)
		}
	}

	// Create a new algebraic number with the given representation
	return NewAlgebraicNumber(baseAlgConst.MinimalPoly, rf.Num, baseAlgConst.RootIndex)
}

// polyMVEquals checks if two PolyMVs are structurally equal
func polyMVEquals(a, b *PolyMV) bool {
	if a == nil && b == nil {
		return true
	}
	if a == nil || b == nil {
		return false
	}
	if a.IsZero() && b.IsZero() {
		return true
	}
	// Use string comparison as a simple equality check
	return a.String() == b.String()
}

// tryQuadraticAlgebraicFactor handles the case where resultant = z² - c
// and we have α² = c in our constant field.
func tryQuadraticAlgebraicFactor(
	resultant, den *PolyOverField,
	algConst *AlgebraicNumber,
	zVar string,
	D *DiffOperator,
) ([]LogPart, bool) {
	// Check if resultant = a*z² + c (no z term)
	lc := resultant.LeadingCoeff()
	cc := resultant.Const

	if lc == nil || cc == nil {
		return nil, false
	}

	// Check for linear term (should be absent for z² - c pattern)
	for t := resultant.Head; t != nil; t = t.Next {
		if t.Exp == 1 && t.Coeff != nil && !t.Coeff.IsZero() {
			return nil, false // Has linear term
		}
	}

	// Check if the constant term matches α²
	// α² = minPoly's constant term (for x² - c, constant is -c)
	minPoly := algConst.MinimalPoly
	if minPoly == nil || minPoly.Degree() != 2 {
		return nil, false
	}

	// Get the constant c from α² - c = 0, so α² = c
	minPolyConst := minPoly.Const
	if minPolyConst == nil {
		return nil, false
	}

	// The α² value is -constant of minimal poly (for x² - c, we have c = -const)
	alphaSq := new(big.Rat).Neg(minPolyConst)

	// Check if resultant's constant / leading coeff equals -α²
	// For az² - c = 0, roots are ±√(c/a)
	// We need c/a = α², i.e., cc/lc = -α² (since polynomial is az² + c = 0)
	if lc.IsZero() {
		return nil, false
	}

	ccVal, okC := rationalFuncAsRat(cc)
	lcVal, okL := rationalFuncAsRat(lc)
	if !okC || !okL {
		return nil, false
	}

	ratio := new(big.Rat).Quo(ccVal, lcVal)
	negAlphaSq := new(big.Rat).Neg(alphaSq)

	if ratio.Cmp(negAlphaSq) != 0 {
		return nil, false
	}

	// Match! The roots are ±α
	// For positive root α: residue is α
	// Create LogPart with the denominator as the log argument

	return []LogPart{{
		AlgebraicCoeff: algConst,
		ArgPoly:        den,
	}}, true
}

// evaluatePolyOverFieldAtConstant evaluates a PolyOverField p(z) at z = value.
func evaluatePolyOverFieldAtConstant(p *PolyOverField, zVar string, value *RationalFunc) *RationalFunc {
	if p == nil || p.IsZero() {
		return rationalZero
	}

	if p.Var != zVar {
		// p doesn't depend on z
		if p.Const != nil {
			return p.Const
		}
		return rationalZero
	}

	// Horner's method: p(z) = a_n*z^n + ... + a_1*z + a_0
	result := rationalZero

	// Collect terms
	terms := make(map[int]*RationalFunc)
	maxExp := 0

	for t := p.Head; t != nil; t = t.Next {
		if t.Coeff != nil && !t.Coeff.IsZero() {
			terms[t.Exp] = t.Coeff
			if t.Exp > maxExp {
				maxExp = t.Exp
			}
		}
	}

	if p.Const != nil && !p.Const.IsZero() {
		terms[0] = p.Const
	}

	// Horner's method
	for exp := maxExp; exp >= 0; exp-- {
		coeff := terms[exp]
		if coeff == nil {
			coeff = rationalZero
		}
		result = result.Mul(value).Add(coeff)
	}

	return result.Simplify()
}

// computeLogArgumentForAlgebraicResidue computes the log argument
// when the residue is an algebraic constant.
// This is gcd(den, a - α*Dd) where α is the residue.
func computeLogArgumentForAlgebraicResidue(
	den, a, Dd *PolyOverField,
	alpha *RationalFunc,
	D *DiffOperator,
) *PolyOverField {
	// Compute a - α*Dd
	alphaDd := Dd.Mul(NewPolyOverFieldConst(alpha))
	polyAtAlpha := a.Sub(alphaDd)

	// Compute gcd(den, polyAtAlpha)
	gcdResult, err := PolyGCD(den, polyAtAlpha)
	if err != nil || gcdResult == nil || gcdResult.IsZero() {
		// Fallback to denominator
		return den
	}

	if gcdResult.Degree() > 0 {
		return gcdResult
	}

	return den
}

// IntegrateWithAlgebraicConstants integrates a rational function in a field
// with algebraic constants, returning a result with algebraic coefficients.
func IntegrateWithAlgebraicConstants(
	num, den *PolyOverField,
	field *DifferentialField,
) (*IntegrationResult, error) {
	if field == nil || !field.HasAlgebraicConstants() {
		// Use standard integration
		return Integrate(num, den, field)
	}

	// Perform Hermite reduction first
	gNum, gDen, hNum, hDen, err := HermiteReduce(num, den, field.DerivOp)
	if err != nil {
		return nil, err
	}

	result := &IntegrationResult{
		RationalPartNum:   gNum,
		RationalPartDen:   gDen,
		IsElementary:      true,
		LogParts:          nil,
		NonElementaryPart: nil,
	}

	// If no simple pole part, we're done
	hRat, _ := polyOverFieldFracToRationalFuncMultivariate(hNum, hDen)
	if hRat == nil || hRat.IsZero() || (hDen != nil && hDen.IsOne()) {
		return result, nil
	}

	// Use algebraic residue reduction
	residueResult, err := ResidueReduceWithAlgebraicConstants(hNum, hDen, field.DerivOp, field)
	if err != nil {
		return nil, err
	}

	result.LogParts = residueResult.LogParts
	result.IsElementary = residueResult.IsElementary

	return result, nil
}
