package polynomial

import (
	"errors"
	"fmt"
	"math"
	"math/big"
)

// RdeBoundDegreeResult holds the result of a degree bound computation.
type RdeBoundDegreeResult struct {
	Bound      int  // Upper bound on deg(q) for solutions q of aDq + bq = c
	IsInfinite bool // True if no finite bound exists (bound should be ignored)
	NoSolution bool // True if we can determine there's no solution
}

// RdeBoundDegreeBase computes an upper bound on deg(q) for solutions q ∈ k[t]
// of the equation a*dq/dt + b*q = c where D = d/dt (the base case).
//
// From Bronstein page 199, Corollary 6.3.1:
// Let a, b, q ∈ k[t] with a ≠ 0 and deg(q) > 0. Then:
// (i) If deg(b) > deg(a) - 1, then deg(a*Dq + b*q) = deg(b) + deg(q).
// (ii) If deg(b) < deg(a) - 1, then deg(a*Dq + b*q) = deg(a) + deg(q) - 1.
// (iii) If deg(b) = deg(a) - 1, then either deg(a*Dq + b*q) = deg(b) + deg(q), or
//
//	-lc(b)/lc(a) = deg(q).
//
// This gives bounds on deg(q) given deg(c).
func RdeBoundDegreeBase(a, b, c *PolyOverField) *RdeBoundDegreeResult {
	a = normalizePolyOverFieldInput(a)
	b = normalizePolyOverFieldInput(b)
	c = normalizePolyOverFieldInput(c)

	if a.IsZero() {
		return &RdeBoundDegreeResult{NoSolution: true}
	}

	da := a.Degree()
	db := b.Degree()
	dc := c.Degree()

	// Initial bound from the general formula
	// n = max(0, dc - max(db, da - 1))
	maxBD := db
	if da-1 > maxBD {
		maxBD = da - 1
	}
	n := dc - maxBD
	if n < 0 {
		n = 0
	}

	// Check for possible cancellation case: deg(b) = deg(a) - 1
	if db == da-1 {
		// Possible cancellation: m = -lc(b)/lc(a). Compute it as
		// π∞((-b*t)/a) using ValueAtInfinity.
		tVar := a.Var
		if tVar == "" {
			tVar = b.Var
		}
		if tVar != "" {
			mCandidate, err := ValueAtInfinityPolyOverField(b.Neg().Mul(NewPolyOverFieldVar(tVar)), a)
			if err == nil {
				// Check if m is a non-negative integer
				if mInt, ok := tryNonNegativeInteger(mCandidate); ok {
					// The bound could be max(n, m)
					if mInt > n {
						n = mInt
					}
					// Also check if dc - db could work
					altBound := dc - db
					if altBound > n {
						n = altBound
					}
				}
			}
		}
	}

	return &RdeBoundDegreeResult{Bound: n}
}

// RdeBoundDegreePrim computes an upper bound on deg(q) for solutions q ∈ k[t]
// of the equation a*Dq + b*q = c where t is a primitive monomial over k
// (i.e., Dt = η ∈ k).
//
// SOURCE. Bronstein, Symbolic Integration I, RdeBoundDegreePrim, printed p.198
// (Bronstein/Images/Chapter 6/page_214.png), with Lemma 6.3.3:
//
//	if d_b > d_a then n <- max(0, d_c - d_b) else n <- max(0, d_c - d_a + 1)
//	if d_b = d_a - 1: alpha <- -lc(b)/lc(a); if alpha = m*Dt + Dz, z in k, m in Z: n <- max(n, m)
//	if d_b = d_a:     alpha <- -lc(b)/lc(a); if alpha = Dz/z, z in k*:
//	                     beta <- -lc(a*Dz + b*z)/(z*lc(a))
//	                     if beta = m*Dt + Dw, w in k, m in Z: n <- max(n, m)
//
// The function delegates to the Chapter 6 driver's degreeBound (rde_driver.go), whose
// limited-integration and logarithmic-derivative tests are decisions in k. It used to test
// alpha = m*eta + Du/u in BOTH branches (the hyperexponential test of p.200), which misses
// alpha = m*Dt + Dz with Dz not a logarithmic derivative: a = t, b = -(3/x+1)t, c = -(x+1)t^2 over
// t = log(x) returned 2 although q = t^3 + x*t^2 solves it (Ferratica-0y53q.9, review
// finding D9(a)).
//
// A test the coefficient field cannot decide makes the bound unproved: it is returned as an error
// wrapping ErrRischDEUndecided, never as a finite bound (CLAUDE.md: declining is not a proof).
func RdeBoundDegreePrim(a, b, c *PolyOverField, D *DiffOperator, fieldVar string) (*RdeBoundDegreeResult, error) {
	return rdeBoundDegreePrimWithField(a, b, c, D, fieldVar, nil)
}

func rdeBoundDegreePrimWithField(a, b, c *PolyOverField, D *DiffOperator, fieldVar string, field *DifferentialField) (*RdeBoundDegreeResult, error) {
	a = normalizePolyOverFieldInput(a)
	b = normalizePolyOverFieldInput(b)
	c = normalizePolyOverFieldInput(c)

	if a.IsZero() {
		return &RdeBoundDegreeResult{NoSolution: true}, nil
	}
	d, err := newRDEDriverForStep(D, field, fieldVar)
	if err != nil {
		return nil, fmt.Errorf("RdeBoundDegreePrim: %w", err)
	}
	if d.info.Type != MonomialTypePrimitive {
		return nil, fmt.Errorf("RdeBoundDegreePrim: %s is not a primitive monomial (type %v)", fieldVar, d.info.Type)
	}
	n, err := d.degreeBound(d.reduce(a), d.reduce(b), d.reduce(c))
	if err != nil {
		if errors.Is(err, ErrRischDEUndecided) || errors.Is(err, errRischDEAlgebraicCoefficientField) {
			return nil, fmt.Errorf("RdeBoundDegreePrim: %w", err)
		}
		return nil, fmt.Errorf("%w: RdeBoundDegreePrim: %v", ErrRischDEUndecided, err)
	}
	if !d.decided() {
		return nil, rdeUndecidedError("RdeBoundDegreePrim: %s", d.reason())
	}
	return &RdeBoundDegreeResult{Bound: n}, nil
}

// RdeBoundDegreeExp computes an upper bound on deg(q) for solutions q ∈ k[t]
// of the equation a*Dq + b*q = c where t is a hyperexponential monomial over k
// (i.e., Dt/t = η ∈ k).
//
// From Lemma 6.3.1 in Bronstein:
// For hyperexponential case (δ(t) = 1), the degree bounds follow similar patterns
// but with adjustments for the monomial type.
func RdeBoundDegreeExp(a, b, c *PolyOverField, D *DiffOperator, fieldVar string) (*RdeBoundDegreeResult, error) {
	a = normalizePolyOverFieldInput(a)
	b = normalizePolyOverFieldInput(b)
	c = normalizePolyOverFieldInput(c)

	if a.IsZero() {
		return &RdeBoundDegreeResult{NoSolution: true}, nil
	}

	da := a.Degree()
	db := b.Degree()
	dc := c.Degree()

	// For hyperexponential, δ(t) = 1
	// From Lemma 6.3.1:
	// (i) If deg(b) > deg(a) + max(0, δ(t) - 1) = deg(a), then deg(q) ∈ {0, deg(c) - deg(b)}
	// (ii) If deg(b) < deg(a) + δ(t) - 1 = deg(a) and δ(t) ≥ 2, N/A for hyperexp
	// (iii) If δ(t) ≥ 1 and deg(b) = deg(a) + δ(t) - 1 = deg(a), then either
	//       deg(aDq + bq) = deg(b) + deg(q) or -lc(b)/lc(a) = π∞(Dq/(qt^{δ(t)-1}))

	var n int
	if db > da {
		// Case (i)
		n = max(0, dc-db)
	} else if db == da {
		// Case (iii) - possible cancellation
		n = max(0, dc-db)

		lcA := a.LeadingCoeff()
		lcB := b.LeadingCoeff()

		if !lcA.IsZero() && !lcB.IsZero() {
			// Cancellation condition (Bronstein Lemma 6.3.4):
			//   -lc(b)/lc(a) = m*lambda + Du/u
			// with m >= 0 integer.
			negLcB := lcB.Neg()
			alpha := negLcB.Div(lcA)

			// Get λ = Dt/t
			lambda, err := LambdaT(D, fieldVar)
			if err != nil {
				return nil, err
			}

			m, found, undecidable := primitiveCancellationIndex(alpha, lambda, D)
			if undecidable {
				// Over a parametric constant field the residue analysis cannot factor the
				// denominators. A specialization that admits no m >= 0 proves none exists
				// over K either (hyperexpCancellationRefutedBySpecialization), and then the
				// bound is exact without it. Otherwise the index stays unknown.
				if !hyperexpCancellationRefutedBySpecialization(alpha, lambda, D, fieldVar) {
					return RdeBoundDegreeInfinity(), nil
				}
				found = false
			}
			if found {
				n = max(n, m)
			}
		}
	} else {
		// db < da
		n = max(0, dc-da)
	}

	return &RdeBoundDegreeResult{Bound: n}, nil
}

// RdeBoundDegreeNonlinear computes an upper bound on deg(q) for solutions q ∈ k[t]
// of the equation a*Dq + b*q = c where t is a nonlinear monomial over k
// (i.e., δ(t) ≥ 2).
func RdeBoundDegreeNonlinear(a, b, c *PolyOverField, D *DiffOperator, fieldVar string, delta int) (*RdeBoundDegreeResult, error) {
	a = normalizePolyOverFieldInput(a)
	b = normalizePolyOverFieldInput(b)
	c = normalizePolyOverFieldInput(c)

	if a.IsZero() {
		return &RdeBoundDegreeResult{NoSolution: true}, nil
	}

	da := a.Degree()
	db := b.Degree()
	dc := c.Degree()

	// From Lemma 6.3.1 with δ(t) ≥ 2:
	// (i) If deg(b) > deg(a) + max(0, δ(t) - 1) = deg(a) + δ(t) - 1
	// (ii) If t is nonlinear and deg(b) < deg(a) + δ(t) - 1
	// (iii) If δ(t) ≥ 1 and deg(b) = deg(a) + δ(t) - 1

	threshold := da + delta - 1

	var n int
	if db > threshold {
		// Case (i)
		n = max(0, dc-db)
	} else if db < threshold {
		// Case (ii) - nonlinear case
		n = max(0, dc-da-delta+1)
	} else {
		// db == threshold, case (iii)
		n = max(0, dc-db)

		// Check for cancellation
		lcA := a.LeadingCoeff()
		lcB := b.LeadingCoeff()

		if !lcA.IsZero() && !lcB.IsZero() {
			negLcB := lcB.Neg()
			ratio := negLcB.Div(lcA)

			// λ = lc(Dt), the leading coefficient of Dt as a polynomial in t: Bronstein p.201,
			// RdeBoundDegreeNonLinear ("λ ← lc(Dt)", then m ← -lc(b)/(λ lc(a)) and, when m ∈ Z,
			// n ← max(0, m, d_c - d_b)), with Lemma 6.3.5 on the same page. LambdaT is NOT that
			// quantity for a hyperbolic tangent: it returns Dt/(1 - t²) = η while lc(Dt) = -η, so
			// a genuine cancellation index m came out as -m and was rejected; and it returns nil
			// for a general nonlinear monomial (Ferratica-uwzps). When Dt is missing or is
			// not a polynomial in t there is no λ, and the bound is left without the adjustment.
			var lambda *RationalFunc
			if D != nil {
				if lc, lerr := rdeLeadingCoefficientOfDt(D, fieldVar); lerr == nil {
					lambda = lc
				}
			}

			if lambda != nil && !lambda.IsZero() {
				lambdaRatio := ratio.Div(lambda).Simplify()
				if m, ok := tryNonNegativeInteger(lambdaRatio); ok && m > 0 {
					n = max(n, m)
				}
			}
		}
	}

	return &RdeBoundDegreeResult{Bound: n}, nil
}

// RdeBoundDegree computes an upper bound on deg(q) for solutions q ∈ k[t]
// of the equation a*Dq + b*q = c, automatically detecting the monomial type.
func RdeBoundDegree(a, b, c *PolyOverField, D *DiffOperator, fieldVar string) (*RdeBoundDegreeResult, error) {
	if D == nil {
		// Base case: D = d/dt
		return RdeBoundDegreeBase(a, b, c), nil
	}

	info, err := AnalyzeMonomial(D, fieldVar)
	if err != nil {
		return nil, err
	}

	switch info.Type {
	case MonomialTypePrimitive:
		return RdeBoundDegreePrim(a, b, c, D, fieldVar)
	case MonomialTypeHyperexponential:
		return RdeBoundDegreeExp(a, b, c, D, fieldVar)
	case MonomialTypeHypertangent, MonomialTypeNonlinear:
		return RdeBoundDegreeNonlinear(a, b, c, D, fieldVar, info.Delta)
	default:
		return nil, fmt.Errorf("RdeBoundDegree: unknown monomial type")
	}
}

// ParametricRdeBoundDegree computes degree bounds for the parametric Risch DE.
// This handles equations of the form a*Dq + b*q = c where we want bounds
// that work for parametric families of solutions.
func ParametricRdeBoundDegree(a, b *PolyOverField, cList []*PolyOverField, D *DiffOperator, fieldVar string) (int, error) {
	// Find the maximum degree among all c polynomials
	maxDegC := -1
	for _, c := range cList {
		if c != nil {
			deg := c.Degree()
			if deg > maxDegC {
				maxDegC = deg
			}
		}
	}

	if maxDegC < 0 {
		return 0, nil
	}

	// Create a dummy c with the maximum degree
	// We use a simple monomial for the degree computation
	var dummyC *PolyOverField
	if maxDegC == 0 {
		dummyC = NewPolyOverFieldConst(rationalOne)
	} else {
		dummyC = NewPolyOverFieldMonomial(fieldVar, rationalOne, maxDegC)
	}

	result, err := RdeBoundDegree(a, b, dummyC, D, fieldVar)
	if err != nil {
		return 0, err
	}

	if result.NoSolution {
		return -1, nil
	}
	if result.IsInfinite {
		// No finite algebraic bound is known in this branch.
		// Callers should choose a controlled fallback strategy.
		return -1, nil
	}

	return result.Bound, nil
}

// max returns the maximum of two integers.
func max(a, b int) int {
	if a > b {
		return a
	}
	return b
}

// InfinityBound represents +∞ for degree bounds.
const InfinityBound = math.MaxInt32

// RdeBoundDegreeInfinity returns a result indicating an infinite bound
// (no restriction on degree).
func RdeBoundDegreeInfinity() *RdeBoundDegreeResult {
	return &RdeBoundDegreeResult{
		Bound:      InfinityBound,
		IsInfinite: true,
	}
}

// RationalFuncIsInteger checks if a rational function represents an integer constant.
// Returns the integer value and true if it is, 0 and false otherwise.
func RationalFuncIsInteger(r *RationalFunc) (int, bool) {
	if r == nil {
		return 0, false
	}
	rat, ok := rationalFuncAsRat(r)
	if !ok {
		return 0, false
	}
	if !rat.IsInt() {
		return 0, false
	}
	num := rat.Num()
	if !num.IsInt64() {
		return 0, false
	}
	return int(num.Int64()), true
}

// RationalFuncIsNonNegativeInteger checks if a rational function represents
// a non-negative integer constant.
func RationalFuncIsNonNegativeInteger(r *RationalFunc) (int, bool) {
	n, ok := RationalFuncIsInteger(r)
	if !ok || n < 0 {
		return 0, false
	}
	return n, true
}

func tryNonNegativeInteger(r *RationalFunc) (int, bool) {
	if r == nil {
		return 0, false
	}
	return RationalFuncIsNonNegativeInteger(r.Simplify())
}

// primitiveCancellationIndex attempts to identify m >= 0 such that
// alpha = m*eta + Du/u (primitive cancellation condition).
//
// Returns:
//   - (m, true, false): a valid cancellation index was found.
//   - (_, false, false): no cancellation index in the supported decision subset.
//   - (_, false, true): undecidable in the current implementation subset;
//     callers should conservatively use an infinite degree bound.
func primitiveCancellationIndex(alpha, eta *RationalFunc, D *DiffOperator) (int, bool, bool) {
	if alpha == nil {
		return 0, false, false
	}

	best := -1
	etaIsRadicalLogDerivative := false
	if eta != nil && !eta.IsZero() {
		if _, _, ok := IsDerivativeOfLogRadical(eta, D); ok {
			etaIsRadicalLogDerivative = true
		}
	}

	// Fast exact case: alpha itself is a logarithmic derivative (m = 0).
	if _, ok := IsDerivativeOfLog(alpha, D); ok {
		best = max(best, 0)
	}

	// Base-case simplification α = m (covers D=d/dt, η=1).
	if m, ok := tryNonNegativeInteger(alpha); ok {
		best = max(best, m)
	}

	if eta == nil || eta.IsZero() {
		if best >= 0 {
			return best, true, false
		}
		// alpha = Du/u decision is complete only for currently supported base-case
		// logarithmic-derivative recognition.
		if _, ok := IsDerivativeOfLog(alpha, D); ok {
			return 0, true, false
		}
		if IsConstantWithDerivation(alpha, D) {
			return 0, false, false
		}
		return 0, false, true
	}

	// Direct multiple α = m*η.
	if m, ok := tryNonNegativeInteger(alpha.Div(eta).Simplify()); ok {
		best = max(best, m)
	}

	// Try direct decomposition checker.
	if _, m, ok := IsDerivativeOfLogPlusMultiple(alpha, eta, D); ok && m >= 0 {
		rem := alpha.Sub(NewRationalFuncFromInt(m).Mul(eta)).Simplify()
		if _, logOK := IsDerivativeOfLog(rem, D); logOK || rem.IsZero() {
			best = max(best, m)
		}
	}

	// Exact polynomial-part constraint in the rational-base setting:
	// if alpha - m*eta has a nonzero polynomial part, it cannot be Du/u.
	mPoly, hasPolyCandidate, polyImpossible, polyAnalyzed := primitiveCancellationCandidateFromPolynomialPart(alpha, eta, D)
	if polyImpossible {
		return 0, false, false
	}
	if hasPolyCandidate {
		rem := alpha.Sub(NewRationalFuncFromInt(mPoly).Mul(eta)).Simplify()
		if _, ok := IsDerivativeOfLog(rem, D); ok || rem.IsZero() {
			best = max(best, mPoly)
		} else {
			return 0, false, false
		}
	}

	if best >= 0 {
		// If eta is the logarithmic derivative of a k-radical, then from one valid
		// m we get infinitely many valid non-negative shifts.
		if etaIsRadicalLogDerivative {
			return 0, false, true
		}
		return best, true, false
	}

	// Residue-congruence decision in the rational-base/simple-pole subset.
	if mResidue, foundResidue, decisiveResidue := primitiveCancellationResidueCongruence(alpha, eta, D); decisiveResidue {
		if foundResidue {
			best = max(best, mResidue)
			if etaIsRadicalLogDerivative {
				return 0, false, true
			}
			return best, true, false
		}
		return 0, false, false
	}

	// If both alpha and eta are constants, non-integer ratios exclude cancellation.
	if IsConstantWithDerivation(alpha, D) && IsConstantWithDerivation(eta, D) {
		return 0, false, false
	}

	// In the analyzed rational-base mode, lack of a candidate is currently undecidable
	// without full residue-congruence solving in the coefficient field.
	if polyAnalyzed {
		return 0, false, true
	}

	// Otherwise we cannot decide in full generality yet.
	return 0, false, true
}

// primitiveCancellationCandidateFromPolynomialPart tries to derive a unique
// non-negative integer m from the polynomial-part condition:
//
//	polynomial_part(alpha - m*eta) = 0.
//
// This is exact in the univariate base-rational setting.
//
// Returns:
//   - (m, true, false, true): unique candidate m was derived.
//   - (_, false, true, true): impossible (no m can satisfy polynomial-part condition).
//   - (_, false, false, true): analyzed, but unconstrained by polynomial part.
//   - (_, false, false, false): analysis mode not applicable.
func primitiveCancellationCandidateFromPolynomialPart(alpha, eta *RationalFunc, D *DiffOperator) (int, bool, bool, bool) {
	baseVar := findBaseVar(D)
	if baseVar == "" {
		return 0, false, false, false
	}
	if !primitiveCancellationStaticCoeffVars(alpha, D, baseVar) ||
		!primitiveCancellationStaticCoeffVars(eta, D, baseVar) {
		return 0, false, false, false
	}

	alphaNum, err := PolyMVToPolyOverFieldSafe(alpha.Num, baseVar)
	if err != nil {
		return 0, false, false, false
	}
	alphaDen, err := PolyMVToPolyOverFieldSafe(alpha.Den, baseVar)
	if err != nil {
		return 0, false, false, false
	}
	etaNum, err := PolyMVToPolyOverFieldSafe(eta.Num, baseVar)
	if err != nil {
		return 0, false, false, false
	}
	etaDen, err := PolyMVToPolyOverFieldSafe(eta.Den, baseVar)
	if err != nil {
		return 0, false, false, false
	}

	alphaNum = normalizePolyOverFieldInput(alphaNum)
	alphaDen = normalizePolyOverFieldInput(alphaDen)
	etaNum = normalizePolyOverFieldInput(etaNum)
	etaDen = normalizePolyOverFieldInput(etaDen)

	if alphaDen.IsZero() || etaDen.IsZero() {
		return 0, false, false, false
	}

	qAlpha, _, err := PolyDivide(alphaNum, alphaDen)
	if err != nil {
		return 0, false, false, false
	}
	qEta, _, err := PolyDivide(etaNum, etaDen)
	if err != nil {
		return 0, false, false, false
	}
	qAlpha = normalizePolyOverFieldInput(qAlpha)
	qEta = normalizePolyOverFieldInput(qEta)

	// No polynomial part in eta: either alpha already has none (unconstrained)
	// or impossible to cancel alpha's polynomial part.
	if qEta.IsZero() {
		if qAlpha.IsZero() {
			return 0, false, false, true
		}
		return 0, false, true, true
	}

	maxDeg := max(qAlpha.Degree(), qEta.Degree())
	candidate := -1
	for deg := 0; deg <= maxDeg; deg++ {
		aCoeff := getCoeffAtDegree(qAlpha, deg)
		eCoeff := getCoeffAtDegree(qEta, deg)
		if eCoeff.IsZero() {
			if !aCoeff.IsZero() {
				return 0, false, true, true
			}
			continue
		}
		ratio := aCoeff.Div(eCoeff).Simplify()
		mInt, ok := tryNonNegativeInteger(ratio)
		if !ok {
			return 0, false, true, true
		}
		if candidate < 0 {
			candidate = mInt
			continue
		}
		if candidate != mInt {
			return 0, false, true, true
		}
	}

	if candidate < 0 {
		return 0, false, false, true
	}

	// Defensive consistency check: qAlpha == candidate * qEta.
	scaledEta := qEta.Mul(NewPolyOverFieldConst(NewRationalFuncFromInt(candidate)))
	if !normalizePolyOverFieldInput(qAlpha.Sub(scaledEta)).IsZero() {
		return 0, false, true, true
	}

	return candidate, true, false, true
}

func primitiveCancellationStaticCoeffVars(r *RationalFunc, D *DiffOperator, baseVar string) bool {
	if r == nil {
		return false
	}
	check := func(p *PolyMV) bool {
		for _, v := range collectPolyVariables(p) {
			if v == baseVar {
				continue
			}
			dv, ok := D.VarDeriv[v]
			if ok && dv != nil && !dv.IsZero() {
				return false
			}
		}
		return true
	}
	return check(r.Num) && check(r.Den)
}

// primitiveCancellationResidueCongruence decides alpha = m*eta + Du/u in the
// univariate rational-base subset where both alpha and eta are proper rational
// functions with squarefree denominators over Q (not necessarily split).
//
// For each irreducible denominator factor p, residues are handled in Q[x]/(p):
//
//	rho_f,p = (num(f) * (den(f)')^{-1}) mod p.
//
// The condition rho_alpha,p - m*rho_eta,p ∈ Z is translated into:
//   - vanishing of all non-constant basis coefficients,
//   - integrality congruence on the constant coefficient.
//
// It returns (m,true,true) when a non-negative integer m is found,
// (0,false,true) when no such m exists in this subset,
// and (_,_,false) when the subset assumptions are not met.
func primitiveCancellationResidueCongruence(alpha, eta *RationalFunc, D *DiffOperator) (int, bool, bool) {
	baseVar := findBaseVar(D)
	if baseVar == "" {
		return 0, false, false
	}
	if !primitiveCancellationStaticCoeffVars(alpha, D, baseVar) ||
		!primitiveCancellationStaticCoeffVars(eta, D, baseVar) {
		return 0, false, false
	}

	alphaNum, alphaDen, ok := primitiveCancellationReducedUnivariate(alpha, baseVar)
	if !ok {
		return 0, false, false
	}
	etaNum, etaDen, ok := primitiveCancellationReducedUnivariate(eta, baseVar)
	if !ok {
		return 0, false, false
	}
	// Residue-congruence path is for residue-only (proper fraction) conditions.
	if alphaNum.Degree() >= alphaDen.Degree() || etaNum.Degree() >= etaDen.Degree() {
		return 0, false, false
	}

	if !primitiveCancellationSquarefreeDen(alphaDen) || !primitiveCancellationSquarefreeDen(etaDen) {
		return 0, false, false
	}

	factors, ok := primitiveCancellationUnionIrreducibleFactors(alphaDen, etaDen)
	if !ok {
		return 0, false, false
	}

	curRem := big.NewInt(0)
	curMod := big.NewInt(1)
	hasCongruence := false
	candidateM := -1

	for _, p := range factors {
		aResid, ok := primitiveCancellationResidueClassAtFactor(alphaNum, alphaDen, p)
		if !ok {
			return 0, false, false
		}
		eResid, ok := primitiveCancellationResidueClassAtFactor(etaNum, etaDen, p)
		if !ok {
			return 0, false, false
		}

		degP := p.Degree()
		// Non-constant coefficients must vanish exactly in the coefficient field:
		// coeff_k(aResid) - m*coeff_k(eResid) = 0 for k >= 1.
		for k := 1; k < degP; k++ {
			aCoeff := getCoeffAtDegree(aResid, k).Simplify()
			eCoeff := getCoeffAtDegree(eResid, k).Simplify()
			if eCoeff.IsZero() {
				if !aCoeff.IsZero() {
					return 0, false, true
				}
				continue
			}
			ratio := aCoeff.Div(eCoeff).Simplify()
			m, ok := tryNonNegativeInteger(ratio)
			if !ok {
				return 0, false, true
			}
			if candidateM < 0 {
				candidateM = m
			} else if candidateM != m {
				return 0, false, true
			}
		}

		// Constant coefficient must satisfy integrality congruence.
		a0 := getCoeffAtDegree(aResid, 0).Simplify()
		e0 := getCoeffAtDegree(eResid, 0).Simplify()
		a0Rat, a0RatOK := rationalFuncAsRat(a0)
		e0Rat, e0RatOK := rationalFuncAsRat(e0)
		if a0RatOK && e0RatOK {
			rem, mod, constrained, impossible := primitiveCancellationResidueConstraint(a0Rat, e0Rat)
			if impossible {
				return 0, false, true
			}
			if constrained {
				hasCongruence = true
				newRem, newMod, ok := primitiveCancellationCombineCongruence(curRem, curMod, rem, mod)
				if !ok {
					return 0, false, true
				}
				curRem, curMod = newRem, newMod
			}
			continue
		}

		// Non-rational coefficient-field constants: solve a0 - m*e0 ∈ Z directly.
		exactM, rem, mod, constrained, impossible, decidable :=
			primitiveCancellationConstantResidueConstraint(a0, e0)
		if !decidable {
			return 0, false, false
		}
		if impossible {
			return 0, false, true
		}
		if exactM >= 0 {
			if candidateM < 0 {
				candidateM = exactM
			} else if candidateM != exactM {
				return 0, false, true
			}
		}
		if constrained {
			hasCongruence = true
			newRem, newMod, ok := primitiveCancellationCombineCongruence(curRem, curMod, rem, mod)
			if !ok {
				return 0, false, true
			}
			curRem, curMod = newRem, newMod
		}
	}

	var baseCandidate int
	if candidateM >= 0 {
		baseCandidate = candidateM
		if hasCongruence {
			if curMod.Sign() <= 0 || !curMod.IsInt64() {
				return 0, false, false
			}
			mod64 := curMod.Int64()
			if mod64 <= 0 {
				return 0, false, false
			}
			remMod := new(big.Int).Mod(curRem, curMod)
			target := int(remMod.Int64())
			if ((candidateM-target)%int(mod64)+int(mod64))%int(mod64) != 0 {
				return 0, false, true
			}
		}
		return baseCandidate, true, true
	} else if hasCongruence {
		if curRem.Sign() < 0 {
			curRem = new(big.Int).Mod(curRem, curMod)
		}
		if !curRem.IsInt64() {
			return 0, false, false
		}
		m0 := int(curRem.Int64())
		if m0 < 0 {
			return 0, false, true
		}
		baseCandidate = m0
		return baseCandidate, true, true
	}

	// No explicit m-constraint from eta residues. At this point all residue conditions for m=0
	// have been checked and passed in the squarefree proper-fraction subset.
	return 0, true, true
}

func primitiveCancellationSquarefreeDen(den *PolyOverField) bool {
	den = normalizePolyOverFieldInput(den)
	if den.IsZero() {
		return false
	}
	denPrime, err := den.Differentiate()
	if err != nil {
		return false
	}
	denPrime = normalizePolyOverFieldInput(denPrime)
	g, err := PolyGCD(den, denPrime)
	if err != nil {
		return false
	}
	g = normalizePolyOverFieldInput(g)
	return g.IsZero() || g.Degree() == 0
}

func primitiveCancellationUnionIrreducibleFactors(den1, den2 *PolyOverField) ([]*PolyOverField, bool) {
	f1, err := FactorUnivariateQ(den1)
	if err != nil {
		return nil, false
	}
	f2, err := FactorUnivariateQ(den2)
	if err != nil {
		return nil, false
	}

	keys := map[string]struct{}{}
	out := make([]*PolyOverField, 0, len(f1)+len(f2))
	add := func(f *PolyOverField) bool {
		f = normalizePolyOverFieldInput(f)
		if f.IsZero() || f.Degree() == 0 {
			return true
		}
		// Restrict to irreducibles returned by FactorUnivariateQ.
		key := f.String()
		if _, exists := keys[key]; exists {
			return true
		}
		keys[key] = struct{}{}
		out = append(out, f)
		return true
	}
	for _, f := range f1 {
		if !add(f) {
			return nil, false
		}
	}
	for _, f := range f2 {
		if !add(f) {
			return nil, false
		}
	}
	return out, true
}

func primitiveCancellationResidueClassAtFactor(num, den, factor *PolyOverField) (*PolyOverField, bool) {
	num = normalizePolyOverFieldInput(num)
	den = normalizePolyOverFieldInput(den)
	factor = normalizePolyOverFieldInput(factor)
	if factor.IsZero() || factor.Degree() <= 0 {
		return nil, false
	}

	_, rem, err := PolyDivide(den, factor)
	if err != nil {
		return nil, false
	}
	divides := normalizePolyOverFieldInput(rem).IsZero()
	if !divides {
		return NewPolyOverFieldZero(), true
	}

	denPrime, err := den.Differentiate()
	if err != nil {
		return nil, false
	}
	denPrime = normalizePolyOverFieldInput(denPrime)

	_, denPrimeMod, err := PolyDivide(denPrime, factor)
	if err != nil {
		return nil, false
	}
	denPrimeMod = normalizePolyOverFieldInput(denPrimeMod)

	inv, err := invertPolyOverFieldMod(denPrimeMod, factor)
	if err != nil {
		return nil, false
	}
	_, numMod, err := PolyDivide(num, factor)
	if err != nil {
		return nil, false
	}
	numMod = normalizePolyOverFieldInput(numMod)

	rho := numMod.Mul(inv)
	_, rhoMod, err := PolyDivide(rho, factor)
	if err != nil {
		return nil, false
	}
	return normalizePolyOverFieldInput(rhoMod), true
}

func primitiveCancellationReducedUnivariate(r *RationalFunc, baseVar string) (*PolyOverField, *PolyOverField, bool) {
	if r == nil {
		return nil, nil, false
	}
	num, err := PolyMVToPolyOverFieldSafe(r.Num, baseVar)
	if err != nil {
		return nil, nil, false
	}
	den, err := PolyMVToPolyOverFieldSafe(r.Den, baseVar)
	if err != nil {
		return nil, nil, false
	}
	num = normalizePolyOverFieldInput(num)
	den = normalizePolyOverFieldInput(den)
	if den.IsZero() {
		return nil, nil, false
	}
	// Denominator factorisation is currently over Q[x], so denominator coefficients
	// must be rational. Numerator coefficients may live in a larger constant field.
	if !primitiveCancellationPolyCoeffsAreRat(den) {
		return nil, nil, false
	}

	g, err := PolyGCD(num, den)
	if err != nil {
		return nil, nil, false
	}
	g = normalizePolyOverFieldInput(g)
	if g.IsZero() || g.Degree() == 0 {
		return num, den, true
	}
	qNum, rNum, err := PolyDivide(num, g)
	if err != nil || !normalizePolyOverFieldInput(rNum).IsZero() {
		return nil, nil, false
	}
	qDen, rDen, err := PolyDivide(den, g)
	if err != nil || !normalizePolyOverFieldInput(rDen).IsZero() {
		return nil, nil, false
	}
	return normalizePolyOverFieldInput(qNum), normalizePolyOverFieldInput(qDen), true
}

func primitiveCancellationPolyCoeffsAreRat(p *PolyOverField) bool {
	p = normalizePolyOverFieldInput(p)
	if p == nil {
		return false
	}
	if p.Const != nil && !p.Const.IsZero() {
		if _, ok := rationalFuncAsRat(p.Const); !ok {
			return false
		}
	}
	for t := p.Head; t != nil; t = t.Next {
		if t.Coeff == nil || t.Coeff.IsZero() {
			continue
		}
		if _, ok := rationalFuncAsRat(t.Coeff); !ok {
			return false
		}
	}
	return true
}

func primitiveCancellationEvalAtRat(p *PolyOverField, x *big.Rat) (*big.Rat, bool) {
	p = normalizePolyOverFieldInput(p)
	if p == nil {
		return nil, false
	}
	maxDeg := p.Degree()
	if maxDeg < 0 {
		return big.NewRat(0, 1), true
	}
	acc := big.NewRat(0, 1)
	for d := maxDeg; d >= 0; d-- {
		acc = new(big.Rat).Mul(acc, x)
		cRF := getCoeffAtDegree(p, d)
		cRat, ok := rationalFuncAsRat(cRF)
		if !ok {
			return nil, false
		}
		acc = new(big.Rat).Add(acc, cRat)
	}
	return acc, true
}

func primitiveCancellationFracPart(r *big.Rat) *big.Rat {
	if r == nil {
		return big.NewRat(0, 1)
	}
	den := new(big.Int).Set(r.Denom())
	rem := new(big.Int).Mod(new(big.Int).Set(r.Num()), den)
	if rem.Sign() < 0 {
		rem.Add(rem, den)
	}
	return new(big.Rat).SetFrac(rem, den)
}

func primitiveCancellationResidueConstraint(a, e *big.Rat) (*big.Int, *big.Int, bool, bool) {
	aFrac := primitiveCancellationFracPart(a)
	eFrac := primitiveCancellationFracPart(e)
	if eFrac.Sign() == 0 {
		if aFrac.Sign() == 0 {
			return nil, nil, false, false
		}
		return nil, nil, false, true
	}

	pe := new(big.Int).Set(eFrac.Num())
	qe := new(big.Int).Set(eFrac.Denom())

	rhsRat := new(big.Rat).Mul(aFrac, new(big.Rat).SetInt(qe))
	if !rhsRat.IsInt() {
		return nil, nil, false, true
	}
	rhs := new(big.Int).Set(rhsRat.Num())
	rhs.Mod(rhs, qe)

	g := new(big.Int)
	g.GCD(nil, nil, pe, qe)
	if new(big.Int).Mod(new(big.Int).Set(rhs), g).Sign() != 0 {
		return nil, nil, false, true
	}

	pRed := new(big.Int).Quo(pe, g)
	qRed := new(big.Int).Quo(qe, g)
	rRed := new(big.Int).Quo(rhs, g)
	pRedMod := new(big.Int).Mod(pRed, qRed)
	inv := new(big.Int).ModInverse(pRedMod, qRed)
	if inv == nil {
		return nil, nil, false, true
	}
	rem := new(big.Int).Mul(inv, rRed)
	rem.Mod(rem, qRed)
	if qRed.Cmp(big.NewInt(1)) == 0 {
		return nil, nil, false, false
	}
	return rem, qRed, true, false
}

// primitiveCancellationConstantResidueConstraint solves
//
//	a - m*e ∈ Z
//
// for integer m >= 0, where a,e belong to the constant coefficient field.
//
// Returns:
//   - exactM >= 0 when a unique non-negative integer m is determined.
//   - (rem,mod,constrained=true) for congruence m ≡ rem (mod mod).
//   - impossible=true when no integer m exists.
//   - decidable=false when this subset solver cannot decide.
func primitiveCancellationConstantResidueConstraint(a, e *RationalFunc) (exactM int, rem, mod *big.Int, constrained bool, impossible bool, decidable bool) {
	a = a.Simplify()
	e = e.Simplify()
	if e.IsZero() {
		if _, ok := RationalFuncIsInteger(a); ok {
			return -1, nil, nil, false, false, true
		}
		return -1, nil, nil, false, true, true
	}

	type linRow struct {
		b *big.Rat // coefficient of m
		p *big.Rat // coefficient of z
		a *big.Rat // rhs
	}
	zeroRat := big.NewRat(0, 1)
	coeff := func(dp densePoly, key string) *big.Rat {
		if dp == nil {
			return big.NewRat(0, 1)
		}
		c, ok := dp[key]
		if !ok || c == nil {
			return big.NewRat(0, 1)
		}
		return new(big.Rat).Set(c)
	}

	A := densePolyMul(polyMVToDense(a.Num), polyMVToDense(e.Den))
	B := densePolyMul(polyMVToDense(e.Num), polyMVToDense(a.Den))
	P := densePolyMul(polyMVToDense(a.Den), polyMVToDense(e.Den))

	// Conservative guard: if symbolic constants appear nonlinearly or in mixed
	// monomials, decisive Q-linear elimination can be invalid in algebraic constant
	// fields (relations like i^2+1=0 are not reduced here). Mark undecidable.
	if densePolyHasNonlinearOrMixedSymbolicMonomials(A) ||
		densePolyHasNonlinearOrMixedSymbolicMonomials(B) ||
		densePolyHasNonlinearOrMixedSymbolicMonomials(P) {
		return -1, nil, nil, false, false, false
	}

	keys := map[string]struct{}{}
	for k := range A {
		keys[k] = struct{}{}
	}
	for k := range B {
		keys[k] = struct{}{}
	}
	for k := range P {
		keys[k] = struct{}{}
	}

	rows := make([]linRow, 0, len(keys))
	for k := range keys {
		row := linRow{
			b: coeff(B, k),
			p: coeff(P, k),
			a: coeff(A, k),
		}
		if row.b.Cmp(zeroRat) == 0 && row.p.Cmp(zeroRat) == 0 {
			if row.a.Cmp(zeroRat) != 0 {
				return -1, nil, nil, false, true, true
			}
			continue
		}
		rows = append(rows, row)
	}
	if len(rows) == 0 {
		return -1, nil, nil, false, false, true
	}

	// Try to find a full-rank pair giving unique (m,z).
	for i := 0; i < len(rows); i++ {
		for j := i + 1; j < len(rows); j++ {
			det := new(big.Rat).Sub(
				new(big.Rat).Mul(rows[i].b, rows[j].p),
				new(big.Rat).Mul(rows[j].b, rows[i].p),
			)
			if det.Sign() == 0 {
				continue
			}
			mRat := new(big.Rat).Quo(
				new(big.Rat).Sub(
					new(big.Rat).Mul(rows[i].a, rows[j].p),
					new(big.Rat).Mul(rows[j].a, rows[i].p),
				),
				det,
			)
			zRat := new(big.Rat).Quo(
				new(big.Rat).Sub(
					new(big.Rat).Mul(rows[i].b, rows[j].a),
					new(big.Rat).Mul(rows[j].b, rows[i].a),
				),
				det,
			)
			for _, r := range rows {
				lhs := new(big.Rat).Add(
					new(big.Rat).Mul(r.b, mRat),
					new(big.Rat).Mul(r.p, zRat),
				)
				if lhs.Cmp(r.a) != 0 {
					return -1, nil, nil, false, true, true
				}
			}
			if !mRat.IsInt() || !zRat.IsInt() {
				return -1, nil, nil, false, true, true
			}
			mInt := new(big.Int).Set(mRat.Num())
			if mInt.Sign() < 0 || !mInt.IsInt64() {
				return -1, nil, nil, false, true, true
			}
			return int(mInt.Int64()), nil, nil, false, false, true
		}
	}

	// Rank-1 case: all equations are scalar multiples of one representative.
	rep := rows[0]
	for _, r := range rows[1:] {
		detBP := new(big.Rat).Sub(
			new(big.Rat).Mul(rep.b, r.p),
			new(big.Rat).Mul(r.b, rep.p),
		)
		detBA := new(big.Rat).Sub(
			new(big.Rat).Mul(rep.b, r.a),
			new(big.Rat).Mul(r.b, rep.a),
		)
		detPA := new(big.Rat).Sub(
			new(big.Rat).Mul(rep.p, r.a),
			new(big.Rat).Mul(r.p, rep.a),
		)
		if detBP.Sign() != 0 || detBA.Sign() != 0 || detPA.Sign() != 0 {
			return -1, nil, nil, false, true, true
		}
	}

	if rep.b.Sign() == 0 {
		// rep.p*z = rep.a (integrality of z only), no m-constraint.
		if rep.p.Sign() == 0 {
			if rep.a.Sign() == 0 {
				return -1, nil, nil, false, false, true
			}
			return -1, nil, nil, false, true, true
		}
		zRat := new(big.Rat).Quo(rep.a, rep.p)
		if !zRat.IsInt() {
			return -1, nil, nil, false, true, true
		}
		return -1, nil, nil, false, false, true
	}
	if rep.p.Sign() == 0 {
		mRat := new(big.Rat).Quo(rep.a, rep.b)
		if !mRat.IsInt() {
			return -1, nil, nil, false, true, true
		}
		mInt := new(big.Int).Set(mRat.Num())
		if mInt.Sign() < 0 || !mInt.IsInt64() {
			return -1, nil, nil, false, true, true
		}
		return int(mInt.Int64()), nil, nil, false, false, true
	}

	// General rank-1: B*m + P*z = A over integers after clearing denominators.
	lcm := func(a, b *big.Int) *big.Int {
		g := new(big.Int)
		g.GCD(nil, nil, a, b)
		res := new(big.Int).Mul(a, b)
		res.Abs(res)
		if g.Sign() != 0 {
			res.Quo(res, g)
		}
		return res
	}
	L := big.NewInt(1)
	L = lcm(L, rep.a.Denom())
	L = lcm(L, rep.b.Denom())
	L = lcm(L, rep.p.Denom())

	AInt := new(big.Int).Mul(new(big.Int).Set(rep.a.Num()), new(big.Int).Quo(new(big.Int).Set(L), rep.a.Denom()))
	BInt := new(big.Int).Mul(new(big.Int).Set(rep.b.Num()), new(big.Int).Quo(new(big.Int).Set(L), rep.b.Denom()))
	PInt := new(big.Int).Mul(new(big.Int).Set(rep.p.Num()), new(big.Int).Quo(new(big.Int).Set(L), rep.p.Denom()))

	absB := new(big.Int).Abs(new(big.Int).Set(BInt))
	absP := new(big.Int).Abs(new(big.Int).Set(PInt))
	g := new(big.Int)
	g.GCD(nil, nil, absB, absP)
	if g.Sign() == 0 {
		return -1, nil, nil, false, true, true
	}
	if new(big.Int).Mod(new(big.Int).Set(AInt), g).Sign() != 0 {
		return -1, nil, nil, false, true, true
	}

	BRed := new(big.Int).Quo(BInt, g)
	PRed := new(big.Int).Quo(PInt, g)
	ARed := new(big.Int).Quo(AInt, g)
	modulus := new(big.Int).Abs(new(big.Int).Set(PRed))
	if modulus.Sign() == 0 {
		// Should not happen (rep.p != 0), but be defensive.
		mRat := new(big.Rat).Quo(new(big.Rat).SetInt(ARed), new(big.Rat).SetInt(BRed))
		if !mRat.IsInt() {
			return -1, nil, nil, false, true, true
		}
		mInt := new(big.Int).Set(mRat.Num())
		if mInt.Sign() < 0 || !mInt.IsInt64() {
			return -1, nil, nil, false, true, true
		}
		return int(mInt.Int64()), nil, nil, false, false, true
	}

	bMod := new(big.Int).Mod(new(big.Int).Set(BRed), modulus)
	inv := new(big.Int).ModInverse(bMod, modulus)
	if inv == nil {
		return -1, nil, nil, false, true, true
	}
	aMod := new(big.Int).Mod(new(big.Int).Set(ARed), modulus)
	rem = new(big.Int).Mul(aMod, inv)
	rem.Mod(rem, modulus)
	if modulus.Cmp(big.NewInt(1)) == 0 {
		return -1, nil, nil, false, false, true
	}
	return -1, rem, modulus, true, false, true
}

func densePolyHasNonlinearOrMixedSymbolicMonomials(p densePoly) bool {
	for key := range p {
		if key == "" {
			continue
		}
		exp := decodeMonomial(key)
		nonZeroVars := 0
		for _, e := range exp {
			if e <= 0 {
				continue
			}
			nonZeroVars++
			if e > 1 {
				return true
			}
		}
		if nonZeroVars > 1 {
			return true
		}
	}
	return false
}

func primitiveCancellationCombineCongruence(r1, n1, r2, n2 *big.Int) (*big.Int, *big.Int, bool) {
	r1 = new(big.Int).Set(r1)
	n1 = new(big.Int).Set(n1)
	r2 = new(big.Int).Set(r2)
	n2 = new(big.Int).Set(n2)
	if n1.Sign() <= 0 || n2.Sign() <= 0 {
		return nil, nil, false
	}

	g := new(big.Int)
	g.GCD(nil, nil, n1, n2)
	diff := new(big.Int).Sub(r2, r1)
	if new(big.Int).Mod(new(big.Int).Set(diff), g).Sign() != 0 {
		return nil, nil, false
	}

	n1g := new(big.Int).Quo(n1, g)
	n2g := new(big.Int).Quo(n2, g)
	diffg := new(big.Int).Quo(diff, g)
	inv := new(big.Int).ModInverse(new(big.Int).Mod(n1g, n2g), n2g)
	if inv == nil {
		return nil, nil, false
	}
	k := new(big.Int).Mul(diffg, inv)
	k.Mod(k, n2g)

	newRem := new(big.Int).Add(r1, new(big.Int).Mul(n1, k))
	lcm := new(big.Int).Mul(n1g, n2)
	newRem.Mod(newRem, lcm)
	if newRem.Sign() < 0 {
		newRem.Add(newRem, lcm)
	}
	return newRem, lcm, true
}

// NewRationalFuncFromInt creates a RationalFunc from an integer.
func NewRationalFuncFromInt(n int) *RationalFunc {
	return NewRationalConst(big.NewRat(int64(n), 1))
}
