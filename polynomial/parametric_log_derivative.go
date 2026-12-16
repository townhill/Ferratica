package polynomial

import (
	"fmt"
	"math/big"
	"sort"
)

// ParametricLogDerivativeStatus is the outcome kind of ParametricLogarithmicDerivative.
type ParametricLogDerivativeStatus int

const (
	// ParametricLogDerivativeFailed means the Chapter 7.3 heuristic was inconclusive.
	ParametricLogDerivativeFailed ParametricLogDerivativeStatus = iota
	// ParametricLogDerivativeNoSolution means the heuristic proved there is no solution.
	ParametricLogDerivativeNoSolution
	// ParametricLogDerivativeSolved means a concrete (n, m, v) witness was found.
	ParametricLogDerivativeSolved
)

// ParametricLogDerivativeResult stores the result of the Chapter 7.3 heuristic.
type ParametricLogDerivativeResult struct {
	Status ParametricLogDerivativeStatus
	N      int
	M      int
	V      *RationalFunc
}

type parametricCandidateState int

const (
	parametricCandidateInconclusive parametricCandidateState = iota
	parametricCandidateImpossible
	parametricCandidateUnique
)

type radicalLogDerivativeDecision int

const (
	radicalLogDerivativeInconclusive radicalLogDerivativeDecision = iota
	radicalLogDerivativeNoSolution
	radicalLogDerivativeSolved
)

// ParametricLogarithmicDerivative implements the heuristic from Bronstein §7.3:
// decide (or fail to decide) whether there exist n,m ∈ Z (n ≠ 0) and v in k(t)^*
// such that
//
//	n*f = D(v)/v + m*w
//
// where w = D(theta)/theta.
//
// This implementation extracts the unique candidate ratio c = m/n using the
// polynomial-part and congruence tests from §7.3, then tries to witness the
// final logarithmic-derivative condition via integer scaling and IsDerivativeOfLog.
func ParametricLogarithmicDerivative(
	f, w *RationalFunc,
	D *DiffOperator,
	fieldVar string,
) (*ParametricLogDerivativeResult, error) {
	if f == nil || w == nil {
		return nil, fmt.Errorf("ParametricLogarithmicDerivative: f and w must not be nil")
	}
	if D == nil || D.VarDeriv == nil {
		return nil, fmt.Errorf("ParametricLogarithmicDerivative: derivation must not be nil")
	}

	if fieldVar == "" {
		fieldVar = inferParametricLogDerivativeVar(f, w, D)
	}
	if fieldVar == "" {
		return &ParametricLogDerivativeResult{Status: ParametricLogDerivativeFailed}, nil
	}

	c, state, err := parametricLogDerivativeCandidateRatio(f, w, D, fieldVar)
	if err != nil {
		return nil, err
	}
	if state == parametricCandidateImpossible {
		return &ParametricLogDerivativeResult{Status: ParametricLogDerivativeNoSolution}, nil
	}
	if state != parametricCandidateUnique || c == nil {
		if fallback, decided, err := parametricLogDerivativeStructureFallback(f, w, D, fieldVar); err != nil {
			return nil, err
		} else if decided {
			return fallback, nil
		}
		return &ParametricLogDerivativeResult{Status: ParametricLogDerivativeFailed}, nil
	}

	m0, n0, ok := ratToCoprimePair(c)
	if !ok {
		// The candidate does not fit in machine integers: not a proof of anything.
		return &ParametricLogDerivativeResult{Status: ParametricLogDerivativeFailed}, nil
	}

	n0RF := NewRationalConst(big.NewRat(int64(n0), 1))
	m0RF := NewRationalConst(big.NewRat(int64(m0), 1))
	reduced := n0RF.Mul(f).Sub(m0RF.Mul(w)).Simplify()

	q, v, decision := findExactPositiveIntegerScaleLogDerivative(reduced, D)
	if decision == radicalLogDerivativeNoSolution {
		// findExactPositiveIntegerScaleLogDerivative decides "Q(Nf - Mw) = Dv/v" over C(x) only (its
		// residue and polynomial-part tests); with further generators in the tower v ranges over a
		// larger field (Bronstein p.253), so its negative is a decision only over the base field.
		if !parametricLogDerivativeOverBaseField(D) {
			return &ParametricLogDerivativeResult{Status: ParametricLogDerivativeFailed}, nil
		}
		return &ParametricLogDerivativeResult{Status: ParametricLogDerivativeNoSolution}, nil
	}
	if decision != radicalLogDerivativeSolved {
		return &ParametricLogDerivativeResult{Status: ParametricLogDerivativeFailed}, nil
	}

	return &ParametricLogDerivativeResult{
		Status: ParametricLogDerivativeSolved,
		N:      q * n0,
		M:      q * m0,
		V:      v,
	}, nil
}

func parametricLogDerivativeStructureFallback(
	f, w *RationalFunc,
	D *DiffOperator,
	fieldVar string,
) (*ParametricLogDerivativeResult, bool, error) {
	if f == nil || w == nil {
		return nil, false, nil
	}
	overBase := parametricLogDerivativeOverBaseField(D)

	// Degenerate θ-independent case:
	// n*f = Dv/v.  For rational base fields, the exact rational-residue test is
	// the structure-theorem radical-log-derivative decision.
	if w.IsZero() {
		q, v, decision := findExactPositiveIntegerScaleLogDerivative(f, D)
		switch decision {
		case radicalLogDerivativeSolved:
			return &ParametricLogDerivativeResult{Status: ParametricLogDerivativeSolved, N: q, M: 0, V: v}, true, nil
		case radicalLogDerivativeNoSolution:
			if !overBase {
				return nil, false, nil
			}
			return &ParametricLogDerivativeResult{Status: ParametricLogDerivativeNoSolution}, true, nil
		default:
			return nil, false, nil
		}
	}

	// If f/w ∈ ℚ, v = 1 gives an immediate structure-theorem witness
	// n*f = m*w, including Bronstein Example 7.3.2.
	if ratio, ok := rationalFuncAsRat(f.Div(w).Simplify()); ok {
		m, n, pairOK := ratToCoprimePair(ratio)
		if !pairOK || n == 0 {
			// Not a proof: the ratio only overflowed machine integers.
			return nil, false, nil
		}
		return &ParametricLogDerivativeResult{
			Status: ParametricLogDerivativeSolved,
			N:      n,
			M:      m,
			V:      rationalOne,
		}, true, nil
	}

	// When the top-variable heuristic fails and both inputs live in the
	// coefficient field, recurse into that coefficient field if a lower active
	// derivation variable can be inferred from the actual inputs.
	//
	// The recursion is a NARROWED search: it looks for v in the subfield of subVar, while the
	// equation asks for v in k(t)* (Bronstein pp.251-253). Only a witness it finds is returned;
	// its "no solution" is not a decision here (review finding C4: in Q(x)(t1 = e^(x^2/2))(t2 = e^x)
	// with f = x and w = 1 the recursion reported no solution although n = 1, m = 0, v = t1 is one).
	if fieldVar != "" && !rationalFuncDependsOnVar(f, fieldVar) && !rationalFuncDependsOnVar(w, fieldVar) {
		subVar := inferParametricLogDerivativeVar(f, w, D)
		if subVar != "" && subVar != fieldVar {
			res, err := ParametricLogarithmicDerivative(f, w, D, subVar)
			if err != nil {
				return nil, false, err
			}
			if res != nil && res.Status == ParametricLogDerivativeSolved {
				return res, true, nil
			}
		}
	}

	// Bronstein pp.252-253 (Bronstein/Chapter 7/page_268.png, page_269.png). The heuristic's
	// residual failure case is exactly "f in k and theta is an exponential over k", for which the
	// book states that v must lie in k*, and that once Dw = 0 equation (7.40) "becomes a linear
	// algebraic equation with integer unknowns" -- to be closed with the STRUCTURE THEOREMS, not
	// with a stronger 7.3 heuristic. (The heuristic's own "if z in k then return failed" line is
	// reproduced faithfully in parametricLogDerivativeCandidateRatio and is not the defect.)
	//
	// That linear equation is the polynomial part at infinity. For v in k(x)*,
	//
	//	Dv/v = sum_i e_i * p_i'/p_i
	//
	// is PROPER: every term has numerator degree strictly below denominator degree, so Dv/v has no
	// polynomial part at all. Taking polynomial parts of n*f = Dv/v + m*w with w in Const(k) leaves
	//
	//	n * polypart(f) = m * w
	//
	// which pins c = m/n = polypart(f)/w when the polynomial part is a constant, and PROVES there
	// is no solution when it is not, since the left side is then non-constant for every n != 0.
	// With c in hand the ordinary tail of the algorithm applies unchanged.
	//
	// Scope: w a nonzero constant and f living in the base variable with D(base) = 1, which is
	// where "Dv/v is proper" is exact. Deliberately not widened to a general tower.
	// Ferratica-d40q.
	//
	// "Dv/v is proper" holds for v in C(x)*. When D has further generators v ranges over the whole
	// tower, where Dv/v need not be proper (Dt/t = x for t = e^(x^2/2), review finding C4,
	// Ferratica-vut4j). By the descent lemma (Bronstein p.252-253; rdeCoeffField.logDerivative)
	// Dv/v in C(x) forces v = u * prod s_i^(q_i) with u in C(x), s_i the hyperexponential generators,
	// and Dv/v = Du/u + sum q_i Ds_i/s_i, a logarithmic generator contributing nothing. So the
	// argument below stays exact as long as every hyperexponential generator has a CONSTANT
	// logarithmic derivative: the extra terms are then constants, which the polynomial-part equation
	// n*p0 = m*w + sum q_i eta_i absorbs, and the remaining condition n*(f - p0) = Du/u is the same.
	if wRat, okW := rationalFuncAsRat(w); okW && wRat.Sign() != 0 && parametricLogDerivativeConstantShiftTower(D) {
		if baseVar := findBaseVar(D); baseVar != "" && rationalFuncLivesInVar(f, baseVar) {
			if pPart, _, perr := splitRationalPolynomialPart(f, baseVar); perr == nil && pPart != nil {
				if !pPart.IsZero() && pPart.Degree() > 0 {
					// n*polypart(f) = m*w is unsatisfiable for a non-constant polynomial part.
					return &ParametricLogDerivativeResult{Status: ParametricLogDerivativeNoSolution}, true, nil
				}
				p0 := new(big.Rat)
				if !pPart.IsZero() && pPart.Const != nil {
					v0, okC := rationalFuncAsRat(pPart.Const)
					if !okC {
						// Polynomial part is constant in the base variable but not a rational
						// number (it lives in a larger constant field): outside this analysis.
						return nil, false, nil
					}
					p0 = v0
				}
				c := new(big.Rat).Quo(p0, wRat)
				if m0, n0, pairOK := ratToCoprimePair(c); pairOK && n0 != 0 {
					n0RF := NewRationalConst(big.NewRat(int64(n0), 1))
					m0RF := NewRationalConst(big.NewRat(int64(m0), 1))
					reduced := n0RF.Mul(f).Sub(m0RF.Mul(w)).Simplify()
					q, v, decision := findExactPositiveIntegerScaleLogDerivative(reduced, D)
					switch decision {
					case radicalLogDerivativeSolved:
						return &ParametricLogDerivativeResult{
							Status: ParametricLogDerivativeSolved,
							N:      q * n0,
							M:      q * m0,
							V:      v,
						}, true, nil
					case radicalLogDerivativeNoSolution:
						return &ParametricLogDerivativeResult{Status: ParametricLogDerivativeNoSolution}, true, nil
					}
				}
			}
		}
	}

	return nil, false, nil
}

// parametricLogDerivativeOverBaseField reports that the only generator with a nonzero derivative
// under D is a base variable x with Dx = 1, i.e. the field is C(x). The base-field decisions about
// Dv/v used by the fallbacks (rational residues, "Dv/v is proper") range over all of the field's
// nonzero elements only then (Ferratica-vut4j, review finding C4).
func parametricLogDerivativeOverBaseField(D *DiffOperator) bool {
	if D == nil {
		return false
	}
	nonconstant, base := 0, false
	for _, dv := range D.VarDeriv {
		if dv == nil || dv.IsZero() {
			continue
		}
		nonconstant++
		if dv.IsOne() {
			base = true
		}
	}
	return nonconstant == 1 && base
}

// parametricLogDerivativeConstantShiftTower reports that D has a base variable x (Dx = 1) and that
// every other generator with a nonzero derivative is primitive or hyperexponential with a constant
// logarithmic derivative (see the d40q branch of parametricLogDerivativeStructureFallback).
func parametricLogDerivativeConstantShiftTower(D *DiffOperator) bool {
	if D == nil || findBaseVar(D) == "" {
		return false
	}
	for v, dv := range D.VarDeriv {
		if dv == nil || dv.IsZero() || dv.IsOne() {
			continue
		}
		info, err := AnalyzeMonomial(D, v)
		if err != nil {
			return false
		}
		switch info.Type {
		case MonomialTypePrimitive:
		case MonomialTypeHyperexponential:
			if info.Lambda == nil || !IsConstantWithDerivation(info.Lambda, D) {
				return false
			}
		default:
			return false
		}
	}
	return true
}

// rationalFuncLivesInVar reports whether every variable occurring in r is v, i.e. r lies in the
// rational function field generated by v alone (constants included).
func rationalFuncLivesInVar(r *RationalFunc, v string) bool {
	if r == nil || v == "" {
		return false
	}
	for _, name := range collectPolyVariables(r.Num) {
		if name != v {
			return false
		}
	}
	for _, name := range collectPolyVariables(r.Den) {
		if name != v {
			return false
		}
	}
	return true
}

func parametricLogDerivativeCandidateRatio(
	f, w *RationalFunc,
	D *DiffOperator,
	fieldVar string,
) (*big.Rat, parametricCandidateState, error) {
	p, d, err := splitRationalPolynomialPart(f, fieldVar)
	if err != nil {
		return nil, parametricCandidateInconclusive, err
	}
	q, e, err := splitRationalPolynomialPart(w, fieldVar)
	if err != nil {
		return nil, parametricCandidateInconclusive, err
	}

	B, err := parametricLogDerivativeBoundB(D, fieldVar)
	if err != nil {
		return nil, parametricCandidateInconclusive, err
	}
	C := p.Degree()
	if q.Degree() > C {
		C = q.Degree()
	}

	if q.Degree() > B {
		c, state := solveCoefficientRatioRange(p, q, B+1, C)
		return c, state, nil
	}

	if p.Degree() > B {
		return nil, parametricCandidateImpossible, nil
	}

	l, err := PolyLCM(d, e)
	if err != nil {
		return nil, parametricCandidateInconclusive, fmt.Errorf("ParametricLogarithmicDerivative: lcm(d,e) failed: %w", err)
	}

	lN, lS, err := SplitFactor(l, D)
	if err != nil {
		return nil, parametricCandidateInconclusive, fmt.Errorf("ParametricLogarithmicDerivative: SplitFactor(l) failed: %w", err)
	}

	lNPrime, err := formalDerivativePolyOverFieldInVar(lN, fieldVar)
	if err != nil {
		return nil, parametricCandidateInconclusive, fmt.Errorf("ParametricLogarithmicDerivative: d(l_n)/dt failed: %w", err)
	}
	lNDefl, err := PolyGCD(lN, lNPrime)
	if err != nil {
		return nil, parametricCandidateInconclusive, fmt.Errorf("ParametricLogarithmicDerivative: gcd(l_n,d(l_n)/dt) failed: %w", err)
	}
	z := lS.Mul(lNDefl)
	if z.Degree() <= 0 {
		return nil, parametricCandidateInconclusive, nil
	}

	lf, err := multiplyPolyByRationalExact(l, f, fieldVar)
	if err != nil {
		return nil, parametricCandidateInconclusive, fmt.Errorf("ParametricLogarithmicDerivative: l*f not polynomial exact: %w", err)
	}
	lw, err := multiplyPolyByRationalExact(l, w, fieldVar)
	if err != nil {
		return nil, parametricCandidateInconclusive, fmt.Errorf("ParametricLogarithmicDerivative: l*w not polynomial exact: %w", err)
	}

	_, r1, err := PolyDivide(lf, z)
	if err != nil {
		return nil, parametricCandidateInconclusive, fmt.Errorf("ParametricLogarithmicDerivative: PolyDivide(l*f,z) failed: %w", err)
	}
	_, r2, err := PolyDivide(lw, z)
	if err != nil {
		return nil, parametricCandidateInconclusive, fmt.Errorf("ParametricLogarithmicDerivative: PolyDivide(l*w,z) failed: %w", err)
	}

	c, state := solveCoefficientRatioRange(r1, r2, 0, z.Degree()-1)
	return c, state, nil
}

func splitRationalPolynomialPart(r *RationalFunc, fieldVar string) (*PolyOverField, *PolyOverField, error) {
	if r == nil {
		return nil, nil, fmt.Errorf("splitRationalPolynomialPart: nil rational input")
	}
	num, err := PolyMVToPolyOverFieldSafe(r.Num, fieldVar)
	if err != nil {
		return nil, nil, fmt.Errorf("splitRationalPolynomialPart: numerator conversion failed: %w", err)
	}
	den, err := PolyMVToPolyOverFieldSafe(r.Den, fieldVar)
	if err != nil {
		return nil, nil, fmt.Errorf("splitRationalPolynomialPart: denominator conversion failed: %w", err)
	}
	if den == nil || den.IsZero() {
		return nil, nil, fmt.Errorf("splitRationalPolynomialPart: zero denominator")
	}
	polyPart, _, err := PolyDivide(num, den)
	if err != nil {
		return nil, nil, fmt.Errorf("splitRationalPolynomialPart: PolyDivide failed: %w", err)
	}
	return normalizePolyOverFieldInput(polyPart), normalizePolyOverFieldInput(den), nil
}

func parametricLogDerivativeBoundB(D *DiffOperator, fieldVar string) (int, error) {
	info, err := AnalyzeMonomial(D, fieldVar)
	if err != nil {
		return 0, err
	}
	if info.Delta <= 0 {
		return 0, nil
	}
	return info.Delta - 1, nil
}

func solveCoefficientRatioRange(p, q *PolyOverField, startDeg, endDeg int) (*big.Rat, parametricCandidateState) {
	if startDeg > endDeg {
		return nil, parametricCandidateInconclusive
	}

	var candidate *RationalFunc
	seen := false
	for i := startDeg; i <= endDeg; i++ {
		pCoeff := getCoeffAtDegree(p, i).Simplify()
		qCoeff := getCoeffAtDegree(q, i).Simplify()

		if qCoeff.IsZero() {
			if !pCoeff.IsZero() {
				return nil, parametricCandidateImpossible
			}
			continue
		}

		ratio := pCoeff.Div(qCoeff).Simplify()
		if !seen {
			candidate = ratio
			seen = true
			continue
		}
		if !ratio.Sub(candidate).Simplify().IsZero() {
			return nil, parametricCandidateImpossible
		}
	}

	if !seen {
		return nil, parametricCandidateInconclusive
	}

	rat, ok := rationalFuncAsRat(candidate)
	if !ok {
		return nil, parametricCandidateImpossible
	}
	return rat, parametricCandidateUnique
}

func formalDerivativePolyOverFieldInVar(p *PolyOverField, varName string) (*PolyOverField, error) {
	p = normalizePolyOverFieldInput(p)
	if p == nil || p.IsZero() {
		return NewPolyOverFieldZero(), nil
	}
	result := NewPolyOverFieldZero()

	addTerm := func(coeff *RationalFunc, exp int) {
		if coeff == nil || coeff.IsZero() {
			return
		}
		if exp <= 0 {
			result = result.Add(NewPolyOverFieldConst(coeff))
			return
		}
		result = result.Add(NewPolyOverFieldMonomial(p.Var, coeff, exp))
	}

	if p.Const != nil && !p.Const.IsZero() {
		addTerm(formalDerivativeRationalFuncInVar(p.Const, varName), 0)
	}

	for t := p.Head; t != nil; t = t.Next {
		if t.Coeff == nil || t.Coeff.IsZero() {
			continue
		}

		// Differentiate coefficient dependence on varName exactly inside the
		// coefficient field instead of flattening the whole tower.
		addTerm(formalDerivativeRationalFuncInVar(t.Coeff, varName), t.Exp)

		if p.Var == varName && t.Exp > 0 {
			nCoeff := NewRationalConst(big.NewRat(int64(t.Exp), 1)).Mul(t.Coeff).Simplify()
			addTerm(nCoeff, t.Exp-1)
		}
	}

	return normalizePolyOverFieldInput(result), nil
}

func formalDerivativeRationalFuncInVar(r *RationalFunc, varName string) *RationalFunc {
	if r == nil || r.IsZero() {
		return NewRationalZero()
	}
	if varName == "" {
		return NewRationalZero()
	}

	du := partialDerivative(r.Num, varName)
	dv := partialDerivative(r.Den, varName)
	if (du == nil || du.IsZero()) && (dv == nil || dv.IsZero()) {
		return NewRationalZero()
	}

	term1 := NewRationalFunc(du, polyOne).Mul(NewRationalFunc(r.Den, polyOne))
	term2 := NewRationalFunc(r.Num, polyOne).Mul(NewRationalFunc(dv, polyOne))
	den := NewRationalFunc(r.Den, polyOne).Mul(NewRationalFunc(r.Den, polyOne))
	return term1.Sub(term2).Div(den).Simplify()
}

func ratToCoprimePair(r *big.Rat) (int, int, bool) {
	if r == nil {
		return 0, 0, false
	}
	n := new(big.Int).Set(r.Num())
	d := new(big.Int).Set(r.Denom())
	if d.Sign() == 0 {
		return 0, 0, false
	}
	if d.Sign() < 0 {
		n.Neg(n)
		d.Neg(d)
	}
	if !n.IsInt64() || !d.IsInt64() {
		return 0, 0, false
	}
	return int(n.Int64()), int(d.Int64()), true
}

func findExactPositiveIntegerScaleLogDerivative(f *RationalFunc, D *DiffOperator) (int, *RationalFunc, radicalLogDerivativeDecision) {
	if f == nil {
		return 0, nil, radicalLogDerivativeInconclusive
	}
	if f.IsZero() {
		return 1, rationalOne, radicalLogDerivativeSolved
	}
	if u, ok := IsDerivativeOfLog(f, D); ok {
		return 1, u, radicalLogDerivativeSolved
	}
	if D == nil || D.VarDeriv == nil {
		return 0, nil, radicalLogDerivativeInconclusive
	}
	if q, u, ok := findVariablePowerRadicalLogDerivative(f, D); ok {
		return q, u, radicalLogDerivativeSolved
	}

	baseVar := findBaseVar(D)
	if baseVar == "" {
		return 0, nil, radicalLogDerivativeInconclusive
	}
	if dv, ok := D.VarDeriv[baseVar]; !ok || dv == nil || !dv.IsOne() {
		return 0, nil, radicalLogDerivativeInconclusive
	}

	// Bronstein Sect. 5.12 p.177 (Bronstein/Chapter 5/page_193.png): for the
	// k(t)-radical question (does n*f = Dv/v for some positive integer n?), every
	// root of the Rothstein-Trager resultant need only be RATIONAL, with n the LCM
	// of the root denominators. Decide this cheaply BEFORE the legacy path below,
	// which (a) requires f to depend on baseVar alone (rationalFuncUsesOnlyVar),
	// unlike this resultant test, and (b) falls back to integrateBaseCase's full
	// residue reduction, which performs symbolic-root GCDs over K(z) that do not
	// terminate in practice for parametric K -- same rationale as
	// IsDerivativeOfLog's use of this helper (Ferratica-ue6m). Guarded by
	// dependsOnVar so a bare constant f falls through to the legacy check below,
	// which decides it identically.
	if rationalFuncDependsOnVar(f, baseVar) {
		if _, _, roots, decision := baseFieldRothsteinTragerResidues(f, D, baseVar); decision != rtResiduesUndecided {
			if decision == rtResiduesNotRational {
				return 0, nil, radicalLogDerivativeNoSolution
			}

			scale := big.NewInt(1)
			for _, root := range roots {
				scale = lcmPositiveBigInt(scale, root.Denom())
			}
			q, ok := positiveBigIntToInt(scale)
			if !ok {
				return 0, nil, radicalLogDerivativeInconclusive
			}
			scaled := NewRationalConst(big.NewRat(int64(q), 1)).Mul(f).Simplify()
			if u, ok := IsDerivativeOfLog(scaled, D); ok {
				return q, u, radicalLogDerivativeSolved
			}
			return 0, nil, radicalLogDerivativeNoSolution
		}
	}

	if !rationalFuncUsesOnlyVar(f, baseVar) {
		return 0, nil, radicalLogDerivativeInconclusive
	}

	// A nonzero rational constant is not a logarithmic derivative of a rational
	// radical in Q(baseVar).
	if !rationalFuncDependsOnVar(f, baseVar) {
		return 0, nil, radicalLogDerivativeNoSolution
	}

	fNum := convertPolyMVToPolyOverField(f.Num, baseVar)
	fDen := convertPolyMVToPolyOverField(f.Den, baseVar)
	field := NewDifferentialField(baseVar)
	integral, err := integrateBaseCase(fNum, fDen, field, NoOpTracer{})
	if err != nil || integral == nil || !integral.IsElementary {
		return 0, nil, radicalLogDerivativeInconclusive
	}
	if integral.RationalPartNum != nil && !integral.RationalPartNum.IsZero() {
		return 0, nil, radicalLogDerivativeNoSolution
	}
	if len(integral.ArctanParts) > 0 {
		return 0, nil, radicalLogDerivativeNoSolution
	}
	if len(integral.LogParts) == 0 {
		return 0, nil, radicalLogDerivativeNoSolution
	}

	scale := big.NewInt(1)
	for _, lp := range integral.LogParts {
		if lp.IsArctan {
			return 0, nil, radicalLogDerivativeNoSolution
		}
		root, ok := linearPolyRootAsRat(lp.CoeffPoly)
		if !ok {
			return 0, nil, radicalLogDerivativeNoSolution
		}
		scale = lcmPositiveBigInt(scale, root.Denom())
	}
	q, ok := positiveBigIntToInt(scale)
	if !ok {
		return 0, nil, radicalLogDerivativeInconclusive
	}

	scaled := NewRationalConst(big.NewRat(int64(q), 1)).Mul(f).Simplify()
	if u, ok := IsDerivativeOfLog(scaled, D); ok {
		return q, u, radicalLogDerivativeSolved
	}
	return 0, nil, radicalLogDerivativeNoSolution
}

func findVariablePowerRadicalLogDerivative(f *RationalFunc, D *DiffOperator) (int, *RationalFunc, bool) {
	if f == nil || f.IsZero() || D == nil || D.VarDeriv == nil {
		return 0, nil, false
	}

	varsSeen := map[string]bool{}
	for _, v := range collectPolyVariables(f.Num) {
		varsSeen[v] = true
	}
	for _, v := range collectPolyVariables(f.Den) {
		varsSeen[v] = true
	}
	vars := make([]string, 0, len(varsSeen))
	for v := range varsSeen {
		dv := D.VarDeriv[v]
		if dv == nil || dv.IsZero() {
			continue
		}
		vars = append(vars, v)
	}
	sort.Strings(vars)
	if len(vars) == 0 {
		return 0, nil, false
	}

	basis := make([]*RationalFunc, 0, len(vars))
	basisVars := make([]string, 0, len(vars))
	for _, v := range vars {
		varRF := NewRationalFunc(NewPolyVar(v), polyOne)
		ld := D.VarDeriv[v].Div(varRF).Simplify()
		if ld == nil || ld.IsZero() {
			continue
		}
		basis = append(basis, ld)
		basisVars = append(basisVars, v)
	}
	if len(basis) == 0 {
		return 0, nil, false
	}

	coeffs, ok := solveRationalLinearCombination(f, basis)
	if !ok {
		return 0, nil, false
	}

	scale := big.NewInt(1)
	for _, c := range coeffs {
		if c == nil {
			continue
		}
		scale = lcmPositiveBigInt(scale, c.Denom())
	}
	q, ok := positiveBigIntToInt(scale)
	if !ok {
		return 0, nil, false
	}

	v := rationalOne
	for i, c := range coeffs {
		if c == nil || c.Sign() == 0 {
			continue
		}
		expRat := new(big.Rat).Mul(c, new(big.Rat).SetInt(scale))
		if !expRat.IsInt() || !expRat.Num().IsInt64() {
			return 0, nil, false
		}
		exp := int(expRat.Num().Int64())
		if exp == 0 {
			continue
		}
		v = v.Mul(rationalFuncPow(NewRationalFunc(NewPolyVar(basisVars[i]), polyOne), exp)).Simplify()
	}

	want := NewRationalConst(big.NewRat(int64(q), 1)).Mul(f).Simplify()
	got := D.DerivRationalFunc(v).Div(v).Simplify()
	if !got.Sub(want).Simplify().IsZero() {
		return 0, nil, false
	}
	return q, v, true
}

func solveRationalLinearCombination(target *RationalFunc, basis []*RationalFunc) ([]*big.Rat, bool) {
	if target == nil || len(basis) == 0 {
		return nil, false
	}

	basisDenProd := polyOne
	for _, b := range basis {
		if b == nil || b.Den == nil {
			return nil, false
		}
		basisDenProd = basisDenProd.Mul(b.Den)
	}

	targetPoly := target.Num.Mul(basisDenProd)
	basisPolys := make([]*PolyMV, len(basis))
	for i, b := range basis {
		p := b.Num.Mul(target.Den)
		for j, other := range basis {
			if i == j {
				continue
			}
			p = p.Mul(other.Den)
		}
		basisPolys[i] = p
	}

	targetCoeffs, ok := polyMVCoeffMapRat(targetPoly)
	if !ok {
		return nil, false
	}
	basisCoeffs := make([]map[string]*big.Rat, len(basisPolys))
	keySet := map[string]bool{}
	for k := range targetCoeffs {
		keySet[k] = true
	}
	for i, p := range basisPolys {
		coeffMap, ok := polyMVCoeffMapRat(p)
		if !ok {
			return nil, false
		}
		basisCoeffs[i] = coeffMap
		for k := range coeffMap {
			keySet[k] = true
		}
	}

	keys := make([]string, 0, len(keySet))
	for k := range keySet {
		keys = append(keys, k)
	}
	sort.Strings(keys)

	aug := NewRFMatrix(len(keys), len(basis)+1)
	for row, key := range keys {
		for col := range basis {
			aug.Set(row, col, NewRationalConst(ratCoeffOrZero(basisCoeffs[col], key)))
		}
		aug.Set(row, len(basis), NewRationalConst(ratCoeffOrZero(targetCoeffs, key)))
	}

	sol, err := SolveLinearSystemAugmented(aug)
	if err != nil || len(sol) != len(basis) {
		return nil, false
	}
	out := make([]*big.Rat, len(sol))
	sum := rationalZero
	for i, s := range sol {
		r, ok := rationalFuncAsRat(s)
		if !ok {
			return nil, false
		}
		out[i] = r
		sum = sum.Add(NewRationalConst(r).Mul(basis[i])).Simplify()
	}
	if !sum.Sub(target).Simplify().IsZero() {
		return nil, false
	}
	return out, true
}

func polyMVCoeffMapRat(p *PolyMV) (map[string]*big.Rat, bool) {
	out := map[string]*big.Rat{}
	ok := collectPolyMVCoeffMapRat(p, map[string]int{}, out)
	return out, ok
}

func collectPolyMVCoeffMapRat(p *PolyMV, exps map[string]int, out map[string]*big.Rat) bool {
	if p == nil || p.IsZero() {
		return true
	}
	if p.Head == nil {
		if p.Const == nil || p.Const.Sign() == 0 {
			return true
		}
		key := monomialExponentKey(exps)
		if existing, ok := out[key]; ok {
			out[key] = new(big.Rat).Add(existing, p.Const)
		} else {
			out[key] = new(big.Rat).Set(p.Const)
		}
		if out[key].Sign() == 0 {
			delete(out, key)
		}
		return true
	}
	if p.Const != nil && p.Const.Sign() != 0 {
		key := monomialExponentKey(exps)
		if existing, ok := out[key]; ok {
			out[key] = new(big.Rat).Add(existing, p.Const)
		} else {
			out[key] = new(big.Rat).Set(p.Const)
		}
		if out[key].Sign() == 0 {
			delete(out, key)
		}
	}
	for term := p.Head; term != nil; term = term.Next {
		if term.Coeff == nil || term.Coeff.IsZero() {
			continue
		}
		if p.Var == "" {
			return false
		}
		exps[p.Var] += term.Exp
		if !collectPolyMVCoeffMapRat(term.Coeff, exps, out) {
			return false
		}
		exps[p.Var] -= term.Exp
		if exps[p.Var] == 0 {
			delete(exps, p.Var)
		}
	}
	return true
}

func monomialExponentKey(exps map[string]int) string {
	if len(exps) == 0 {
		return ""
	}
	vars := make([]string, 0, len(exps))
	for v, e := range exps {
		if e != 0 {
			vars = append(vars, v)
		}
	}
	sort.Strings(vars)
	key := ""
	for _, v := range vars {
		if key != "" {
			key += ";"
		}
		key += fmt.Sprintf("%s^%d", v, exps[v])
	}
	return key
}

func ratCoeffOrZero(coeffs map[string]*big.Rat, key string) *big.Rat {
	if coeffs == nil || coeffs[key] == nil {
		return big.NewRat(0, 1)
	}
	return new(big.Rat).Set(coeffs[key])
}

func findPositiveIntegerScaleLogDerivative(f *RationalFunc, D *DiffOperator, maxQ int) (int, *RationalFunc, bool) {
	q, v, decision := findExactPositiveIntegerScaleLogDerivative(f, D)
	if decision == radicalLogDerivativeSolved {
		return q, v, true
	}
	return 0, nil, false
}

func rationalFuncUsesOnlyVar(r *RationalFunc, varName string) bool {
	if r == nil {
		return true
	}
	for _, v := range collectPolyVariables(r.Num) {
		if v != varName {
			return false
		}
	}
	for _, v := range collectPolyVariables(r.Den) {
		if v != varName {
			return false
		}
	}
	return true
}

func lcmPositiveBigInt(a, b *big.Int) *big.Int {
	if a == nil || a.Sign() == 0 {
		return new(big.Int).Abs(b)
	}
	if b == nil || b.Sign() == 0 {
		return new(big.Int).Abs(a)
	}
	aa := new(big.Int).Abs(a)
	bb := new(big.Int).Abs(b)
	g := new(big.Int).GCD(nil, nil, aa, bb)
	out := new(big.Int).Quo(new(big.Int).Mul(aa, bb), g)
	return out
}

func positiveBigIntToInt(n *big.Int) (int, bool) {
	if n == nil || n.Sign() <= 0 || !n.IsInt64() {
		return 0, false
	}
	v := n.Int64()
	maxInt := int64(^uint(0) >> 1)
	if v > maxInt {
		return 0, false
	}
	return int(v), true
}

func inferParametricLogDerivativeVar(f, w *RationalFunc, D *DiffOperator) string {
	if D == nil || D.VarDeriv == nil {
		return ""
	}

	baseVar := findBaseVar(D)
	seen := map[string]struct{}{}
	add := func(r *RationalFunc) {
		if r == nil {
			return
		}
		for _, v := range collectPolyVariables(r.Num) {
			seen[v] = struct{}{}
		}
		for _, v := range collectPolyVariables(r.Den) {
			seen[v] = struct{}{}
		}
	}
	add(f)
	add(w)

	candidates := make([]string, 0, len(seen))
	for v := range seen {
		if v == baseVar {
			continue
		}
		dv, ok := D.VarDeriv[v]
		if !ok || dv == nil || dv.IsZero() {
			continue
		}
		candidates = append(candidates, v)
	}
	if len(candidates) == 0 {
		return ""
	}
	sort.Strings(candidates)
	// Prefer the top-most symbol in common t1,t2,... naming.
	return candidates[len(candidates)-1]
}
