package polynomial

import (
	"math/big"
	"slices"
)

// The derivative over a common denominator (Ferratica-ugvx, 8rv3v).
//
// The term-by-term derivative (diff.go) accumulates D(p) with RationalFunc.Add: one or two gcds per term, on a
// growing partial sum. The generators of a tower have different denominators, so Add's equal-denominator path
// never applies, and on the inverse-secant rows with half powers a third of the time went there.
//
// With D(v) = n_v/d_v and L = lcm of the d_v, the chain rule gives
//
//	D(p/q) = M/(q^2*L),   M = sum_v (p_v*q - p*q_v) * n_v * (L/d_v),
//
// over the variables v with D(v) != 0; p_v = dp/dv. When no such v occurs in q, one factor q cancels. One
// gcd of M with q^2*L reduces the fraction.
//
// WHEN IT IS USED. Only when that gcd is DECIDED (polyMVGCDDecided). Over K = Q(params) M can exceed the gcd
// budget, and an undecided gcd leaves a factor behind that the term-by-term sum, whose operands are smaller,
// cancels. The caller then falls back to that sum, so no derivative is less reduced than before. The choice is
// between two ways to compute one element of the field, never between two values.
//
// THE CONSTANCY TEST (Ferratica-9tqk3). IsConstantWithDerivation needs only whether D(p/q) = 0, and
// that is whether M = 0: the denominator q^2*L is nonzero. derivativeIsZero forms M and stops, so a fraction
// whose gcd is undecided no longer pays for that gcd and then for the term-by-term sum.

// derivOverCommonDenominator returns D(p/q) in lowest terms. ok is false when a gcd was not decided.
func (D *DiffOperator) derivOverCommonDenominator(p, q *PolyMV) (d *RationalFunc, ok bool) {
	if D == nil || p == nil || p.IsZero() {
		return rationalZero, true
	}
	num, common, qMoves, ok := D.commonDenominatorNumerator(p, q)
	if !ok {
		return nil, false
	}
	if num.IsZero() {
		return rationalZero, true
	}

	den := common.Mul(q)
	if qMoves {
		den = den.Mul(q)
	}
	r, decided := newRationalFuncDecided(num, den)
	if !decided {
		return nil, false
	}
	if r.Den.IsConstant() && !r.Den.IsOne() {
		// D(y^3) for D(y) = 1/(2*y) is (3/2)*y over 1 and not 3*y over 2, as in the term-by-term sum.
		r = NewRationalFunc(r.Num.Mul(NewPolyConst(new(big.Rat).Inv(r.Den.Const))), polyOne)
	}
	return r, true
}

// derivativeIsZero decides D(p/q) = 0 without reducing D(p/q). With D(p/q) = M/den and den != 0 (a product
// of q and the derivation denominators), D(p/q) = 0 exactly when the polynomial M is zero, so neither the gcd
// of derivOverCommonDenominator nor the term-by-term sum is needed. Both of those test the same element of
// the same ring, the generators taken as free symbols, so the verdict is the one they would give. ok is
// false only when M could not be formed; the caller then differentiates term by term.
func (D *DiffOperator) derivativeIsZero(p, q *PolyMV) (zero, ok bool) {
	if D == nil || p == nil || p.IsZero() {
		return true, true
	}
	num, _, _, ok := D.commonDenominatorNumerator(p, q)
	if !ok {
		return false, false
	}
	return num.IsZero(), true
}

// commonDenominatorNumerator returns M of the file header, the common multiple L of the derivation
// denominators, and whether a variable of q moves; then D(p/q) = M/(L*q), times 1/q again when q moves. ok is
// false when a derivation denominator does not divide L exactly.
func (D *DiffOperator) commonDenominatorNumerator(p, q *PolyMV) (num, common *PolyMV, qMoves, ok bool) {
	moves := func(v string) bool {
		dv := D.VarDeriv[v]
		return dv != nil && !dv.IsZero()
	}
	vars, qVars := collectPolyVariables(p), collectPolyVariables(q)
	qMoves = slices.ContainsFunc(qVars, moves)
	for _, v := range qVars {
		if !slices.Contains(vars, v) {
			vars = append(vars, v)
		}
	}
	vars = slices.DeleteFunc(vars, func(v string) bool { return !moves(v) })

	common = D.commonDerivationDenominator(vars)
	num = polyZero
	for _, v := range vars {
		partial := partialDerivative(p, v)
		if qMoves {
			partial = partial.Mul(q).Sub(p.Mul(partialDerivative(q, v)))
		}
		cofactor, err := PolyMVExactDiv(common, D.VarDeriv[v].Den)
		if err != nil {
			return nil, nil, false, false
		}
		num = num.Add(partial.Mul(D.VarDeriv[v].Num).Mul(cofactor))
	}
	return num, common, qMoves, true
}

// commonDerivationDenominator returns a common multiple of the denominators of D(v), v in vars: the least one
// when its gcds are decided.
func (D *DiffOperator) commonDerivationDenominator(vars []string) *PolyMV {
	common := polyOne
	for _, v := range vars {
		d := D.VarDeriv[v].Den
		if _, err := PolyMVExactDiv(common, d); err != nil {
			// The reduced denominator d/g of common/d is the factor that common lacks.
			common = common.Mul(NewRationalFunc(common, d).Den)
		}
	}
	return common
}
