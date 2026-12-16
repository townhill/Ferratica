package algebraic

import (
	"fmt"
	"math/big"

	"ferratica/polynomial"
)

// Phase 5 core of implementation_plan_relative_residue_field_emission_and_verification.md:
// exact arithmetic for a RELATIVE trace Tr_{L/K}.
//
// The existing verifier traces over Q: residueRootPowerSums extracts the coefficients of the
// residue polynomial as *big.Rat and contracts with rational power sums. That is Tr_{L/Q}, and by
// Bronstein Thm 3.2.4 (which sums over embeddings FIXING the base field) it is the wrong trace
// whenever the integrand carries an algebraic constant -- it sums over embeddings that move
// sqrt(3), landing the answer in Q(x,y). TestEmittedDerivativeIsAbsoluteTraceInvariant measures
// exactly that.
//
// Newton's identities hold over any commutative ring, so the same recurrence carries over
// verbatim once the coefficient arithmetic is done in K rather than Q. K-elements are carried as
// RationalFunc values that may mention the constant generator, and CanonicalizeRationalFuncInConstantField
// supplies the unique power-basis normal form -- which is what makes the zero test exact.
//
// Cost note: that canonicalization is the expensive normal form, and applying it indiscriminately
// is what once made ordinary integrals hang. It is applied here only at K-coefficient arithmetic
// sites, whose count is bounded by deg(P) = [L:K], which is 4 for the target.

// kNormalize returns the unique power-basis representative of r in K.
func kNormalize(r *polynomial.RationalFunc, field *polynomial.DifferentialField) (*polynomial.RationalFunc, error) {
	if r == nil {
		return polynomial.NewRationalZero(), nil
	}
	if field == nil {
		return r, nil
	}
	out, err := polynomial.CanonicalizeRationalFuncInConstantField(r, field)
	if err != nil {
		return nil, fmt.Errorf("kNormalize: %w", err)
	}
	if out == nil {
		return polynomial.NewRationalZero(), nil
	}
	return out, nil
}

// kIsZero decides whether r is zero in K. Without the canonical form a nonzero-looking quotient
// such as (c1^2-3)/1 would test nonzero over Q(c1) while being zero in K = Q(sqrt3).
func kIsZero(r *polynomial.RationalFunc, field *polynomial.DifferentialField) (bool, error) {
	if r == nil || r.IsZero() {
		return true, nil
	}
	n, err := kNormalize(r, field)
	if err != nil {
		return false, err
	}
	return n == nil || n.IsZero(), nil
}

// polyOverFieldCoeffsByDegree returns P's coefficients indexed by degree, as K-elements. It
// fails when any coefficient still mentions P's own variable, which would mean P is not a
// univariate polynomial in that variable.
func polyOverFieldCoeffsByDegree(P *polynomial.PolyOverField) ([]*polynomial.RationalFunc, error) {
	if P == nil || P.Degree() < 1 {
		return nil, fmt.Errorf("polyOverFieldCoeffsByDegree: need a degree >= 1 polynomial")
	}
	m := P.Degree()
	out := make([]*polynomial.RationalFunc, m+1)
	for i := range out {
		out[i] = polynomial.NewRationalZero()
	}
	put := func(idx int, c *polynomial.RationalFunc) error {
		if c == nil || c.IsZero() {
			return nil
		}
		if rationalFuncDependsOnVarName(c, P.Var) {
			return fmt.Errorf("polyOverFieldCoeffsByDegree: coefficient of degree %d mentions %q", idx, P.Var)
		}
		out[idx] = out[idx].Add(c)
		return nil
	}
	if err := put(0, P.Const); err != nil {
		return nil, err
	}
	for t := P.Head; t != nil; t = t.Next {
		if t.Exp < 0 || t.Exp > m {
			continue
		}
		if err := put(t.Exp, t.Coeff); err != nil {
			return nil, err
		}
	}
	return out, nil
}

// residueRootPowerSumsOverK returns the power sums p_k = sum_alpha alpha^k (k = 0..upTo) of the
// roots of P, computed in K by Newton's identities.
//
// This is the K-valued analogue of residueRootPowerSums; the recurrence is identical, including
// the subtlety that the i = k term of the convolution is REPLACED by k*e_k rather than added
// alongside it. Only the coefficient arithmetic changes, from *big.Rat to K.
func residueRootPowerSumsOverK(
	P *polynomial.PolyOverField,
	upTo int,
	field *polynomial.DifferentialField,
) ([]*polynomial.RationalFunc, error) {
	coeffs, err := polyOverFieldCoeffsByDegree(P)
	if err != nil {
		return nil, err
	}
	m := P.Degree()
	lead := coeffs[m]
	leadZero, err := kIsZero(lead, field)
	if err != nil {
		return nil, err
	}
	if leadZero {
		return nil, fmt.Errorf("residueRootPowerSumsOverK: zero leading coefficient")
	}

	// e_i = (-1)^i * c_{m-i} / c_m, the elementary symmetric values of the monic normalization.
	e := make([]*polynomial.RationalFunc, m+1)
	e[0] = polynomial.NewRationalOne()
	for i := 1; i <= m; i++ {
		v := coeffs[m-i].Div(lead)
		if i%2 == 1 {
			v = v.Neg()
		}
		if v, err = kNormalize(v, field); err != nil {
			return nil, err
		}
		e[i] = v
	}

	if upTo < 0 {
		upTo = 0
	}
	p := make([]*polynomial.RationalFunc, upTo+1)
	p[0] = polynomial.NewRationalConst(new(big.Rat).SetInt64(int64(m)))
	for k := 1; k <= upTo; k++ {
		sum := polynomial.NewRationalZero()
		limit := k - 1
		if limit > m {
			limit = m
		}
		for i := 1; i <= limit; i++ {
			term := e[i].Mul(p[k-i])
			if i%2 == 0 {
				term = term.Neg()
			}
			sum = sum.Add(term)
		}
		if k <= m {
			extra := e[k].Mul(polynomial.NewRationalConst(new(big.Rat).SetInt64(int64(k))))
			if k%2 == 0 {
				extra = extra.Neg()
			}
			sum = sum.Add(extra)
		}
		norm, nerr := kNormalize(sum, field)
		if nerr != nil {
			return nil, nerr
		}
		p[k] = norm
	}
	return p, nil
}

// traceRationalFuncOverPK reduces c modulo P in K(...)[z]/(P) and contracts the result with the
// supplied K-valued power sums, returning Tr_{L/K}(c) as an element free of zVar.
//
// It mirrors traceRationalFuncOverP, with two differences: the power sums are K-elements rather
// than rationals, and the final result is canonicalized in K so that the caller's exact
// comparison is meaningful.
func traceRationalFuncOverPK(
	c *polynomial.RationalFunc,
	P *polynomial.PolyOverField,
	zVar string,
	sums []*polynomial.RationalFunc,
	field *polynomial.DifferentialField,
) (*polynomial.RationalFunc, error) {
	if c == nil || c.IsZero() {
		return polynomial.NewRationalZero(), nil
	}
	if len(sums) == 0 {
		return nil, fmt.Errorf("traceRationalFuncOverPK: no power sums supplied")
	}
	c = c.Simplify()
	if c == nil || c.IsZero() {
		return polynomial.NewRationalZero(), nil
	}

	reduced := c
	if polyMVContainsVar(c.Den, zVar) {
		denInv, err := polynomial.InvertInK(
			polynomial.NewRationalFunc(c.Den, polynomial.NewPolyConst(big.NewRat(1, 1))), P, zVar, field)
		if err != nil {
			return nil, fmt.Errorf("traceRationalFuncOverPK: denominator not invertible mod P: %w", err)
		}
		numRF := polynomial.NewRationalFunc(c.Num, polynomial.NewPolyConst(big.NewRat(1, 1)))
		reduced = polynomial.MultiplyInK(numRF, denInv, P, zVar)
	} else {
		reduced = polynomial.MultiplyInK(c, polynomial.NewRationalOne(), P, zVar)
	}
	if reduced == nil {
		return nil, fmt.Errorf("traceRationalFuncOverPK: reduction failed")
	}

	if !polyMVContainsVar(reduced.Num, zVar) && !polyMVContainsVar(reduced.Den, zVar) {
		// z-free: the trace is multiplication by the relative degree p_0 = deg P.
		return kNormalize(reduced.Mul(sums[0]), field)
	}
	if polyMVContainsVar(reduced.Den, zVar) {
		return nil, fmt.Errorf("traceRationalFuncOverPK: residual z in denominator after reduction")
	}

	numZ, err := polynomial.PolyMVToPolyOverFieldByVar(reduced.Num, zVar)
	if err != nil {
		return nil, fmt.Errorf("traceRationalFuncOverPK: decomposition failed: %w", err)
	}
	out := polynomial.NewRationalZero()
	addPiece := func(coeff *polynomial.RationalFunc, exp int) error {
		if coeff == nil || coeff.IsZero() {
			return nil
		}
		if exp >= len(sums) {
			return fmt.Errorf("traceRationalFuncOverPK: z-degree %d exceeds the power-sum table", exp)
		}
		out = out.Add(coeff.Mul(sums[exp]))
		return nil
	}
	if numZ.Const != nil && !numZ.Const.IsZero() {
		if err := addPiece(numZ.Const, 0); err != nil {
			return nil, err
		}
	}
	for t := numZ.Head; t != nil; t = t.Next {
		if err := addPiece(t.Coeff, t.Exp); err != nil {
			return nil, err
		}
	}
	den := polynomial.NewRationalFunc(reduced.Den, polynomial.NewPolyConst(big.NewRat(1, 1)))
	return kNormalize(out.Div(den), field)
}
