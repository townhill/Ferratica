package algebraic

// Candidate denominator primes for van Hoeij's integral-basis algorithm.
//
// Source: Mark_van_Hoeij/, "An Algorithm for Computing an Integral Basis in an Algebraic
// Function Field", J. Symbolic Computation (1994) 18, 353-363. Journal p.355-356
// (sections 2.2 and 2.3); the section 4 program reads
//
//	df := the set of monic irreducible polynomials k in K[x] for which k^2 | Res_y(f, df/dy)
//
// WHY THIS SET IS COMPLETE. Each loop of the outline replaces b_d by
// (a_0b_0 + ... + a_db_d)/k with a_d = 1, which changes
// disc(b_0,...,b_d,y^(d+1),...,y^(n-1)) by a factor 1/k^2. That discriminant divides
// D = disc(y^0,...,y^(n-1)) throughout, so the only possible denominators are the k with
// k^2 | D. The paper also records the identity used here,
//
//	D := disc(y^0, ..., y^(n-1)) = Res_y(f, df/dy) in K[x],
//
// so the resultant may be used in place of the trace-matrix determinant that
// ComputeIntegralBasis forms. The resultant is the cheaper of the two and is what the
// paper's program specifies.
//
// CONSEQUENCE WORTH KNOWING. When D is squarefree, df is empty and the integral basis is
// {1, y, ..., y^(n-1)} with no Puiseux expansion computed at all. For f = y^2 - c(x) the
// resultant is -4c, so every squarefree radicand lands in that case.

import (
	"fmt"

	"ferratica/polynomial"
)

// vanHoeijDiscriminant returns D = Res_y(f, df/dy) as a polynomial in the base variable.
//
// The resultant is taken with respect to the extension variable, so it lies in K(x); it is
// returned in the same PolyOverField-in-x form that the existing discriminant path uses, via
// rationalDiscToPoly.
func vanHoeijDiscriminant(ext *AlgebraicExtension) (*polynomial.PolyOverField, error) {
	if ext == nil || ext.MinimalPoly == nil {
		return nil, fmt.Errorf("van Hoeij discriminant: nil extension or minimal polynomial")
	}
	f := ext.MinimalPoly
	fy, err := f.Differentiate()
	if err != nil {
		return nil, fmt.Errorf("van Hoeij discriminant: y-derivative failed: %w", err)
	}
	if fy.IsZero() {
		// f is a polynomial in x alone, or characteristic trouble. Either way there is no
		// separable algebraic extension here to build a basis for.
		return nil, fmt.Errorf("van Hoeij discriminant: df/dy is zero, f is not separable in %s", ext.ExtVar)
	}
	res, err := polynomial.Resultant(f, fy)
	if err != nil {
		return nil, fmt.Errorf("van Hoeij discriminant: resultant failed: %w", err)
	}
	if res.IsZero() {
		// D = 0 means f is not squarefree. Journal p.362: "f must be square-free, otherwise
		// the discriminant is 0 and the algorithm will not work." Decline, never patch.
		return nil, fmt.Errorf("van Hoeij discriminant: Res_y(f, df/dy) = 0, f is not squarefree")
	}
	// Res_y lands in K(x), so the result carries no extension variable: it is the constant
	// coefficient, a RationalFunc in x.
	if res.Degree() > 0 {
		return nil, fmt.Errorf("van Hoeij discriminant: resultant retained degree %d in %s, expected an element of K(%s)",
			res.Degree(), res.Var, ext.BaseVar)
	}
	constCoeff := polyOverFieldConstantCoeff(res)
	if constCoeff == nil {
		return nil, fmt.Errorf("van Hoeij discriminant: resultant has no constant coefficient")
	}
	disc, err := rationalDiscToPoly(constCoeff, ext.BaseVar)
	if err != nil {
		return nil, fmt.Errorf("van Hoeij discriminant: conversion to %s-polynomial failed: %w", ext.BaseVar, err)
	}
	return disc, nil
}

// vanHoeijCandidatePrimes returns df together with the discriminant D it was derived from.
//
// df is the set of monic irreducible k in K[x] with k^2 | D. An empty df is the honest and
// common answer (see the file comment) and callers must treat it as "the basis is
// {1, y, ..., y^(n-1)}", not as a failure.
//
// METHOD. Squarefree decomposition gives D = u * prod_i s_i^i. An irreducible k divides D with
// multiplicity m exactly when k | s_m, so k^2 | D exactly when k | s_i for some i >= 2. Only the
// s_i with i >= 2 are factored into irreducibles; the squarefree part s_1, which is the bulk of
// D, is never factored. This is exact, not a heuristic narrowing.
func vanHoeijCandidatePrimes(ext *AlgebraicExtension) ([]*polynomial.PolyOverField, *polynomial.PolyOverField, error) {
	disc, err := vanHoeijDiscriminant(ext)
	if err != nil {
		return nil, nil, err
	}
	sqFactors, err := polynomial.Squarefree(disc)
	if err != nil {
		return nil, nil, fmt.Errorf("van Hoeij candidate primes: squarefree factorization failed: %w", err)
	}
	// Squarefree returns [u, s_1, s_2, ...] with u the unit/content.
	var df []*polynomial.PolyOverField
	for i := 2; i < len(sqFactors); i++ {
		s := sqFactors[i]
		if s == nil || s.Degree() <= 0 {
			continue
		}
		irr, err := polynomial.FactorUnivariateQ(s)
		if err != nil {
			return nil, nil, fmt.Errorf("van Hoeij candidate primes: factoring the multiplicity-%d part failed: %w", i, err)
		}
		for _, k := range irr {
			if k == nil || k.Degree() <= 0 {
				continue // units carry no place
			}
			m, ok := monicPolyOverField(k)
			if !ok {
				return nil, nil, fmt.Errorf("van Hoeij candidate primes: could not normalize factor %s monic", k.String())
			}
			dup := false
			for _, have := range df {
				if monicPolyOverFieldEqual(have, m) {
					dup = true
					break
				}
			}
			if dup {
				continue
			}
			df = append(df, m)
		}
	}
	return df, disc, nil
}

// polyOverFieldConstantCoeff extracts the t^0 coefficient, which may live in Const or as an
// Exp == 0 term depending on how the polynomial was built.
func polyOverFieldConstantCoeff(p *polynomial.PolyOverField) *polynomial.RationalFunc {
	if p == nil {
		return nil
	}
	for t := p.Head; t != nil; t = t.Next {
		if t.Exp == 0 && t.Coeff != nil {
			return t.Coeff
		}
	}
	if p.Const != nil {
		return p.Const
	}
	return nil
}
