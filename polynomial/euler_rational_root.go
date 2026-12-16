package polynomial

import "math/big"

// symbolicEulerRationalRoot proves that the discriminant is a square in K.
// This also recognizes expanded squares such as (a*d-b*c)^2, which the
// monomial-only square test used by the small-degree factorizer misses.
func symbolicEulerRationalRoot(g *PolyMV, variable string) (string, bool) {
	p := convertPolyMVToPolyOverField(g, variable)
	if p == nil || p.Degree() != 2 {
		return "", false
	}
	a, b, c := coeffAtPolyOverField(p, 2), coeffAtPolyOverField(p, 1), coeffAtPolyOverField(p, 0)
	disc := b.Mul(b).Sub(a.Mul(c).Mul(NewRationalFuncFromInt(4))).Simplify()
	if disc.IsZero() {
		return "", false
	}
	n, ok := exactEulerPolynomialSquareRoot(disc.Num)
	if !ok {
		return "", false
	}
	d, ok := exactEulerPolynomialSquareRoot(disc.Den)
	if !ok {
		return "", false
	}
	r := b.Neg().Add(NewRationalFunc(n, d)).Div(a.Mul(NewRationalFuncFromInt(2))).Simplify()
	if !a.Mul(r).Mul(r).Add(b.Mul(r)).Add(c).Simplify().IsZero() {
		return "", false
	}
	return r.String(), true
}

// Recover a polynomial square root by successive leading-term cancellation.
// If h is the leading term of the root and q the terms recovered so far,
// the next term is LT(p-q²)/(2h). Its monomial must strictly decrease in
// graded lexicographic order. Thus the search is finite without a work cap;
// success is certified by the exact identity q²=p.
func exactEulerPolynomialSquareRoot(p *PolyMV) (*PolyMV, bool) {
	if p == nil {
		return nil, false
	}
	if p.IsZero() {
		return polyZero, true
	}
	dense := polyMVToDense(p)
	order := MonomialOrder{Kind: MonomialOrderGrLex, Vars: densePolysVarsUnion([]densePoly{dense})}
	cache := map[string]map[string]int{}
	lead, err := densePolyLeadingTerm(dense, order, cache)
	if err != nil {
		return nil, false
	}
	c := tryRatSqrt(lead.coeff)
	if c == nil {
		return nil, false
	}
	hexp := map[string]int{}
	for v, n := range lead.exp {
		if n%2 != 0 {
			return nil, false
		}
		if n != 0 {
			hexp[v] = n / 2
		}
	}
	q := densePoly{encodeMonomial(hexp): c}
	previous := hexp
	for {
		r := densePolySub(dense, densePolyMul(q, q))
		if len(r) == 0 {
			return densePolyToPolyMV(q), true
		}
		lt, err := densePolyLeadingTerm(r, order, cache)
		if err != nil {
			return nil, false
		}
		exp := map[string]int{}
		for _, v := range order.Vars {
			n := lt.exp[v] - hexp[v]
			if n < 0 {
				return nil, false
			}
			if n != 0 {
				exp[v] = n
			}
		}
		if order.compareMonomial(exp, previous) >= 0 {
			return nil, false
		}
		coeff := new(big.Rat).Quo(lt.coeff, new(big.Rat).Mul(big.NewRat(2, 1), c))
		q[encodeMonomial(exp)] = coeff
		previous = exp
	}
}
