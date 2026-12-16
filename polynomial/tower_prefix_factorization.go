package polynomial

import "math/big"

// Factoring over a tower through its prefixes (Ferratica-qf8ih).
//
// factorOverTower finds the factors of g over K = Q(a_1, …, a_n) from the Q-norm of g, whose
// degree is deg(g)·[K:Q]. Past shiftedNormDegreeCeiling it tries no shift at all, and the
// unshifted norm of a polynomial with rational coefficients is the perfect power g^[K:Q], from
// which nothing splits: 27648 z^6 + 1 came back "irreducible" over the degree-36 splitting field
// of 10976 z^6 + 49 z^3 + 1, which contains all six of its roots, so the common residue field of
// (x^2+1)^(1/3)/((x^2+x+2)(x^2+3)) was never built.
//
// Two exact steps make such a polynomial split without the big norm:
//
//  1. A factor over a prefix K_i = Q(a_1, …, a_i) is a factor over K, and the norm that finds it
//     has degree deg(g)·[K_i:Q] only. The polynomial is factored over the prefixes in turn, each
//     piece being refined over the next one while its norm degree stays inside the ceiling.
//
//  2. When the top level is a pure radical, c^n = d with d in the prefix k = K_{n-1}, and a piece
//     is the binomial z^n − e with e in k, the roots of z^n − e in k(c) are sought as h·c^j: for
//     j = 0, …, n−1 the polynomial w^n − e·d^(−j) is factored over k (norm degree n·[k:Q]), and
//     n linear factors give the n roots h_1 c^j, …, h_n c^j. This direction needs no hypothesis:
//     (h c^j)^n = h^n d^j = e, and each root is substituted back exactly. Lang, Algebra, Ch. VI
//     §8 Thm 8.2 (p.295) is why the search is the right one: when k contains the n-th roots of
//     unity, k(e^(1/n)) ⊂ k(d^(1/n)) exactly when e = h^n d^j. A miss proves nothing here and
//     leaves the piece to the ordinary factorization.
//
// The result is a list of factors of g over K whose product is g up to a constant. It can be
// coarser than the irreducible factorization, exactly as factorOverTower's can; the callers
// already treat a nonlinear factor as "adjoin a root" and certify the finished tower as a field.

// factorOverTowerThroughPrefixes factors g over sf's tower by the two steps above, falling back
// to factorOverNestedExtensionOpt for every piece they do not split.
func factorOverTowerThroughPrefixes(g *PolyOverField, sf *SplitField, forceShift bool) ([]*PolyOverField, error) {
	ext := sf.ext
	levels := ext.Levels
	pieces := []*PolyOverField{g}
	prefixDim := 1
	for n := 1; n < len(levels); n++ {
		prefixDim *= levels[n-1].Degree
		prefix := &NestedAlgebraicExtension{Levels: levels[:n:n], WorkBudget: ext.WorkBudget}
		var next []*PolyOverField
		for _, p := range pieces {
			if p.Degree() < 2 || p.Degree()*prefixDim > shiftedNormDegreeCeiling {
				next = append(next, p)
				continue
			}
			next = append(next, completeFactorsOrSelf(p, prefix)...)
		}
		pieces = next
	}
	var out []*PolyOverField
	for _, p := range pieces {
		if p.Degree() < 2 {
			out = append(out, p)
			continue
		}
		if linear, ok := sf.radicalLevelBinomialRoots(p); ok {
			out = append(out, linear...)
			continue
		}
		facs, err := factorOverNestedExtensionOpt(p, ext, p.Var, forceShift)
		if err != nil {
			return nil, err
		}
		out = append(out, facs...)
	}
	return out, nil
}

// completeFactorsOrSelf returns the nonconstant factors of p over ext when their degrees add up
// to deg(p), and p itself otherwise (an error, a spent budget, a degenerate list). A nonlinear
// factor of a list that did split is factored again until nothing splits further: the
// single-level factorizer returns z^3 − 8 over Q(ω) as (z − 2)(z^2 + 2z + 4) and splits the
// quadratic only when asked about it on its own.
func completeFactorsOrSelf(p *PolyOverField, ext *NestedAlgebraicExtension) []*PolyOverField {
	facs, err := factorOverNestedExtensionOpt(p, ext, p.Var, true)
	if err != nil {
		return []*PolyOverField{p}
	}
	var kept []*PolyOverField
	total := 0
	for _, f := range facs {
		if f != nil && f.Degree() >= 1 {
			kept = append(kept, f)
			total += f.Degree()
		}
	}
	if total != p.Degree() || len(kept) < 2 {
		return []*PolyOverField{p}
	}
	var out []*PolyOverField
	for _, f := range kept {
		if f.Degree() < 2 {
			out = append(out, f)
			continue
		}
		out = append(out, completeFactorsOrSelf(f, ext)...)
	}
	return out
}

// radicalLevelBinomialRoots is step 2: the n roots of p = p_n z^n + p_0 in the tower, as linear
// factors z − root, when the top level is c^n = d with d below it, −p_0/p_n = e lies below it, and
// e·d^(−j) has n n-th roots below it for some j. ok = false means "not found", never "no roots".
func (sf *SplitField) radicalLevelBinomialRoots(p *PolyOverField) ([]*PolyOverField, bool) {
	levels := sf.ext.Levels
	top := len(levels) - 1
	if top < 1 {
		return nil, false
	}
	n := levels[top].Degree
	m := levels[top].MinPoly
	if n < 2 || p.Degree() != n || m == nil || m.Degree() != n || !isBinomialPoly(p) || !isBinomialPoly(m) {
		return nil, false
	}
	prefixDim := sf.Dim / n
	if n*prefixDim > shiftedNormDegreeCeiling {
		return nil, false
	}
	e, ok := sf.negatedConstOverLead(p)
	if !ok || !sf.inPrefix(e, top) {
		return nil, false
	}
	d, ok := sf.negatedConstOverLead(m)
	if !ok || !sf.inPrefix(d, top) || sf.IsZeroVec(d) {
		return nil, false
	}
	c, ok := sf.coeffToCoords(NewRationalFunc(NewPolyVar(levels[top].Var), polyOne))
	if !ok {
		return nil, false
	}
	pCoeffs := make([][]*big.Rat, n+1)
	for i := 0; i <= n; i++ {
		v, cok := sf.coeffToCoords(coeffAtPolyOverField(p, i))
		if !cok {
			return nil, false
		}
		pCoeffs[i] = v
	}
	prefix := &NestedAlgebraicExtension{Levels: levels[:top:top], WorkBudget: sf.ext.WorkBudget}
	q, cPow := e, sf.One() // q = e·d^(−j), cPow = c^j
	for j := 0; j < n; j++ {
		if j > 0 {
			if q, ok = sf.quotient(q, d); !ok {
				return nil, false
			}
			if cPow, ok = sf.Mul(cPow, c); !ok {
				return nil, false
			}
		}
		w := NewPolyOverFieldMonomial(p.Var, rationalOne, n).
			Sub(NewPolyOverFieldConst(NewRationalFunc(sf.coordsToPolyMV(q), polyOne)))
		facs := completeFactorsOrSelf(w, prefix)
		if len(facs) != n {
			continue
		}
		var linear []*PolyOverField
		seen := map[string]bool{}
		for _, f := range facs {
			if f.Degree() != 1 {
				break
			}
			h, hok := sf.linearFactorRootCoords(f)
			if !hok {
				break
			}
			root, rok := sf.Mul(h, cPow)
			if !rok {
				break
			}
			val, vok := sf.EvalEmbeddedPolyAtRoot(pCoeffs, root)
			if !vok || !sf.IsZeroVec(val) || seen[coordKey(root)] {
				break
			}
			seen[coordKey(root)] = true
			linear = append(linear, NewPolyOverFieldMonomial(p.Var, rationalOne, 1).
				Sub(NewPolyOverFieldConst(NewRationalFunc(sf.coordsToPolyMV(root), polyOne))))
		}
		if len(linear) == n {
			return linear, true
		}
	}
	return nil, false
}

// isBinomialPoly reports whether p has only its leading and constant terms.
func isBinomialPoly(p *PolyOverField) bool {
	for i := 1; i < p.Degree(); i++ {
		if c := coeffAtPolyOverField(p, i); c != nil && !c.IsZero() {
			return false
		}
	}
	return true
}

// negatedConstOverLead returns −p_0/p_lead as a field element.
func (sf *SplitField) negatedConstOverLead(p *PolyOverField) ([]*big.Rat, bool) {
	lead, ok := sf.coeffToCoords(p.LeadingCoeff())
	if !ok {
		return nil, false
	}
	c0, ok := sf.coeffToCoords(coeffAtPolyOverField(p, 0))
	if !ok {
		return nil, false
	}
	neg := make([]*big.Rat, len(c0))
	for i := range c0 {
		neg[i] = new(big.Rat).Neg(c0[i])
	}
	return sf.quotient(neg, lead)
}

// inPrefix reports whether the element has no coordinate on a monomial involving level `level`
// or a higher one, i.e. lies in Q(a_1, …, a_level).
func (sf *SplitField) inPrefix(v []*big.Rat, level int) bool {
	for i, mono := range sf.Monos {
		if v[i].Sign() == 0 {
			continue
		}
		for l := level; l < len(mono); l++ {
			if mono[l] != 0 {
				return false
			}
		}
	}
	return true
}
