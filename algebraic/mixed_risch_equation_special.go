package algebraic

import "ferratica/polynomial"

// The exponent q of θ in the denominator E of Bronstein 1990, p.162: the special places above
// θ = 0 in the exponential case (Prop 3.4, p.161). Part of the Risch equation on a radical curve
// (Ferratica-a0n0w); see mixed_risch_equation.go for the setting and the soundness rules.

// thetaOrderAtZero returns ν_θ(c) for c ≠ 0 in k(θ).
func thetaOrderAtZero(c *polynomial.RationalFunc, theta string) (int, bool) {
	num, den, ok := thetaFraction(c, theta)
	if !ok || polyOverFieldVanishes(num) {
		return 0, false
	}
	eN, _, okN := thetaLowTerm(num)
	eD, _, okD := thetaLowTerm(den)
	return eN - eD, okN && okD
}

// minOrderAtZero returns min_i (scale·ν_θ(c_i·m_i) + step·i) over the nonzero coordinates, with
// m_i = d_i when basis is set. zero reports u = 0.
func (p *mixedRischProblem) minOrderAtZero(u mrElem, basis bool, scale, step int) (ord int, zero, ok bool) {
	zero = true
	for i, c := range u {
		if c == nil || c.IsZero() {
			continue
		}
		if basis {
			c = c.Mul(p.base.dI[i])
		}
		o, ok := thetaOrderAtZero(c, p.cv.theta)
		if !ok {
			return 0, false, false
		}
		if v := scale*o + step*i; zero || v < ord {
			ord, zero = v, false
		}
	}
	return ord, zero, true
}

// specialExponent returns q with θ^q·z integral at θ = 0 for every solution z (exponential case,
// Prop 3.4, p.161), or a heuristic q with a gap recorded.
//
// Use θ as the Puiseux variable. Put a=θ^e a_e U with U(0)=1,
// y=b θ^(e/n) U^(1/n), b^n=a_e. All orders are in (1/r)Z for
// r=n/gcd(n,e). If a solution starts with X θ^(-j) below both 0
// and the order of g, its leading derivative has coefficient
// DX - j η' X, nonzero by the exponential monomial property and norms.
// Hence f must have order zero on that branch, with constant term
//
//	F(b) = j η' - DX/X.
//
// Check this identity in the weight space of the actual residue
// factor. A polar branch cannot give an exceptional order.
func (p *mixedRischProblem) specialExponent() (int, string) {
	n := p.base.n
	og, gZero, ok := p.minOrderAtZero(p.g, true, 1, 0)
	if !ok || gZero {
		return 0, "the order of g at θ = 0 could not be read"
	}
	e0, _, ok := thetaLowTerm(p.base.radicand)
	if !ok {
		return 0, "the order of the radicand at θ = 0 could not be read"
	}
	q := 0
	if -og > q {
		q = -og
	}
	// Positive order on every sheet also handles a partially ramified
	// fibre. Cancellation of the leading term of Dz at a pole would
	// make a nonzero multiple of η' a logarithmic derivative by norms.
	if w, zero, read := p.minOrderAtZero(p.f, false, n, e0); read && (zero || w > 0) {
		p.note("f vanishes above θ = 0, so q = max(0, −O_0(g)) by Prop 3.4(ii)")
		return q, ""
	}
	f, ok := p.cv.fibre(true)
	if !ok {
		p.gap("could not certify the residue factors at θ = 0 (Prop 3.4)")
		return q + 1, ""
	}
	terms, ok := f.expand(p.f, 0)
	if !ok {
		p.gap("could not expand f above θ = 0")
		return q + 1, ""
	}
	for _, place := range f.places {
		if terms.highest(place, 0) > 0 {
			continue
		}
		w, ok := p.exceptionalWeight(f, place, terms)
		if !ok {
			p.gap("the leading equation at θ = 0 was not decided (Def 3.2)")
			continue
		}
		q = max(q, ceilDivInt(w, n))
	}
	p.note("Prop 3.4(iii): leading equations on %d residue factors at θ = 0 (index %d) give q = %d", len(f.places), f.r, q)
	return q, ""
}

// Recover the maximal power up to a rational unit, checking the
// identity before using the squarefree multiplicities in a proof.
func mrSpecialPower(a *polynomial.RationalFunc, x string, d int) (int, *polynomial.RationalFunc, *polynomial.RationalFunc, bool) {
	if d == 1 {
		return 1, polynomial.NewRationalOne(), nil, true
	}
	num, den, ok := thetaFraction(a, x)
	if !ok {
		return 0, nil, nil, false
	}
	common, ok := mrGCD(num, den)
	if !ok || common.Degree() != 0 {
		return 0, nil, nil, false
	}
	layers := [2][]*polynomial.PolyOverField{}
	for i, part := range []*polynomial.PolyOverField{num, den} {
		if part.Degree() < 1 {
			continue
		}
		sf, err := polynomial.Squarefree(part)
		if err != nil {
			return 0, nil, nil, false
		}
		layers[i] = sf
		for k := 1; k < len(sf); k++ {
			if sf[k] != nil && sf[k].Degree() > 0 {
				d = mrIntGCD(d, k)
			}
		}
	}
	h := polynomial.NewRationalOne()
	for i, sf := range layers {
		for k := 1; k < len(sf); k++ {
			if sf[k] == nil || sf[k].Degree() < 1 {
				continue
			}
			v, err := polyOverFieldToRationalFuncExact(sf[k])
			if err != nil || v == nil || v.IsZero() {
				return 0, nil, nil, false
			}
			if i == 1 {
				v = v.Inv()
			}
			h = h.Mul(powRationalFunc(v, k/d))
		}
	}
	h = h.Simplify()
	c := a.Div(powRationalFunc(h, d)).Simplify()
	if _, rational := mxRFRat(c); rational {
		return d, h, c, !c.IsZero()
	}
	// The monic squarefree layers account for every prime involving x.
	// Their unit may still depend on earlier generators. Descend through
	// that unit, taking the gcd with the exponent found so far.
	if d == 1 {
		return 1, polynomial.NewRationalOne(), nil, true
	}
	vars := map[string]bool{}
	polyMVVariablesInto(c.Num, vars)
	polyMVVariablesInto(c.Den, vars)
	if len(vars) == 0 || vars[x] {
		return 0, nil, nil, false
	}
	next := ""
	for v := range vars {
		if next == "" || v < next {
			next = v
		}
	}
	e, b, unit, ok := mrSpecialPower(c, next, d)
	if !ok {
		return 0, nil, nil, false
	}
	if e == 1 {
		return 1, polynomial.NewRationalOne(), nil, true
	}
	root := powRationalFunc(h, d/e).Mul(b).Simplify()
	return e, root, unit, unit.Mul(powRationalFunc(root, e)).Sub(a).Simplify().IsZero()
}
