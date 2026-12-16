package algebraic

import (
	"math/big"

	"ferratica/polynomial"
)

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
// The normalized trace to Q(x) replaces DX/X by Dlog(Norm X)/[L:k].
// Thus μ of the normalized trace of F must equal j. This is the
// leading-coefficient argument of Prop 3.4(iii), now allowing a
// ramification index and a residue extension. Including the constant
// term of a polar branch can only enlarge the bound.
func (p *mixedRischProblem) specialExponent() (int, string) {
	n := p.base.n
	og, gZero, ok := p.minOrderAtZero(p.g, true, 1, 0)
	if !ok || gZero {
		return 0, "the order of g at θ = 0 could not be read"
	}
	e0, aLow, ok := thetaLowTerm(p.base.radicand)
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
	traces, ok := p.specialFibreTraces(e0, aLow)
	if !ok {
		p.gap("could not certify all residue factors and traces at θ = 0 (Prop 3.4)")
		return q + 1, ""
	}
	r := n / mrIntGCD(n, e0)
	for _, trace := range traces {
		m, status := p.shell.logDerivativeCoefficient(trace)
		if status == mixedExpCoefficientDeclined {
			p.gap("μ of a normalized trace at θ = 0 was not decided (Def 3.2)")
			continue
		}
		if status != mixedExpCoefficientDefined || m.Sign() <= 0 {
			continue
		}
		order := new(big.Rat).Mul(m, big.NewRat(int64(r), 1))
		if !order.IsInt() {
			continue
		}
		if j, ok := p.exceptionalOrder(order, "above θ = 0"); ok && (j-1)/r+1 > q {
			q = (j-1)/r + 1
		}
	}
	p.note("Prop 3.4(iii): normalized traces on %d residue factors at θ = 0 (index %d) give q = %d", len(traces), r, q)
	return q, ""
}

// Write a_e=c h^d where d is the gcd of n, e and all finite orders
// of a_e. For each root ζ of Z^d-c the possible residues w of
// y^r/θ^(e r/n) satisfy w^m=h ζ with m=n/(r d). This is irreducible
// over Qbar(x): the orders of h together with m have gcd 1, excluding
// every power obstruction (Lang VI §9 Thm 9.1). Consequently the
// normalized trace kills every power of b except multiples of n/d.
// On b^(j n/d) it is h^j times the mean of ζ^j over its Q-orbit.
func (p *mixedRischProblem) specialFibreTraces(e int, a *polynomial.RationalFunc) ([]*polynomial.RationalFunc, bool) {
	return p.fibreTraces(e, a, func(i int) (*polynomial.RationalFunc, bool) {
		return p.specialConstantTerm(i, e, a)
	})
}

// coefficient(i) gives the coefficient of b^i in the constant
// Puiseux term. The residue algebra is the same at either end.
func (p *mixedRischProblem) fibreTraces(e int, a *polynomial.RationalFunc, coefficient func(int) (*polynomial.RationalFunc, bool)) ([]*polynomial.RationalFunc, bool) {
	n := p.base.n
	d, h, c, ok := mrSpecialPower(a, p.cv.x, mrIntGCD(n, e))
	if !ok {
		return nil, false
	}
	coeff := make([]*polynomial.RationalFunc, d)
	for j := range coeff {
		v, ok := coefficient(j * (n / d))
		if !ok {
			return nil, false
		}
		coeff[j] = v.Mul(powRationalFunc(h, j)).Simplify()
	}
	if d == 1 {
		return coeff, true
	}
	P := polynomial.NewPolyOverFieldMonomial("z", polynomial.NewRationalOne(), d).Sub(polynomial.NewPolyOverFieldConst(c))
	factors, certified, err := polynomial.FactorUnivariateQCertified(P)
	if err != nil || !certified {
		return nil, false
	}
	var traces []*polynomial.RationalFunc
	covered := 0
	for _, factor := range factors {
		if factor.Degree() < 1 {
			continue
		}
		sums, err := residueRootPowerSums(factor, d-1)
		if err != nil {
			return nil, false
		}
		v := polynomial.NewRationalZero()
		for j, entry := range coeff {
			mean := new(big.Rat).Quo(sums[j], sums[0])
			v = v.Add(entry.Mul(polynomial.NewRationalConst(mean)))
		}
		traces = append(traces, v.Simplify())
		covered += factor.Degree()
	}
	return traces, covered == d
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
	_, rational := mxRFRat(c)
	return d, h, c, rational && !c.IsZero()
}

// Coefficient of θ^0 in f_i θ^(ei/n) U^(i/n). A pole in one
// coordinate may cancel on just one sheet, so include every term
// through the exact pole order before taking traces.
func (p *mixedRischProblem) specialConstantTerm(i, e int, a *polynomial.RationalFunc) (*polynomial.RationalFunc, bool) {
	f := p.f[i]
	if f == nil || f.IsZero() {
		return polynomial.NewRationalZero(), true
	}
	theta, n := p.cv.theta, p.base.n
	num, den, ok := thetaFraction(f, theta)
	if !ok {
		return nil, false
	}
	lo, _, okN := thetaLowTerm(num)
	ld, _, okD := thetaLowTerm(den)
	if !okN || !okD || e*i%n != 0 {
		return nil, false
	}
	m := ld - lo - e*i/n
	if m < 0 {
		return polynomial.NewRationalZero(), true
	}
	series := seriesQuotient(coeffsFromPoly(num, lo+m+1)[lo:], coeffsFromPoly(den, ld+m+1)[ld:], m)
	if i == 0 || m == 0 {
		return series[m], true
	}
	unit := coeffsFromPoly(p.base.radicand, e+m+1)[e:]
	for k, v := range unit {
		unit[k] = v.Div(a).Simplify()
	}
	power := seriesRationalPower(unit, big.NewRat(int64(i), int64(n)), m)
	value := polynomial.NewRationalZero()
	for k, v := range series {
		value = value.Add(v.Mul(power[m-k]))
	}
	return value.Simplify(), true
}
