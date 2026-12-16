package polynomial

import "fmt"

// Partial fraction orders o_ij(gamma) of Singer-Saunders-Caviness section 7, p. 983.
//
// Source image: EXTENSION_OF_LIOUVILLE'S THEOREM/..._Page_18.png = journal p. 983.
//
//	"Given any theta_ij, we can write gamma in its partial fraction decomposition with respect
//	 to theta_ij over the field C(x)(theta_11, ..., hat theta_ij, ..., theta_rm_r). (Where ^
//	 over an element means this element is omitted). Let
//
//	   gamma = A_{-m} theta_ij^{-m} + ... + A_0 + ... + A_l theta_ij^l
//	             + sum_{a,b} P_ab(theta_ij) / Q_b(theta_ij)^{n_ab}
//
//	 where Q_b is an irreducible polynomial in theta_ij, not equal to theta_ij. We define
//	 o_ij(gamma) = max(m, l)."
//
// The paper then claims, and proves at the end of section 7, that for v of rank s appearing in
// (7.1),
//
//	|n_sj| <= o_sj(gamma)   for 1 <= j <= m_s.
//
// THIS BOUND HOLDS AT THE TOP RANK s ONLY. Example 7.1 (p. 983) is the paper's own counterexample
// for lower ranks: in E = C(x, exp x, exp(-exp(2x)+x)) with gamma = exp(-exp(2x)+x), the
// generator theta_1 = exp x does not occur in gamma at all, so o_1(gamma) = 0, yet theta_1
// appears in v with exponent n_1 = -1. Lower-rank exponents must come from Proposition 6.2
// instead. TestPartialFractionOrderExample71LowerRankBoundFails pins that.
//
// COMPUTING m AND l. Reduce gamma to lowest terms as N/D in the variable theta. Because the Q_b
// are irreducible and distinct from theta, the theta^{-1}, ..., theta^{-m} terms are exactly the
// pole at theta = 0, so m is the multiplicity of theta as a factor of D. The polynomial part
// A_0 + ... + A_l theta^l is the quotient of the Euclidean division of N by D, so
// l = deg_theta(N) - deg_theta(D) when that is nonnegative and l = 0 otherwise.

// PartialFractionOrder computes o(gamma) with respect to the variable theta: max(m, l) where m
// is the order of the pole of gamma at theta = 0 and l is the degree of its polynomial part in
// theta.
//
// An element free of theta has order 0.
func PartialFractionOrder(gamma *RationalFunc, theta string) (int, error) {
	m, l, err := partialFractionPoleAndDegree(gamma, theta)
	if err != nil {
		return 0, err
	}
	if m > l {
		return m, nil
	}
	return l, nil
}

// partialFractionPoleAndDegree returns (m, l) separately: m is the pole order at theta = 0 and
// l is the degree of the polynomial part. Both are nonnegative.
func partialFractionPoleAndDegree(gamma *RationalFunc, theta string) (int, int, error) {
	if gamma == nil {
		return 0, 0, fmt.Errorf("PartialFractionOrder: nil element")
	}
	if theta == "" {
		return 0, 0, fmt.Errorf("PartialFractionOrder: empty variable name")
	}
	gamma = gamma.Simplify()
	if gamma.IsZero() {
		return 0, 0, nil
	}
	if !rationalFuncDependsOnVar(gamma, theta) {
		// gamma lies in the field with theta omitted: no positive and no negative powers.
		return 0, 0, nil
	}
	if gamma.Num == nil || gamma.Den == nil {
		return 0, 0, fmt.Errorf("PartialFractionOrder: malformed rational function")
	}

	numPoly, err := polyMVToPolyOverFieldByVar(gamma.Num, theta)
	if err != nil {
		return 0, 0, fmt.Errorf("PartialFractionOrder: numerator in %s: %w", theta, err)
	}
	denPoly, err := polyMVToPolyOverFieldByVar(gamma.Den, theta)
	if err != nil {
		return 0, 0, fmt.Errorf("PartialFractionOrder: denominator in %s: %w", theta, err)
	}

	numDeg, numOrd := polyOverFieldDegreeAndOrder(numPoly)
	denDeg, denOrd := polyOverFieldDegreeAndOrder(denPoly)

	// Cancel any common power of theta so that the pole order is read off a reduced fraction.
	// Simplify() does not necessarily clear a shared theta factor across the multivariate
	// representation, so it is done explicitly here.
	shared := numOrd
	if denOrd < shared {
		shared = denOrd
	}
	numDeg -= shared
	denDeg -= shared
	denOrd -= shared

	m := denOrd
	if m < 0 {
		m = 0
	}
	l := numDeg - denDeg
	if l < 0 {
		l = 0
	}
	return m, l, nil
}

// polyOverFieldDegreeAndOrder returns the degree and the order (the lowest exponent carrying a
// nonzero coefficient) of a polynomial in its main variable. The zero polynomial gives (0, 0).
func polyOverFieldDegreeAndOrder(p *PolyOverField) (int, int) {
	if p == nil {
		return 0, 0
	}
	deg := p.Degree()
	ord := 0
	for i := 0; i <= deg; i++ {
		c := coeffAtPolyOverField(p, i)
		if c != nil && !c.Simplify().IsZero() {
			ord = i
			break
		}
	}
	return deg, ord
}

// PartialFractionOrders computes o_ij(gamma) for every generator of the tower, keyed by the
// generator's variable name.
func (t *PurelyExponentialTower) PartialFractionOrders(gamma *RationalFunc) (map[string]int, error) {
	if t == nil {
		return nil, fmt.Errorf("PartialFractionOrders: nil tower")
	}
	out := make(map[string]int, t.TranscendenceDegree())
	for _, group := range t.Levels {
		for _, ext := range group {
			o, err := PartialFractionOrder(gamma, ext.Var)
			if err != nil {
				return nil, err
			}
			out[ext.Var] = o
		}
	}
	return out, nil
}

// TopRankExponentBounds returns the section 7 bounds |n_sj| <= o_sj(gamma) for the generators at
// level s, in the order those generators appear in the tower. The bounds are valid ONLY at the
// top rank of the v being sought; see the package comment above and Example 7.1.
func (t *PurelyExponentialTower) TopRankExponentBounds(gamma *RationalFunc, s int) ([]int, []*Extension, error) {
	if t == nil {
		return nil, nil, fmt.Errorf("TopRankExponentBounds: nil tower")
	}
	if s < 1 || s > len(t.Levels) {
		return nil, nil, fmt.Errorf("TopRankExponentBounds: level %d out of range [1, %d]", s, len(t.Levels))
	}
	gens := t.Levels[s-1]
	bounds := make([]int, len(gens))
	for j, ext := range gens {
		o, err := PartialFractionOrder(gamma, ext.Var)
		if err != nil {
			return nil, nil, err
		}
		bounds[j] = o
	}
	return bounds, gens, nil
}
