package polynomial

// limitedIntegrateInTower solves Dv + sum c_i*eta_i = f for v in k and constants c_i when k is a tower
// of two or more monomials over the constants and the data mention the top one, for example k = Q(x)(s)
// with s = log(x) and eta = 1/(x*s), the derivative of log(log(x)) (Ferratica-zm7jq).
//
// Bronstein, Sect. 7.2, printed p. 245 (Bronstein/Images/Chapter 7/page_261.png): "Equation (7.30) can
// be considered a parametric Risch differential equation for v and can be solved by the algorithm of
// Sect. 7.1." Here the equation is Dv = c_0*f - sum c_i*eta_i and the solution wanted has c_0 = 1. It
// works in the tower below the top monomial, so the recursion between the Chapter 6 and Chapter 7
// drivers ends at the constants.
//
// rdeDecidedNoSolution is returned only when the whole solution space was computed. A second
// independent choice of constants means that the eta_i are not derivatives of independent primitives,
// against the contract of limitedIntegrateMulti, and is reported as undecided.
func (k *rdeCoeffField) limitedIntegrateInTower(f *RationalFunc, etas []*RationalFunc) (*RationalFunc, []*RationalFunc, rdeDecision) {
	forcing := make([]*RationalFunc, 0, len(etas)+1)
	forcing = append(forcing, k.norm(f))
	for _, e := range etas {
		forcing = append(forcing, k.norm(e.Neg()))
	}
	if functionGeneratorReachable(k.D, k.field, forcing...) != "" {
		return nil, nil, rdeUndecided // an algebraic function: limitedIntegrateAlgebraic has the say
	}
	sols, complete, _, err := k.paramSolve(rationalZero, forcing)
	if err != nil {
		return nil, nil, rdeUndecided
	}
	spanning := make([]paramPolySol, len(sols))
	for i, s := range sols {
		spanning[i] = paramPolySol{c: s.c, y: NewPolyOverFieldConst(s.y)}
	}
	y, cs, found, err := pinForcingCoefficient(spanning, len(forcing), k.zeroStatus, k.norm, normalizePolyOverFieldInput)
	switch {
	case err != nil:
		return nil, nil, rdeUndecided
	case !found && complete:
		return nil, nil, rdeDecidedNoSolution
	case !found:
		return nil, nil, rdeUndecided
	}
	for _, s := range sols {
		for i := range forcing {
			if k.zeroStatus(k.norm(s.c[i].Sub(s.c[0].Mul(cs[i])))) != rdeSolved {
				return nil, nil, rdeUndecided
			}
		}
	}
	v, constants := k.norm(getCoeffAtDegree(y, 0)), cs[1:]
	for _, c := range constants {
		if k.zeroStatus(k.norm(k.D.DerivRationalFunc(c))) != rdeSolved {
			return nil, nil, rdeUndecided
		}
	}
	if k.zeroStatus(k.norm(k.D.DerivRationalFunc(v).Add(rdeSum(constants, etas)).Sub(f))) != rdeSolved {
		return nil, nil, rdeUndecided
	}
	return v, constants, rdeSolved
}
