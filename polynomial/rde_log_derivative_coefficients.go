package polynomial

// The parametric logarithmic derivative problem when the data are polynomials in the top generator
// (Bronstein, Sect. 7.3, p.253, and Sect. 5.12, pp.176-177).
//
// Let k = k0(s), s a monomial over k0, and alpha = sum m_i*eta_i + Dz/z with m_i in Z and z in k*.
// Write z = w * prod p_j^{e_j} with w in k0* and p_j irreducible in k0[s]. At a normal p_j the term
// e_j*Dp_j/p_j has a simple pole and nothing else in Dz/z has a pole there (Theorem 4.4.2, p.119). When
// alpha and the eta_i are polynomials in s, or in s and 1/s for a hyperexponential s, they have no pole at
// a normal polynomial, so every normal p_j has e_j = 0 and only the special ones remain:
//
//	s primitive:        Dz/z = Dw/w
//	s hyperexponential: Dz/z = Dw/w + j*Ds/s
//	s hypertangent:     Dz/z = Dw/w + 2*j*eta_s*s     (z = w*(s^2+1)^j, sqrt(-1) not in k)
//
// Dw/w and Ds/s lie in k0. So the coefficients of the powers s^n, n != 0, give linear equations for the
// m_i (and j) over Q, and the coefficient of s^0 gives the same question in k0:
//
//	alpha_0 = sum m_i*eta_{i,0} + Dw/w (+ j*Ds/s).
//
// The case where alpha and the eta_i are free of s is the descent that existed before; this one decides
// exp(x+log(x)^2), whose question is -2*log(x)/x = m*1 + Dz/z over C(x)(log x).

// logDerivativeSplit is an element of k split into its coefficient of s^0 and the rest.
type logDerivativeSplit struct{ constant, rest *RationalFunc }

// splitForLogDerivative returns the split of every element, or ok = false when one of them has a pole
// at a normal polynomial of k0[s], or when k is not k0(s) with s one of the three monomials above.
func (k *rdeCoeffField) splitForLogDerivative(elems []*RationalFunc) (split []logDerivativeSplit, sub *rdeCoeffField, info *MonomialInfo, ok bool) {
	sub, info, ok = k.sub()
	if !ok || info == nil || isAlgebraicFunctionGenerator(k.top, k.D, k.functionField()) {
		return nil, nil, nil, false
	}
	hyperexponential := info.Type == MonomialTypeHyperexponential
	switch {
	case info.Type == MonomialTypePrimitive:
	case hyperexponential || rdeIsTangent(info):
		if info.Lambda == nil || info.Lambda.IsZero() || !hyperexponential && !k.sqrtMinusOneExcluded() {
			return nil, nil, nil, false
		}
	default:
		return nil, nil, nil, false
	}
	for _, e := range elems {
		if c, canonical := k.canonicalOverFunctions(e); canonical {
			e = c
		}
		for _, v := range rdeSortedVariables(e) {
			if !k.isGeneratorOrParameter(v) {
				return nil, nil, nil, false // a constant that may satisfy a relation (log 2, log 4)
			}
		}
		coeffs, ok := laurentCoefficientsInTop(convertPolyMVToPolyOverField(e.Num, k.top), convertPolyMVToPolyOverField(e.Den, k.top), k.top)
		if !ok {
			return nil, nil, nil, false
		}
		for n := range coeffs {
			if n < 0 && !hyperexponential {
				return nil, nil, nil, false
			}
		}
		c := coeffs[0]
		if c == nil {
			c = rationalZero
		}
		split = append(split, logDerivativeSplit{constant: c, rest: e.Sub(c).Simplify()})
	}
	return split, sub, info, true
}

// isGeneratorOrParameter reports whether v is a generator of the tower or a declared parameter. Together
// with a canonical form over the algebraic generators, these have no relation over Q that is not visible.
func (k *rdeCoeffField) isGeneratorOrParameter(v string) bool {
	for _, fld := range []*DifferentialField{k.field, k.rootField} {
		if fld == nil {
			continue
		}
		if v == fld.BaseVar || fld.GetExtension(v) != nil && fld.GetAlgebraicConstant(v) == nil {
			return true
		}
		for _, p := range fld.FreeParameters.Declared() {
			if p == v {
				return true
			}
		}
	}
	return false
}

// coefficientsRefuteLogDerivative returns true only when the comparison of coefficients in the top
// generator proves that alpha = sum m_i*eta_i + Dz/z has no solution (see the comment at the top).
func (k *rdeCoeffField) coefficientsRefuteLogDerivative(alpha *RationalFunc, etas []*RationalFunc) bool {
	split, sub, info, ok := k.splitForLogDerivative(append([]*RationalFunc{alpha}, etas...))
	if !ok {
		return false
	}
	var rests, constants []*RationalFunc
	for _, e := range split[1:] {
		rests, constants = append(rests, e.rest), append(constants, e.constant)
	}
	switch {
	case info.Type == MonomialTypeHyperexponential:
		constants = append(constants, info.Lambda)
	case rdeIsTangent(info):
		s := NewRationalFunc(NewPolyVar(k.top), polyOne)
		rests = append(rests, s.Mul(info.Lambda).Mul(NewRationalFuncFromInt(2)).Simplify())
	}
	if in, ok := rdeQSpanContains(split[0].rest, rests); ok && !in {
		return true
	}
	return sub.refuteParametricLogDerivative(split[0].constant, constants)
}

// coefficientsParametricLogDerivative decides alpha = m*eta + Dz/z when the coefficients in the top
// generator fix m, that is, when eta mentions it. ok = false leaves the question to the caller.
func (k *rdeCoeffField) coefficientsParametricLogDerivative(alpha, eta *RationalFunc) (m int, z *RationalFunc, d rdeDecision, ok bool) {
	split, sub, info, ok := k.splitForLogDerivative([]*RationalFunc{alpha, eta})
	if !ok || split[1].rest.IsZero() || rdeIsTangent(info) {
		return 0, nil, rdeUndecided, false
	}
	m, d = k.integerConstant(split[0].rest.Div(split[1].rest))
	if d != rdeSolved {
		return 0, nil, d, d == rdeDecidedNoSolution
	}
	rest := split[0].constant.Sub(NewRationalFuncFromInt(m).Mul(split[1].constant)).Simplify()
	if info.Type == MonomialTypePrimitive {
		z, d = sub.logDerivative(rest)
		return m, z, d, d != rdeUndecided
	}
	j, w, d := sub.parametricLogDerivativeWitness(rest, info.Lambda)
	if d != rdeSolved {
		return 0, nil, d, d == rdeDecidedNoSolution
	}
	s := NewRationalFunc(NewPolyVar(k.top), polyOne)
	if j >= 0 {
		return m, w.Mul(rationalFuncPow(s, j)).Simplify(), rdeSolved, true
	}
	return m, w.Div(rationalFuncPow(s, -j)).Simplify(), rdeSolved, true
}
