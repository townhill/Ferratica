package polynomial

import (
	"fmt"
	"math/big"
)

// Explicit rendering of a RootSum over a quadratic with no linear term (Ferratica-xxwqk).
//
// A log part flagged ExplicitRootPair means
//
//	sum_{p2*z^2 + p0 = 0} z * log(A + z*B),   A, B free of z,
//
// and its two roots are +r and -r for ANY r with r^2 = -p0/p2. Writing the two terms out,
//
//	r*log(A + r*B) - r*log(A - r*B),
//
// is the same sum, not a transformation of it: no logarithms are merged, so no branch question
// arises (Corless-Jeffrey, pdf/Corless_Jeffrey_The_Unwinding_Number_SIGSAM_Bulletin_1996.pdf,
// p.28, concerns combining logs, which this does not do), and which square root r denotes does
// not matter because the expression is symmetric under r -> -r up to the order of the two terms.
// Over a parametric K the sign of -p0/p2 is unknown (a real-form choice between log and atan
// would need it), so this form is the explicit one that is always valid. Unlike the Σ notation
// it is parseable, so callers that re-parse an inner integral (the u = x^2 reduction of an odd
// cofactor over an even quartic, the parameter-instantiation verifier) can use it.

// formatExplicitQuadraticRootPair returns the explicit form above, or "" when the log part does
// not have that shape (then the caller keeps the Σ notation).
//
// constantNorm (LogPart.ExplicitRootPairConstantNorm) says (A + r*B)(A - r*B) is a constant; the
// pair is then 2*r*log(A + r*B) - r*log(norm), and the second term is dropped as a constant.
func formatExplicitQuadraticRootPair(coeffPoly, argPoly *PolyOverField, constantNorm bool, variable string) string {
	coeffPoly = normalizePolyOverFieldInput(coeffPoly)
	argPoly = normalizePolyOverFieldInput(argPoly)
	if coeffPoly == nil || argPoly == nil || coeffPoly.Degree() != 2 || coeffPoly.Var == "" {
		return ""
	}
	zVar := coeffPoly.Var
	var p2, p0 *RationalFunc
	if coeffPoly.Const != nil {
		p0 = coeffPoly.Const
	}
	for t := coeffPoly.Head; t != nil; t = t.Next {
		switch t.Exp {
		case 2:
			p2 = t.Coeff
		case 1:
			if t.Coeff != nil && !t.Coeff.IsZero() {
				return "" // the roots are not +-r
			}
		case 0:
			p0 = t.Coeff
		default:
			return ""
		}
	}
	if p2 == nil || p2.IsZero() || p0 == nil || p0.IsZero() {
		return ""
	}
	for _, c := range []*RationalFunc{p2, p0} {
		if polyMVContainsVarLocal(c.Num, zVar) || polyMVContainsVarLocal(c.Den, zVar) {
			return ""
		}
	}
	coef, inside, ok := squareRootOfRationalFunc(p0.Neg().Div(p2))
	if !ok {
		return ""
	}
	A, B, ok := splitArgumentLinearInRoot(argPoly, zVar)
	if !ok || B.IsZero() {
		return ""
	}
	// r = coef*sqrt(inside), and r*B = (coef*B)*sqrt(inside) with coef*B computed exactly.
	cB := NewPolyOverFieldZero()
	if B.Const != nil && !B.Const.IsZero() {
		cB = cB.Add(NewPolyOverFieldConst(B.Const.Mul(coef).Simplify()))
	}
	for t := B.Head; t != nil; t = t.Next {
		if t.Coeff == nil || t.Coeff.IsZero() {
			continue
		}
		if t.Exp == 0 {
			cB = cB.Add(NewPolyOverFieldConst(t.Coeff.Mul(coef).Simplify()))
			continue
		}
		cB = cB.Add(NewPolyOverFieldMonomial(B.Var, t.Coeff.Mul(coef).Simplify(), t.Exp))
	}
	// r -> -r exchanges the two terms, so a leading minus sign on coef*B may move onto r.
	if leadingNegative(cB) {
		cB = cB.Neg()
		coef = coef.Neg()
	}
	if A.IsZero() {
		return "" // sum_z z*log(z*B) is a constant: nothing to render
	}
	// Both arguments A +- r*B may be divided by one constant k: the pair changes by
	// r*log(1/k) - r*log(1/k) = 0, the single logarithm by a constant, the arctan not at all.
	A, cB = divideCommonConstantContent(A, cB, variable)
	aStr := A.String()
	// The repo's positive-parameter display convention (canonicalizeParametricImaginaryEulerLog):
	// when the radicand is manifestly negative for positive parameter values, r = i*s with
	// s = coef*sqrt(-inside) real, and the pair is written in real form,
	//
	//	r*log(A + r*B) - r*log(A - r*B) = -2*s*arctan(s*B/A) + constant,
	//
	// an identity of derivatives for ANY s with s^2 = -r^2: both sides differentiate to
	// -2*s^2*(A*B' - A'*B)/(A^2 + s^2*B^2).
	if neg, ok := negatedNegativeMonomial(inside); ok {
		sq := "sqrt(" + neg.String() + ")"
		twoS := coef.Mul(NewRationalConst(big.NewRat(-2, 1)))
		return fmt.Sprintf("(%s)*%s*arctan((%s)*%s/(%s))", twoS.String(), sq, cB.String(), sq, aStr)
	}
	rStr := "(" + coef.String() + ")"
	rB := "(" + cB.String() + ")"
	if !inside.IsOne() {
		sq := "sqrt(" + inside.String() + ")"
		rStr += "*" + sq
		rB += "*" + sq
	}
	if constantNorm {
		twoR := "(" + coef.Mul(NewRationalConst(big.NewRat(2, 1))).String() + ")"
		if !inside.IsOne() {
			twoR += "*sqrt(" + inside.String() + ")"
		}
		return fmt.Sprintf("%s*log(%s + %s)", twoR, aStr, rB)
	}
	return fmt.Sprintf("%s*log(%s + %s) - %s*log(%s - %s)", rStr, aStr, rB, rStr, aStr, rB)
}

// splitArgumentLinearInRoot writes argPoly = A + z*B with A, B free of z, coefficientwise in
// argPoly's own variable. ok is false when some coefficient has degree >= 2 in z or z in its
// denominator.
func splitArgumentLinearInRoot(argPoly *PolyOverField, zVar string) (A, B *PolyOverField, ok bool) {
	A, B = NewPolyOverFieldZero(), NewPolyOverFieldZero()
	add := func(c *RationalFunc, exp int) bool {
		if c == nil || c.IsZero() {
			return true
		}
		if polyMVContainsVarLocal(c.Den, zVar) {
			return false
		}
		den := NewRationalFunc(c.Den, polyOne)
		parts, err := PolyMVToPolyOverFieldByVar(c.Num, zVar)
		if err != nil || parts == nil {
			return false
		}
		c0, c1 := NewRationalZero(), NewRationalZero()
		if parts.Const != nil {
			c0 = parts.Const
		}
		for t := parts.Head; t != nil; t = t.Next {
			switch t.Exp {
			case 0:
				c0 = t.Coeff
			case 1:
				c1 = t.Coeff
			default:
				return false
			}
		}
		put := func(dst **PolyOverField, v *RationalFunc) {
			if v == nil || v.IsZero() {
				return
			}
			v = v.Div(den)
			if exp == 0 || argPoly.Var == "" {
				*dst = (*dst).Add(NewPolyOverFieldConst(v))
			} else {
				*dst = (*dst).Add(NewPolyOverFieldMonomial(argPoly.Var, v, exp))
			}
		}
		put(&A, c0)
		put(&B, c1)
		return true
	}
	if !add(argPoly.Const, 0) {
		return nil, nil, false
	}
	for t := argPoly.Head; t != nil; t = t.Next {
		if !add(t.Coeff, t.Exp) {
			return nil, nil, false
		}
	}
	return A, B, true
}

// squareRootOfRationalFunc writes s = coef^2 * inside, so that r = coef*sqrt(inside) has
// r^2 = s: inside = 1 when s is a square in K (exactSquareRootRF), otherwise the square factors of
// the numerator N and the denominator D of s = N/D are pulled out separately (squarefree
// decompositions), N = T_N^2 * R_N and D = T_D^2 * R_D, and
//
//	sqrt(N/D) = (T_N / (T_D * R_D)) * sqrt(R_N * R_D),
//
// with the square part of the rational content moved out of the radical as well. N and D are
// coprime, so nothing cancels between them and no multivariate gcd of their product is needed.
// The identity coef^2 * inside = s is re-checked exactly before it is returned.
func squareRootOfRationalFunc(s *RationalFunc) (coef *RationalFunc, inside *PolyMV, ok bool) {
	if s == nil || s.IsZero() {
		return nil, nil, false
	}
	if root, ok := exactSquareRootRF(s); ok && root != nil {
		return root, polyOne, true
	}
	split := func(p *PolyMV) (T, R *PolyMV) {
		T = polyOne
		if !p.IsConstant() {
			if factors, ok := squarefreeFactorsMV(p); ok {
				for j, f := range factors {
					if f == nil || f.IsConstant() {
						continue
					}
					for k := 0; k < (j+1)/2; k++ {
						T = T.Mul(f)
					}
				}
			}
		}
		R, err := PolyMVExactDiv(p, T.Mul(T))
		if err != nil || R == nil || !R.Mul(T).Mul(T).Sub(p).IsZero() {
			return polyOne, p
		}
		return T, R
	}
	TN, RN := split(s.Num)
	TD, RD := split(s.Den)
	R := RN.Mul(RD)
	// R = c * Rp with c the rational content (carrying R's sign) and Rp integral and primitive.
	c := polyMVRationalContentLocal(R)
	if c == nil || c.Sign() == 0 {
		return nil, nil, false
	}
	Rp := R.Mul(NewPolyConst(new(big.Rat).Inv(c)))
	sign := int64(1)
	if c.Sign() < 0 {
		sign = -1
		c = new(big.Rat).Neg(c)
	}
	// sqrt(c) = sqrt(cn*cd)/cd = k*sqrt(m)/cd with cn*cd = k^2*m, m squarefree.
	nd := new(big.Int).Mul(c.Num(), c.Denom())
	rf := simplifyRadicalFactor(nd)
	if rf == nil || rf.rational == nil {
		return nil, nil, false
	}
	m := rf.radicand
	if m == nil || m.Sign() == 0 {
		m = big.NewInt(1)
	}
	inside = Rp.Mul(NewPolyConst(new(big.Rat).SetInt(new(big.Int).Mul(m, big.NewInt(sign)))))
	coef = NewRationalFunc(TN.Mul(NewPolyConst(rf.rational)),
		TD.Mul(RD).Mul(NewPolyConst(new(big.Rat).SetInt(c.Denom()))))
	// Exact self-check: coef^2 * inside == s.
	if !coef.Mul(coef).Mul(NewRationalFunc(inside, polyOne)).Sub(s).IsZero() {
		return nil, nil, false
	}
	return coef, inside, true
}

// polyMVRationalContentLocal returns the rational content of p: the gcd of the numerators of its
// rational coefficients over the lcm of their denominators, with the sign of the first one met.
func polyMVRationalContentLocal(p *PolyMV) *big.Rat {
	num := new(big.Int)
	den := big.NewInt(1)
	sign := 0
	var walk func(q *PolyMV)
	walk = func(q *PolyMV) {
		if q == nil {
			return
		}
		if q.Const != nil && q.Const.Sign() != 0 {
			if sign == 0 {
				sign = q.Const.Sign()
			}
			num.GCD(nil, nil, num, new(big.Int).Abs(q.Const.Num()))
			g := new(big.Int).GCD(nil, nil, den, q.Const.Denom())
			den.Mul(den, new(big.Int).Quo(q.Const.Denom(), g))
		}
		for t := q.Head; t != nil; t = t.Next {
			walk(t.Coeff)
		}
	}
	walk(p)
	if num.Sign() == 0 {
		return nil
	}
	out := new(big.Rat).SetFrac(num, den)
	if sign < 0 {
		out.Neg(out)
	}
	return out
}

// polyMVContainsVarLocal reports whether p mentions v anywhere.
func polyMVContainsVarLocal(p *PolyMV, v string) bool {
	if p == nil || v == "" {
		return false
	}
	if p.Var == v {
		return true
	}
	for t := p.Head; t != nil; t = t.Next {
		if polyMVContainsVarLocal(t.Coeff, v) {
			return true
		}
	}
	return false
}

// leadingNegative reports whether p prints with a leading minus sign: its leading coefficient's
// numerator has a negative leading rational.
func leadingNegative(p *PolyOverField) bool {
	if p == nil || p.IsZero() {
		return false
	}
	lc := p.LeadingCoeff()
	if lc == nil || lc.Num == nil {
		return false
	}
	q := lc.Num
	for q != nil && q.Var != "" && q.Head != nil {
		q = q.Head.Coeff
	}
	return q != nil && q.Const != nil && q.Const.Sign() < 0
}

// negatedNegativeMonomial returns -p when p is a single monomial (a rational times a product of
// powers of symbols) with a negative rational coefficient: a radicand that is manifestly negative
// when every symbol is positive (the convention of manifestlyNegativeForPositiveParams).
func negatedNegativeMonomial(p *PolyMV) (*PolyMV, bool) {
	if p == nil || p.IsZero() {
		return nil, false
	}
	q := p
	for q.Var != "" {
		if q.Head == nil || q.Head.Next != nil {
			return nil, false
		}
		q = q.Head.Coeff
		if q == nil {
			return nil, false
		}
	}
	if q.Const == nil || q.Const.Sign() >= 0 {
		return nil, false
	}
	return p.Mul(NewPolyConst(big.NewRat(-1, 1))), true
}

// divideCommonConstantContent divides A and B by the gcd of all their coefficient numerators when
// that gcd is free of variable (a constant of K); otherwise it returns them unchanged.
func divideCommonConstantContent(A, B *PolyOverField, variable string) (*PolyOverField, *PolyOverField) {
	var G *PolyMV
	collect := func(p *PolyOverField) {
		if p == nil {
			return
		}
		visit := func(c *RationalFunc) {
			if c == nil || c.IsZero() {
				return
			}
			if G == nil {
				G = c.Num
				return
			}
			G = PolyMVGCD(G, c.Num)
		}
		visit(p.Const)
		for t := p.Head; t != nil; t = t.Next {
			visit(t.Coeff)
		}
	}
	collect(A)
	collect(B)
	if G == nil || G.IsZero() || G.IsConstant() || polyMVContainsVarLocal(G, variable) {
		return A, B
	}
	g := NewRationalFunc(G, polyOne)
	scale := func(p *PolyOverField) *PolyOverField {
		out := NewPolyOverFieldZero()
		if p.Const != nil && !p.Const.IsZero() {
			out = out.Add(NewPolyOverFieldConst(p.Const.Div(g).Simplify()))
		}
		for t := p.Head; t != nil; t = t.Next {
			if t.Coeff == nil || t.Coeff.IsZero() {
				continue
			}
			if t.Exp == 0 {
				out = out.Add(NewPolyOverFieldConst(t.Coeff.Div(g).Simplify()))
				continue
			}
			out = out.Add(NewPolyOverFieldMonomial(p.Var, t.Coeff.Div(g).Simplify(), t.Exp))
		}
		return out
	}
	return scale(A), scale(B)
}
