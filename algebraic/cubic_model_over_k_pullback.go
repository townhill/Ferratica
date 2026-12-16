package algebraic

import (
	"math/big"

	"ferratica/polynomial"
)

// Pullback of a reduced Miller generator through the number-field cubic model
// (Ferratica-y7kl, cubicModelOverK).
//
// Why a separate pullback. With r in a number field E the map X = κ·y/x', Y = (η0 + η1·x')/x' has
// x' = x − r(z) with r depending on the RootSum parameter z, so the generic pullback
// (ecRatFuncToModelArgument) meets z-DEPENDENT denominators (x − r(z))^m. Putting those in the
// canonical form of K(x), one with a z-free denominator, replaces each by the norm of its power: the
// norm of x − r over E is (x^3 + 2)^2 for r^3 = −2, so a denominator of x-degree m becomes one of
// degree 6m, and the norm of the generator's denominator reached x-degree 168 on
// 1/((1+x^3)(2+x^3)^(2/3)). The common factors those norms share with the numerators are
// factors over E, which an ordinary gcd (z is transcendental to it) never cancels, so the inversion
// of that norm did not return.
//
// What this does instead. The whole computation is done in the variable x' = x − r, where the
// model's denominators are the MONOMIALS x'^k and the curve is y^3 = a3·x'(x'^2 + B x' + C) (the
// curve is unchanged: x = x' + r is a translation, and y is the same function). Every quantity is an
// exact fraction of polynomials in x' over the number field E (kxK, with sf coordinate vectors), and
// every common factor is cancelled by the exact K-gcd (kxKGCD) as it appears, so no field inversion
// of a high-degree polynomial is ever needed. The result is then moved back by x' = x − r, the
// factors the translation exposes are cancelled again, and only then is each coefficient put in the
// canonical form of K(x), now with a denominator of small degree.
//
// This is the same exact function as the generic pullback. It is checked end to end by the exact
// derivative gate in resolveMixedResidueLatticeOutcome, which this file does not touch.

// cubicFracK is (c0 + c1·y + c2·y^2) / den on y^3 = M', with c0, c1, c2, den ∈ K[x'].
type cubicFracK struct {
	c   [3]kxK
	den kxK
}

func cubicFracKZero(sf *polynomial.SplitField) *cubicFracK {
	z := kxK{sf.Scalar(new(big.Rat))}
	return &cubicFracK{c: [3]kxK{z, z, z}, den: kxK{sf.One()}}
}

// reduce cancels the common K[x'] factor of c0, c1, c2 and den, then makes den monic.
func (f *cubicFracK) reduce(sf *polynomial.SplitField) (*cubicFracK, bool) {
	g := f.den
	var ok bool
	for i := 0; i < 3; i++ {
		if kxKIsZero(sf, f.c[i]) {
			continue
		}
		if g, ok = kxKGCD(sf, g, f.c[i]); !ok {
			return nil, false
		}
	}
	out := &cubicFracK{c: f.c, den: f.den}
	if kxKDeg(sf, g) > 0 {
		for i := 0; i < 3; i++ {
			if kxKIsZero(sf, f.c[i]) {
				continue
			}
			q, r, okd := kxKDivMod(sf, f.c[i], g)
			if !okd || !kxKIsZero(sf, r) {
				return nil, false
			}
			out.c[i] = q
		}
		q, r, okd := kxKDivMod(sf, f.den, g)
		if !okd || !kxKIsZero(sf, r) {
			return nil, false
		}
		out.den = q
	}
	d := kxKDeg(sf, out.den)
	if d < 0 {
		return nil, false
	}
	inv, okI := sf.Inv(out.den[d])
	if !okI {
		return nil, false
	}
	for i := 0; i < 3; i++ {
		if kxKIsZero(sf, out.c[i]) {
			continue
		}
		s, oks := kxKScaleVec(sf, out.c[i], inv)
		if !oks {
			return nil, false
		}
		out.c[i] = s
	}
	dd, okd := kxKScaleVec(sf, out.den, inv)
	if !okd {
		return nil, false
	}
	out.den = dd
	return out, true
}

// mulFrac multiplies two elements, folding y^3 back to M'.
func cubicFracKMul(sf *polynomial.SplitField, M kxK, a, b *cubicFracK) (*cubicFracK, bool) {
	var prod [3][3]kxK
	for i := 0; i < 3; i++ {
		for j := 0; j < 3; j++ {
			if kxKIsZero(sf, a.c[i]) || kxKIsZero(sf, b.c[j]) {
				prod[i][j] = kxK{sf.Scalar(new(big.Rat))}
				continue
			}
			p, ok := kxKMul(sf, a.c[i], b.c[j])
			if !ok {
				return nil, false
			}
			prod[i][j] = p
		}
	}
	// y^k coefficients: k = i + j; k >= 3 folds to M'·y^(k−3).
	r0 := prod[0][0]
	r1 := kxKAdd(sf, prod[0][1], prod[1][0])
	r2 := kxKAdd(sf, kxKAdd(sf, prod[0][2], prod[1][1]), prod[2][0])
	hi1 := kxKAdd(sf, prod[1][2], prod[2][1]) // y^3
	hi2 := prod[2][2]                         // y^4
	m1, ok1 := kxKMul(sf, M, hi1)
	m2, ok2 := kxKMul(sf, M, hi2)
	if !ok1 || !ok2 {
		return nil, false
	}
	den, okd := kxKMul(sf, a.den, b.den)
	if !okd {
		return nil, false
	}
	out := &cubicFracK{
		c:   [3]kxK{kxKAdd(sf, r0, m1), kxKAdd(sf, r1, m2), r2},
		den: den,
	}
	return out.reduce(sf)
}

// cubicFracKAdd returns a + b.
func cubicFracKAdd(sf *polynomial.SplitField, a, b *cubicFracK) (*cubicFracK, bool) {
	out := &cubicFracK{}
	for i := 0; i < 3; i++ {
		x, ok1 := kxKMul(sf, a.c[i], b.den)
		y, ok2 := kxKMul(sf, b.c[i], a.den)
		if !ok1 || !ok2 {
			return nil, false
		}
		out.c[i] = kxKAdd(sf, x, y)
	}
	den, ok := kxKMul(sf, a.den, b.den)
	if !ok {
		return nil, false
	}
	out.den = den
	return out.reduce(sf)
}

// cubicFracKInv returns 1/u as the classical adjugate over the norm:
// u = (d0 + d1 y + d2 y^2)/dd,  adj = (d0^2 − M d1 d2) + (M d2^2 − d0 d1) y + (d1^2 − d0 d2) y^2,
// N = d0^3 + M d1^3 + M^2 d2^3 − 3 M d0 d1 d2,  1/u = dd·adj / N.
func cubicFracKInv(sf *polynomial.SplitField, M kxK, u *cubicFracK) (*cubicFracK, bool) {
	d0, d1, d2 := u.c[0], u.c[1], u.c[2]
	mul := func(a, b kxK) (kxK, bool) {
		if kxKIsZero(sf, a) || kxKIsZero(sf, b) {
			return kxK{sf.Scalar(new(big.Rat))}, true
		}
		return kxKMul(sf, a, b)
	}
	d0d0, o1 := mul(d0, d0)
	d1d1, o2 := mul(d1, d1)
	d2d2, o3 := mul(d2, d2)
	d1d2, o4 := mul(d1, d2)
	d0d1, o5 := mul(d0, d1)
	d0d2, o6 := mul(d0, d2)
	if !(o1 && o2 && o3 && o4 && o5 && o6) {
		return nil, false
	}
	Md1d2, oa := mul(M, d1d2)
	Md2d2, ob := mul(M, d2d2)
	if !oa || !ob {
		return nil, false
	}
	a0 := kxKAdd(sf, d0d0, kxKNeg(sf, Md1d2))
	a1 := kxKAdd(sf, Md2d2, kxKNeg(sf, d0d1))
	a2 := kxKAdd(sf, d1d1, kxKNeg(sf, d0d2))
	// N = d0·a0 + M·(d1·a2 + d2·a1): the norm, which is y-free (u·adj = N).
	t0, oc := mul(d0, a0)
	t1, od := mul(d1, a2)
	t2, oe := mul(d2, a1)
	if !(oc && od && oe) {
		return nil, false
	}
	Mpart, of := mul(M, kxKAdd(sf, t1, t2))
	if !of {
		return nil, false
	}
	N := kxKAdd(sf, t0, Mpart)
	if kxKIsZero(sf, N) {
		return nil, false
	}
	out := &cubicFracK{den: N}
	for i, a := range [3]kxK{a0, a1, a2} {
		p, ok := mul(u.den, a)
		if !ok {
			return nil, false
		}
		out.c[i] = p
	}
	return out.reduce(sf)
}

// cubicFracKEvalPolyAtXi evaluates Σ_i p_i·ξ^i with ξ = κ·y/x' by Horner, cancelling after every
// step. p_i ∈ K are the coefficients of the polynomial in X.
func cubicFracKEvalPolyAtXi(sf *polynomial.SplitField, M kxK, kappa []*big.Rat, p kxK) (*cubicFracK, bool) {
	d := kxKDeg(sf, p)
	if d < 0 {
		return cubicFracKZero(sf), true
	}
	zero := kxK{sf.Scalar(new(big.Rat))}
	acc := &cubicFracK{c: [3]kxK{kxK{p[d]}, zero, zero}, den: kxK{sf.One()}}
	xp := kxK{sf.Scalar(new(big.Rat)), sf.One()}
	for i := d - 1; i >= 0; i-- {
		// acc·ξ: ξ = κ y / x'.
		c0, ok0 := kxKScaleVec(sf, acc.c[0], kappa)
		c1, ok1 := kxKScaleVec(sf, acc.c[1], kappa)
		c2, ok2 := kxKScaleVec(sf, acc.c[2], kappa)
		if !ok0 || !ok1 || !ok2 {
			return nil, false
		}
		var m kxK
		if kxKIsZero(sf, c2) {
			m = zero
		} else {
			var okm bool
			if m, okm = kxKMul(sf, M, c2); !okm {
				return nil, false
			}
		}
		den, okd := kxKMul(sf, acc.den, xp)
		if !okd {
			return nil, false
		}
		next := &cubicFracK{c: [3]kxK{m, c0, c1}, den: den}
		// + p_i
		if p[i] != nil && !sf.IsZeroVec(p[i]) {
			pd, okp := kxKScaleVec(sf, next.den, p[i])
			if !okp {
				return nil, false
			}
			next.c[0] = kxKAdd(sf, next.c[0], pd)
		}
		var okr bool
		if acc, okr = next.reduce(sf); !okr {
			return nil, false
		}
	}
	return acc, true
}

// kxKCompose returns p(x − r) for p ∈ K[x'], r ∈ K, by Horner.
func kxKCompose(sf *polynomial.SplitField, p kxK, r []*big.Rat) (kxK, bool) {
	d := kxKDeg(sf, p)
	if d < 0 {
		return kxK{sf.Scalar(new(big.Rat))}, true
	}
	lin := kxK{kVecScale(big.NewRat(-1, 1), r), sf.One()} // x − r
	acc := kxK{p[d]}
	for i := d - 1; i >= 0; i-- {
		prod, ok := kxKMul(sf, acc, lin)
		if !ok {
			return nil, false
		}
		if p[i] != nil {
			prod = kxKAdd(sf, prod, kxK{p[i]})
		}
		acc = prod
	}
	return acc, true
}

// kxKToPolyMV converts p ∈ K[x] to a polynomial in the base variable whose coefficients are the
// RootSum-parameter polynomials toPoly gives.
func kxKToPolyMV(sf *polynomial.SplitField, p kxK, xVar string, toPoly func([]*big.Rat) (*polynomial.PolyMV, bool)) (*polynomial.PolyMV, bool) {
	out := polynomial.NewPolyConst(big.NewRat(0, 1))
	x := polynomial.NewPolyVar(xVar)
	xPow := polynomial.NewPolyConst(big.NewRat(1, 1))
	for m := 0; m < len(p); m++ {
		if p[m] != nil && !sf.IsZeroVec(p[m]) {
			c, ok := toPoly(p[m])
			if !ok {
				return nil, false
			}
			out = out.Add(c.Mul(xPow))
		}
		xPow = xPow.Mul(x)
	}
	return out, true
}

// ecRatFuncToModelArgumentOverK pulls the reduced generator (Num0(X) + Num1(X)·Y)/Den(X) back to
// y^3 = M(x) through the number-field cubic model. See the file comment.
func ecRatFuncToModelArgumentOverK(
	g *ecRatFuncK,
	sf *polynomial.SplitField,
	model *genus1WeierstrassModel,
	ext *AlgebraicExtension,
	toPoly func([]*big.Rat) (*polynomial.PolyMV, bool),
	k *kArith,
) (*polynomial.PolyOverField, bool) {
	cm := model.cubicK
	if cm == nil || g == nil || k == nil || k.P == nil {
		return nil, false
	}
	zero := sf.Scalar(new(big.Rat))
	// M'(x') = a3·x'·(x'^2 + B x' + C)  =  a3 x'^3 + a3 B x'^2 + a3 C x'.
	a3 := cm.a3
	a3C, ok1 := sf.Mul(kConst(sf, a3), cm.C)
	a3B, ok2 := sf.Mul(kConst(sf, a3), cm.B)
	if !ok1 || !ok2 {
		return nil, false
	}
	M := kxK{zero, a3C, a3B, kConst(sf, a3)}

	n0, ok0 := cubicFracKEvalPolyAtXi(sf, M, cm.kappa, g.Num0)
	n1, okn1 := cubicFracKEvalPolyAtXi(sf, M, cm.kappa, g.Num1)
	dn, okd := cubicFracKEvalPolyAtXi(sf, M, cm.kappa, g.Den)
	if !ok0 || !okn1 || !okd {
		return nil, false
	}
	// η = (η0 + η1·x')/x', a function of x' alone.
	xp := kxK{zero, sf.One()}
	etaNum := kxK{cm.eta0, cm.eta1}
	etaFrac := &cubicFracK{c: [3]kxK{etaNum, {zero}, {zero}}, den: xp}
	n1eta, okm := cubicFracKMul(sf, M, n1, etaFrac)
	if !okm {
		return nil, false
	}
	num, oks := cubicFracKAdd(sf, n0, n1eta)
	if !oks {
		return nil, false
	}
	inv, oki := cubicFracKInv(sf, M, dn)
	if !oki {
		return nil, false
	}
	gen, okg := cubicFracKMul(sf, M, num, inv)
	if !okg {
		return nil, false
	}
	// Back to the base variable of the integrand: x' = x − r.
	var shifted cubicFracK
	for i := 0; i < 3; i++ {
		c, okc := kxKCompose(sf, gen.c[i], cm.r)
		if !okc {
			return nil, false
		}
		shifted.c[i] = c
	}
	den, okc := kxKCompose(sf, gen.den, cm.r)
	if !okc {
		return nil, false
	}
	shifted.den = den
	final, okr := shifted.reduce(sf)
	if !okr {
		return nil, false
	}
	// Each coefficient in the canonical form of K(x).
	denPoly, okp := kxKToPolyMV(sf, final.den, ext.BaseVar, toPoly)
	if !okp {
		return nil, false
	}
	rep := polynomial.NewPolyOverFieldZero()
	for i := 0; i < 3; i++ {
		if kxKIsZero(sf, final.c[i]) {
			continue
		}
		numPoly, okn := kxKToPolyMV(sf, final.c[i], ext.BaseVar, toPoly)
		if !okn {
			return nil, false
		}
		coeff := k.red(polynomial.NewRationalFunc(numPoly, denPoly))
		if coeff == nil {
			return nil, false
		}
		if coeff.IsZero() {
			continue
		}
		rep = rep.Add(polynomial.NewPolyOverFieldMonomial(ext.ExtVar, coeff, i))
	}
	if rep.IsZero() {
		return nil, false
	}
	return simplifyRationalCoeffsOfPolyOverField(rep), true
}
