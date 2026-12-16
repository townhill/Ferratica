package polynomial

// Roots of a quartic with PARAMETERS in its coefficients (K = Q(params)), for the quartic elliptic route.
//
// Over Q(params) the quartic cannot be factored, so only the shapes whose root formulas are closed are handled: after
// the shift x = y - c3/(4 c4) (the depressed form y^4 + p y^2 + q y + r, p, q, r in K), q = 0 is a BIQUADRATIC
// y^4 + p y^2 + r with the four roots +-t1, +-t2, t1^2 = (-p + s)/2, t2^2 = (-p - s)/2, s^2 = p^2 - 4 r (the
// quadratic formula applied twice; Lang, Algebra, V Sect. 3 for the Kummer extension K(s, t1)). The binomial
// a + c x^4 (p = q = 0, r = a/c) and a + b x^2 + c x^4 are the cases of the RUBI rows. The product t1 t2 satisfies
// (t1 t2)^2 = r: when r (or r p^2-4r... precisely r (p^2 - 4 r)) is a square rho^2 in K, t2 is rho/t1 (resp.
// rho/(s t1)) and no new generator is added, so the algebra stays a field; otherwise t2 is a new generator.
// A relation that is not irreducible shows up as a zero divisor (an inverse that declines), never a wrong value, and
// the answer is certified against the integrand in any case.

import (
	"fmt"
	"math/big"

	"ferratica/ast"
)

// qeTowerRootsAny: the tower roots of the quartic of t, rational coefficients through qeTowerRoots, parametric ones
// through the biquadratic formulas.
func qeTowerRootsAny(cx *ekCtx, t *qeTerm) (lc *RationalFunc, roots []*RationalFunc, rename map[string]ast.Expr, ok bool) {
	if t.bCoef != nil {
		return qeTowerRoots(cx, t.bCoef)
	}
	if len(t.bK) != 5 || t.bK[4].IsZero() {
		return nil, nil, nil, false
	}
	b := newQtBuilder(cx)
	lcK := t.bK[4]
	inv, err := ekInv(cx, lcK)
	if err != nil {
		return nil, nil, nil, false
	}
	mc := make([]*RationalFunc, 5)
	for i := range mc {
		mc[i] = ekMul(cx, t.bK[i], inv)
	}
	k := func(n int64) *RationalFunc { return ekConst(n) }
	h := ekMul(cx, ekNeg(mc[3]), ekMustInv(cx, k(4)))
	b3s := ekMul(cx, mc[3], mc[3])
	p := ekSub(cx, mc[2], ekMul(cx, qtRat(big.NewRat(3, 8)), b3s))
	q := ekAdd(cx, ekSub(cx, mc[1], ekMul(cx, ekMul(cx, mc[3], mc[2]), qtRat(big.NewRat(1, 2)))), ekMul(cx, qtRat(big.NewRat(1, 8)), ekMul(cx, b3s, mc[3])))
	if !q.IsZero() {
		return nil, nil, nil, false
	}
	r := ekAdd(cx, ekSub(cx, mc[0], ekMul(cx, ekMul(cx, mc[3], mc[1]), qtRat(big.NewRat(1, 4)))),
		ekSub(cx, ekMul(cx, qtRat(big.NewRat(1, 16)), ekMul(cx, b3s, mc[2])), ekMul(cx, qtRat(big.NewRat(3, 256)), ekMul(cx, b3s, b3s))))
	ys, err := b.biquadraticRootsK(p, r)
	if err != nil {
		return nil, nil, nil, false
	}
	for i := range ys {
		ys[i] = b.add(ys[i], h)
	}
	if !qtVerifyRootsK(cx, t.bK, ys) {
		return nil, nil, nil, false
	}
	return lcK, ys, b.rename, true
}

// biquadraticRootsK: the four roots of y^4 + p y^2 + r over K.
func (b *qtBuilder) biquadraticRootsK(p, r *RationalFunc) ([]*RationalFunc, error) {
	if p.IsZero() && !r.IsZero() {
		return b.binomialRoots(r)
	}
	disc := b.sub(b.mul(p, p), b.mul(ekConst(4), r))
	if disc.IsZero() || r.IsZero() {
		return nil, errEllipticDecline
	}
	if _, isSq := ellipticSqrtInK(disc); isSq {
		return nil, errEllipticDecline // the quartic factors over K
	}
	s, err := b.sqrtGen(disc)
	if err != nil {
		return nil, err
	}
	half := qtRat(big.NewRat(1, 2))
	mp := ekNeg(p)
	t1, err := b.sqrtGen(b.mul(b.add(mp, s), half))
	if err != nil {
		return nil, err
	}
	var t2 *RationalFunc
	if rho, ok := ellipticSqrtInK(r); ok {
		t2 = b.div(rho, t1)
	} else if rho, ok := ellipticSqrtInK(b.mul(r, disc)); ok {
		t2 = b.div(rho, b.mul(s, t1))
	} else if t2, err = b.sqrtGen(b.mul(b.sub(mp, s), half)); err != nil {
		return nil, err
	}
	return []*RationalFunc{t1, ekNeg(t1), t2, ekNeg(t2)}, nil
}

// binomialRoots: the roots of y^4 + r (r in K): t, -t, i t, -i t with t^4 = -r (one generator of degree 4) and
// i^2 = -1. The generator t stands for (-r)^(1/4) (principal), i for the imaginary unit: both are written back as
// radicals. A relation y^4 + r reducible over K(i) (r a fourth power, or 4 times one) surfaces as a zero divisor.
func (b *qtBuilder) binomialRoots(r *RationalFunc) ([]*RationalFunc, error) {
	re, err := ekToAST(ekNeg(r))
	if err != nil {
		return nil, err
	}
	name := fmt.Sprintf("qeG%d", len(b.order)+1)
	t := b.tw.addGenerator(name, []*RationalFunc{r, ekConst(0), ekConst(0), ekConst(0), ekConst(1)})
	b.rename[name] = ast.NewPower(b.expand(re), ast.NewDiv(ast.NewInteger(big.NewInt(1)), ast.NewInteger(big.NewInt(4))))
	b.order = append(b.order, name)
	iName := fmt.Sprintf("qeG%d", len(b.order)+1)
	im := b.tw.addGenerator(iName, []*RationalFunc{ekConst(1), ekConst(0), ekConst(1)})
	b.rename[iName] = ast.NewCall("sqrt", ast.NewInteger(big.NewInt(-1)))
	b.order = append(b.order, iName)
	return []*RationalFunc{t, ekNeg(t), b.mul(im, t), ekNeg(b.mul(im, t))}, nil
}
