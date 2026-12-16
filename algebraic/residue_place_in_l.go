package algebraic

import (
	"math/big"

	"ferratica/polynomial"
)

// Residue places of Phase D, evaluated and verified in the common residue field L when the residue
// polynomial lives over a coefficient field K = Q(alpha) (crf.Emb != nil).
//
// Over K the place functions rho(z), r(z) of an orbit come from one of two constructions, and
// neither is plain field arithmetic over a number field:
//   - kResiduePlaces with kArith{constField}, which reduces modulo the orbit polynomial only and
//     carries alpha as a transcendental symbol (see ResidueFieldDescent);
//   - residuePlacesViaDescent, which works in Q[z]/(Norm_{K/Q}(P)), a field only when that norm is
//     irreducible.
// An identity they establish survives the specialization z -> z_k, alpha -> phi(alpha) only where no
// denominator met on the way vanishes there, and a non-vanishing they establish (r != 0, i.e. an
// unramified place) need not survive at all. So the facts the single-place proof rests on are
// re-checked here, exactly, at every residue z_k in L under the FIXED embedding phi = crf.Emb:
//
//  1. D(X_k) = 0 and D'(X_k) != 0: the place lies over a simple root of the pole denominator D;
//  2. Y_k^n = M(X_k) and Y_k != 0: it is a point of the curve y^n = M(x) and not a branch point,
//     so x - X_k is a uniformizer there (branch index 1);
//  3. A(X_k, Y_k) = z_k·D'(X_k): Trager Theorem 5.2 (Ch.5 printed p.275, page_274.png) with branch
//     index r = 1 gives the residue of (A/D)dx there as A/D' = z_k.
//
// Then the place contributes the linear factor Z·D'(X_k) - A(X_k, Y_k) = D'(X_k)·(Z - z_k) to
// R(Z) = prod (Z·D' - A) over the places above the roots of D (p.275, eq. (7) on p.276), and when z_k
// is a SIMPLE root of R^phi (residueMultiplicitiesUnderEmbedding) no other place above a root of D
// has the value z_k: the point (X_k, Y_k) is the whole divisor D_k of p.278 (page_277.png).
//
// The coordinates are kept as fractions num/den of elements of L, so no element of L is ever
// inverted: SplitField.Inv is a dim x dim rational solve. The mod-p reduction in
// CertifyMixedResidueLatticeNonTorsion reduces num and den separately and divides in F_p, which is
// the reduction of num/den whenever den does not reduce to 0.

// lFrac is the element num/den of the common residue field L, den != 0.
type lFrac struct {
	num, den []*big.Rat
}

// ResiduePlaceInL is the residue place of crf.Roots[k] as a point (X, Y) of the curve over L under
// the fixed embedding, verified as described above.
type ResiduePlaceInL struct {
	X, Y lFrac
}

func lFracScalar(sf *polynomial.SplitField, c *big.Rat) lFrac {
	return lFrac{num: sf.Scalar(c), den: sf.One()}
}

func lFracElem(sf *polynomial.SplitField, v []*big.Rat) lFrac {
	return lFrac{num: v, den: sf.One()}
}

func ratVecEqual(a, b []*big.Rat) bool {
	if len(a) != len(b) {
		return false
	}
	for i := range a {
		if a[i].Cmp(b[i]) != 0 {
			return false
		}
	}
	return true
}

func lFracMul(sf *polynomial.SplitField, a, b lFrac) (lFrac, bool) {
	num, ok1 := sf.Mul(a.num, b.num)
	if !ok1 {
		return lFrac{}, false
	}
	if ratVecEqual(b.den, sf.One()) {
		return lFrac{num: num, den: a.den}, true
	}
	if ratVecEqual(a.den, sf.One()) {
		return lFrac{num: num, den: b.den}, true
	}
	den, ok2 := sf.Mul(a.den, b.den)
	if !ok2 {
		return lFrac{}, false
	}
	return lFrac{num: num, den: den}, true
}

func lFracAdd(sf *polynomial.SplitField, a, b lFrac) (lFrac, bool) {
	if ratVecEqual(a.den, b.den) {
		return lFrac{num: kVecAdd(a.num, b.num), den: a.den}, true
	}
	n1, ok1 := sf.Mul(a.num, b.den)
	n2, ok2 := sf.Mul(b.num, a.den)
	den, ok3 := sf.Mul(a.den, b.den)
	if !ok1 || !ok2 || !ok3 {
		return lFrac{}, false
	}
	return lFrac{num: kVecAdd(n1, n2), den: den}, true
}

func lFracPow(sf *polynomial.SplitField, a lFrac, e int) (lFrac, bool) {
	out := lFracScalar(sf, big.NewRat(1, 1))
	for i := 0; i < e; i++ {
		var ok bool
		if out, ok = lFracMul(sf, out, a); !ok {
			return lFrac{}, false
		}
	}
	return out, true
}

// lFracIsZero tests a value whose denominator is nonzero by construction.
func lFracIsZero(sf *polynomial.SplitField, a lFrac) bool {
	return sf.IsZeroVec(a.num)
}

// lFracEqual reports a = b, i.e. a.num·b.den = b.num·a.den.
func lFracEqual(sf *polynomial.SplitField, a, b lFrac) (bool, bool) {
	l, ok1 := sf.Mul(a.num, b.den)
	r, ok2 := sf.Mul(b.num, a.den)
	if !ok1 || !ok2 {
		return false, false
	}
	return sf.IsZeroVec(kVecSub(l, r)), true
}

// evalPolyMVInL evaluates a multivariate polynomial at L-values of its variables. ok=false when a
// variable has no value.
func evalPolyMVInL(sf *polynomial.SplitField, mv *polynomial.PolyMV, assign map[string]lFrac) (lFrac, bool) {
	if mv == nil {
		return lFracScalar(sf, new(big.Rat)), true
	}
	if mv.Var == "" {
		if mv.Const == nil {
			return lFracScalar(sf, new(big.Rat)), true
		}
		return lFracScalar(sf, mv.Const), true
	}
	at, ok := assign[mv.Var]
	if !ok {
		return lFrac{}, false
	}
	acc := lFracScalar(sf, new(big.Rat))
	for t := mv.Head; t != nil; t = t.Next {
		if t.Exp < 0 {
			return lFrac{}, false
		}
		c, okc := evalPolyMVInL(sf, t.Coeff, assign)
		if !okc {
			return lFrac{}, false
		}
		pw, okp := lFracPow(sf, at, t.Exp)
		if !okp {
			return lFrac{}, false
		}
		term, okt := lFracMul(sf, c, pw)
		if !okt {
			return lFrac{}, false
		}
		if acc, ok = lFracAdd(sf, acc, term); !ok {
			return lFrac{}, false
		}
	}
	return acc, true
}

// evalRationalFuncInL evaluates num/den at L-values of the variables. ok=false when the
// denominator vanishes there: the function is then not defined at the point, and nothing is claimed.
func evalRationalFuncInL(sf *polynomial.SplitField, rf *polynomial.RationalFunc, assign map[string]lFrac) (lFrac, bool) {
	if rf == nil {
		return lFracScalar(sf, new(big.Rat)), true
	}
	n, ok1 := evalPolyMVInL(sf, rf.Num, assign)
	d, ok2 := evalPolyMVInL(sf, rf.Den, assign)
	if !ok1 || !ok2 || lFracIsZero(sf, d) {
		return lFrac{}, false
	}
	// n/d = (n.num·d.den)/(n.den·d.num).
	num, ok3 := sf.Mul(n.num, d.den)
	den, ok4 := sf.Mul(n.den, d.num)
	if !ok3 || !ok4 {
		return lFrac{}, false
	}
	return lFrac{num: num, den: den}, true
}

// evalPolyOverFieldInL evaluates p (main variable p.Var, rational-function coefficients) at
// p.Var = at, the coefficients' own variables taken from assign.
func evalPolyOverFieldInL(sf *polynomial.SplitField, p *polynomial.PolyOverField, at lFrac, assign map[string]lFrac) (lFrac, bool) {
	if p == nil {
		return lFracScalar(sf, new(big.Rat)), true
	}
	acc := lFracScalar(sf, new(big.Rat))
	if p.Const != nil && !p.Const.IsZero() {
		c, ok := evalRationalFuncInL(sf, p.Const, assign)
		if !ok {
			return lFrac{}, false
		}
		acc = c
	}
	for t := p.Head; t != nil; t = t.Next {
		if t.Coeff == nil || t.Coeff.IsZero() {
			continue
		}
		if t.Exp < 0 {
			return lFrac{}, false
		}
		c, ok := evalRationalFuncInL(sf, t.Coeff, assign)
		if !ok {
			return lFrac{}, false
		}
		pw, ok := lFracPow(sf, at, t.Exp)
		if !ok {
			return lFrac{}, false
		}
		term, ok := lFracMul(sf, c, pw)
		if !ok {
			return lFrac{}, false
		}
		if acc, ok = lFracAdd(sf, acc, term); !ok {
			return lFrac{}, false
		}
	}
	return acc, true
}

// verifyResiduePlacesInL returns the residue place of every residue of crf as a verified point over
// L (checks 1-3 above), indexed like crf.Roots. ok=false unless crf is over a coefficient field and
// every check passes for every residue; a failure claims nothing.
func verifyResiduePlacesInL(
	crf *CommonResidueField,
	places []OrbitPlaceData,
	A *AlgebraicFunction,
	DPrime, den *polynomial.PolyOverField,
	basis *IntegralBasis,
) ([]ResiduePlaceInL, bool) {
	if crf == nil || crf.SF == nil || crf.Emb == nil || crf.Emb.ConstVar == "" || len(crf.Emb.Image) != crf.SF.Dim ||
		A == nil || A.Rep == nil || DPrime == nil || den == nil || basis == nil || basis.Extension == nil ||
		basis.Extension.MinimalPoly == nil || len(places) != len(crf.Factors) {
		return nil, false
	}
	sf := crf.SF
	ext := basis.Extension
	M, okM := extensionRadicand(ext)
	if !okM || M == nil {
		return nil, false
	}
	// A constant polynomial (D' = 1 for a linear D) carries no main variable.
	inVar := func(p *polynomial.PolyOverField, v string) bool { return p.Var == v || p.Degree() < 1 }
	curveDeg := ext.MinimalPoly.Degree()
	if curveDeg < 2 || den.Degree() < 1 || !inVar(den, ext.BaseVar) || !inVar(DPrime, ext.BaseVar) ||
		!inVar(A.Rep, ext.ExtVar) {
		return nil, false
	}
	alpha := lFracElem(sf, crf.Emb.Image)
	out := make([]ResiduePlaceInL, len(crf.Roots))
	for k, root := range crf.Roots {
		if root.OrbitIndex < 0 || root.OrbitIndex >= len(places) {
			return nil, false
		}
		pd := places[root.OrbitIndex]
		if !pd.Built || pd.Rho == nil || pd.R == nil || pd.Factor == nil || pd.Factor.Var == "" {
			return nil, false
		}
		zk := lFracElem(sf, root.Coords)
		// rho and r are functions of the residue variable (and, before a descent, of alpha).
		zAssign := map[string]lFrac{pd.Factor.Var: zk, crf.Emb.ConstVar: alpha}
		if pd.Descent != nil && pd.Descent.Descended != nil && pd.Descent.Descended.Var != "" {
			zAssign[pd.Descent.Descended.Var] = zk
		}
		X, okX := evalRationalFuncInL(sf, pd.Rho, zAssign)
		Y, okY := evalRationalFuncInL(sf, pd.R, zAssign)
		if !okX || !okY || lFracIsZero(sf, Y) {
			return nil, false // undefined at z_k, or a branch point (check 2)
		}
		cAssign := map[string]lFrac{crf.Emb.ConstVar: alpha}
		// Check 1: a simple root of the pole denominator.
		dAtX, ok1 := evalPolyOverFieldInL(sf, den, X, cAssign)
		dpAtX, ok2 := evalPolyOverFieldInL(sf, DPrime, X, cAssign)
		if !ok1 || !ok2 || !lFracIsZero(sf, dAtX) || lFracIsZero(sf, dpAtX) {
			return nil, false
		}
		// Check 2: on the curve y^n = M(x).
		xAssign := map[string]lFrac{ext.BaseVar: X, crf.Emb.ConstVar: alpha}
		mAtX, ok3 := evalPolyMVInL(sf, M, xAssign)
		yPow, ok4 := lFracPow(sf, Y, curveDeg)
		if !ok3 || !ok4 {
			return nil, false
		}
		if eq, okE := lFracEqual(sf, yPow, mAtX); !okE || !eq {
			return nil, false
		}
		// Check 3: A(X, Y) = z_k·D'(X), the residue of (A/D)dx at an unramified place (Thm 5.2).
		aAtP, ok5 := evalPolyOverFieldInL(sf, A.Rep, Y, xAssign)
		zdp, ok6 := lFracMul(sf, zk, dpAtX)
		if !ok5 || !ok6 {
			return nil, false
		}
		if eq, okE := lFracEqual(sf, aAtP, zdp); !okE || !eq {
			return nil, false
		}
		out[k] = ResiduePlaceInL{X: X, Y: Y}
	}
	return out, true
}

// reduceLFracModP reduces num/den through the compatible embedding abar; ok=false when either does
// not reduce or den reduces to 0 (the prime is then skipped: no claim at it).
func reduceLFracModP(v lFrac, sf *polynomial.SplitField, abar map[string]int64, p int64) (int64, bool) {
	n, ok1 := reduceResidueCoordModP(v.num, sf, abar, p)
	d, ok2 := reduceResidueCoordModP(v.den, sf, abar, p)
	if !ok1 || !ok2 || modFp(d, p) == 0 {
		return 0, false
	}
	dInv, ok := modInverseFp(d, p)
	if !ok {
		return 0, false
	}
	return modFp(modFp(n, p)*dInv, p), true
}
