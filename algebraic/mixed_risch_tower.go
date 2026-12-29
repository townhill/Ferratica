package algebraic

import (
	"fmt"
	"math/big"
	"math/rand"
	"slices"

	"ferratica/polynomial"
)

// Bronstein 1990, Part 3, pp.160–170 (Ferratica-kztof).
// The power basis turns one equation on the curve into a system over
// the rational monomial tower. The scalar coordinate equations supply
// necessary bounds and coefficient spaces. At EVERY descent impose the
// remaining equations on the constants (Lemma 3.8), including all lower
// powers skipped by the triangular recurrence on pp.165–170.
func (b *mixedAlgebraicBase) monomialField() *polynomial.DifferentialField {
	k := polynomial.NewDifferentialField(b.x)
	for _, e := range b.field.Extensions {
		if e.Type == polynomial.ExtensionAlgebraic {
			continue
		}
		d, ok := mixedReduceModuloLower(b.field.DerivOp.VarDeriv[e.Var], b.lower, b.field)
		k.Extensions = append(k.Extensions, e)
		if !ok || !mixedExpElementOf(d, k) {
			panic(mxFieldFailure{fmt.Errorf("the monomial subfield is not closed under D at %s", e.Var)})
		}
		k.DerivOp.VarDeriv[e.Var] = d
	}
	return k
}

func mrTowerCurve(k *polynomial.DifferentialField) *mrCurve {
	e := k.GetTopExtension()
	cv := &mrCurve{x: k.BaseVar, theta: e.Var, D: k.DerivOp, baseField: k.GetSubField(), isExp: e.Type == polynomial.ExtensionExp}
	cv.etaPrime = cv.D.VarDeriv[cv.theta]
	if cv.isExp {
		cv.etaPrime = cv.etaPrime.Div(mxVarRF(cv.theta)).Simplify()
	}
	return cv
}

// solveLower solves sum a_j D^j y = sum c_i rhs_i over k. A dummy
// zero column carries a free zero direction through the recursion even
// when the leading homogeneous coefficient is the first unknown.
func (cv *mrCurve) solveLower(a, rhs mxPoly) ([]mrSystemSolution, bool) {
	a = mxDense(a)
	if len(a) == 0 {
		return nil, false
	}
	if len(a) == 1 {
		out := mixedInitialFamily(len(rhs))
		for i, h := range rhs {
			out[i].y = mxPoly{h.Div(a[0]).Simplify()}
		}
		return out, true
	}
	if len(cv.baseField.Extensions) == 0 {
		return cv.solveScalarX(a, rhs)
	}
	if len(a) == 2 {
		b := &mixedAlgebraicBase{x: cv.x, field: cv.baseField, degree: 1}
		g := make(mxPoly, len(rhs))
		for i, r := range rhs {
			g[i] = r.Div(a[1]).Simplify()
		}
		return b.family(a[0].Div(a[1]).Simplify(), g), true
	}
	lower := mrTowerCurve(cv.baseField)
	row := append(append(mxPoly{}, a...), rhs...)
	row = append(row, polynomial.NewRationalZero())
	op, E, n, ok := lower.coordinateBounds(row, len(a)-1)
	if !ok {
		return nil, false
	}
	gens := mixedInitialFamily(len(rhs) + 1)
	for i := range gens {
		gens[i].y = mxPoly{polynomial.NewRationalZero()}
	}
	gens, ok = lower.solveCoordinate(gens, 0, op, E, n)
	if !ok {
		return nil, false
	}
	residual := make(mxPoly, len(gens))
	for i, sol := range gens {
		r := mixedScalarProduct(rhs, sol.c[:len(rhs)]).Neg()
		y := sol.y[0]
		for j, c := range a {
			r = r.Add(c.Mul(y))
			if j+1 < len(a) {
				y = lower.D.DerivRationalFunc(y)
			}
		}
		residual[i] = r.Simplify()
	}
	var out []mrSystemSolution
	for _, w := range rationalNullspaceBasis(mixedExpRows(residual), len(gens)) {
		v := mrLinearCombination(gens, w)
		v.c = v.c[:len(rhs)]
		if !mxIsZero(v.y) || !hzIsZero(v.c) {
			out = append(out, v)
		}
	}
	return out, true
}

// mrPoleOrderPoints is how many evaluation points normalPoleOrders tries, and mrPoleOrderImages how many good
// ones it combines.
const (
	mrPoleOrderPoints = 24
	mrPoleOrderImages = 2
)

// normalPoleOrders returns positive integers that include every pole order m of normalBound at a normal
// prime dividing T: every m > 0 for which T and
//
//	p_m = sum_j q_j*dt^j*(-m)(-m-1)...(-m-j+1)
//
// have a common factor over the lower field k. The caller decides each one with an exact gcd.
//
// It does not compute the resultant res_θ(p_z, T) over k(z), nor reduce anything modulo T over k: with a
// curve of degree 4 below a radical, or a second monomial below θ, both ran for minutes on
// sqrt(x + sqrt(x + log(x))) and its triple nesting (Ferratica-zm7jq). Give x and the lower
// generators rational values at which every coefficient is defined and lc(T) does not vanish. If p_m and T
// have a common factor, then res_θ(p_m, T) = 0 for the formal degree of p_m. The value of that resultant is
// a power of the value of lc(T) times the product of the values of p_m at the roots of the image of T
// (Modern Computer Algebra, Lemma 6.25), so the images have a common root too, and m is a root of the
// resultant R0 in Q[z] of the images. The converse fails at special points: such an m is one more
// candidate for the caller's gcd, and combining two points removes most of them first.
func (cv *mrCurve) normalPoleOrders(q []mxPoly, dt, T mxPoly) ([]int64, bool) {
	names := []string{cv.x}
	for _, e := range cv.baseField.Extensions {
		names = append(names, e.Var)
	}
	rng := rand.New(rand.NewSource(1))
	var g hzPoly
	images := 0
	for try := 0; try < mrPoleOrderPoints && images < mrPoleOrderImages; try++ {
		point := map[string]*big.Rat{}
		for _, v := range names {
			point[v] = big.NewRat(int64(rng.Intn(6*(try+4))+2), int64(rng.Intn(3)+1))
		}
		if R, ok := mrPoleOrderImage(q, dt, T, point); ok {
			g = hzGCD(g, R)
			images++
		}
	}
	if images < mrPoleOrderImages || hzIsZero(g) {
		return nil, false
	}
	roots, ok := mrTowerRoots(g)
	if !ok {
		return nil, false
	}
	var out []int64
	for _, m := range roots {
		if m.Sign() <= 0 || !m.IsInt() {
			continue
		}
		if !m.Num().IsInt64() {
			return nil, false
		}
		if n := m.Num().Int64(); !slices.Contains(out, n) { // a repeated root is listed once per factor
			out = append(out, n)
		}
	}
	return out, true
}

// mrPoleOrderImage is the resultant in θ of the images of p_z and T at the point, in Q[z]. ok = false at a
// bad point, and when the resultant is zero there.
func mrPoleOrderImage(q []mxPoly, dt, T mxPoly, point map[string]*big.Rat) (hzPoly, bool) {
	const theta, z = "__mr_theta", "__mr_pole"
	image := func(p mxPoly) (mxPoly, bool) {
		out := make(mxPoly, len(p))
		for i, c := range p {
			v, why := parametricEvalRationalFunc(c, point)
			if why != "" {
				return nil, false
			}
			out[i] = polynomial.NewRationalConst(v)
		}
		return mxDense(out), true
	}
	t0, ok := image(T)
	if !ok || mxDeg(t0) != mxDeg(T) {
		return nil, false
	}
	d0, ok := image(dt)
	if !ok {
		return nil, false
	}
	var p mxPoly
	power, falling := mxOne(), polynomial.NewRationalOne()
	for j := range q {
		q0, ok := image(q[j])
		if !ok {
			return nil, false
		}
		p = mxAdd(p, mxScale(mxMod(mxMul(mxMod(q0, t0), power), t0), falling))
		power = mxMod(mxMul(power, d0), t0)
		falling = falling.Mul(polynomial.NewRationalConst(big.NewRat(-int64(j), 1)).Sub(mxVarRF(z)))
	}
	norm := mxAt(p, 0)
	if mxDeg(p) > 0 {
		var why string
		if norm, why = mixedResultantStep(mrAsPolynomial(p, theta), mrAsPolynomial(t0, theta)); why != "" {
			return nil, false
		}
	}
	if mxRFZero(norm) {
		return nil, false
	}
	h, err := mxFromPolyMV(norm.Num, z)
	if err != nil {
		return nil, false
	}
	R := make(hzPoly, len(h))
	for i, c := range h {
		if R[i], ok = mxRFRat(c); !ok {
			return nil, false
		}
	}
	return R, !hzIsZero(R)
}

func mrTowerRoots(g hzPoly) ([]*big.Rat, bool) {
	if hzDeg(g) < 1 {
		return nil, !hzIsZero(g)
	}
	return rationalRootsCertified(hzToPOF(g, "m"), "m", false)
}
