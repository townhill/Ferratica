// algebraic/dlog_trace_fraction_free_relative.go
//
// Fraction-free exact RELATIVE trace  Tr_{L/K}( c(z) · D(v)/v )  over a quadratic constant field
// K = Q(alpha), for the RootSum derivative gate (the relative twin of dlog_trace_fraction_free.go).
//
// The absolute route (algebraicDLogTraceFractionFree) declines as soon as an algebraic constant
// appears, so every RootSum term of an integrand like x/((10+x^3+6*sqrt(3))*sqrt(1+x^3)), whose
// residue polynomial lives over Q(sqrt(3)), went to solveAlgebraicDLogTraceOverField: an 8x8 Bareiss
// elimination in K(x) that normalizes every entry through kNormalize (a multiplication-matrix
// inversion per entry) and divides by every pivot through RationalFunc.Div, i.e. one multivariate
// PolyMVGCD per entry per step. Measured on that row: 14 terms, 5.3 s of an 18 s run, 14.9 GB
// allocated. This file computes the same trace with ring operations in
//
//	R_K = K[x][z]/(p),     K[x] = Q[x][c]/(c^2 + m1 c + m0),
//
// only. No pivot is inverted in K(x), no multivariate gcd runs, and the only gcd is one budgeted
// Euclid in Q[x] at the very end (ffMonicGCD). The mathematics is that of the absolute route
// (Lang, Algebra, GTM 211, Ch. XIII §4, Prop. 4.16, printed p.518: A·Ã = Ã·A = det(A)·I over a
// commutative ring), unchanged; only the coordinate ring grows from Q[x] to K[x], and the trace
// contracts with the K-valued power sums of the roots of P (Bronstein Thm 3.2.4 sums over the
// embeddings that FIX K, so the power sums are K-elements, as in residueRootPowerSumsOverK).
//
// Every identity it relies on is checked exactly and a failure is a DECLINE (nil, false, nil),
// never an error and never a guess; the caller then runs the unchanged elimination.
package algebraic

import (
	"fmt"
	"math/big"
	"sync/atomic"

	"ferratica/polynomial"
)

// dlogFractionFreeRelStats counts how often the relative route answered and how often it declined,
// so a test can prove WHICH route ran without timing anything.
var dlogFractionFreeRelStats struct {
	used     atomic.Int64
	declined atomic.Int64
}

// dlogFractionFreeRelSnapshot returns the (used, declined) counters.
func dlogFractionFreeRelSnapshot() (used, declined int64) {
	return dlogFractionFreeRelStats.used.Load(), dlogFractionFreeRelStats.declined.Load()
}

// ---------------------------------------------------------------------------------------
// The commutative ring R_K = K[x][z]/(p), p monic of degree d over K. No division anywhere.
// ---------------------------------------------------------------------------------------

// rkElem is an element of R_K in the power basis 1, z, ..., z^(d-1).
type rkElem []kxElem

type rkRing struct {
	f *kqField
	d int
	p []kqConst // z^d = -sum p[i] z^i
}

func (r *rkRing) zero() rkElem { return make(rkElem, r.d) }

func (r *rkRing) one() rkElem {
	e := r.zero()
	e[0] = kxFromConst(kqOne())
	return e
}

func (r *rkRing) add(a, b rkElem) rkElem {
	out := make(rkElem, r.d)
	for i := range out {
		out[i] = kxAdd(a[i], b[i])
	}
	return out
}

func (r *rkRing) sub(a, b rkElem) rkElem {
	out := make(rkElem, r.d)
	for i := range out {
		out[i] = kxSub(a[i], b[i])
	}
	return out
}

// scaleX multiplies every coordinate by a polynomial s(x) over Q.
func (r *rkRing) scaleX(a rkElem, s hzPoly) rkElem {
	out := make(rkElem, r.d)
	for i := range out {
		out[i] = kxScaleX(a[i], s)
	}
	return out
}

// scaleKX multiplies every coordinate by an element of K[x].
func (r *rkRing) scaleKX(a rkElem, s kxElem) rkElem {
	out := make(rkElem, r.d)
	for i := range out {
		out[i] = r.f.kxMul(a[i], s)
	}
	return out
}

// mulZ is multiplication by z: a shift up, with the overflow z^d folded back through p.
func (r *rkRing) mulZ(a rkElem) rkElem {
	out := make(rkElem, r.d)
	top := a[r.d-1]
	for i := 0; i < r.d; i++ {
		var lower kxElem
		if i > 0 {
			lower = a[i-1]
		}
		out[i] = kxSub(lower, r.f.kxMulConst(top, r.p[i]))
	}
	return out
}

// mul is the schoolbook product: a convolution to length 2d-1, then z^k for k = 2d-2 down to d is
// folded into the lower coordinates with z^d = -sum p[i] z^i.
func (r *rkRing) mul(a, b rkElem) rkElem {
	d := r.d
	prod := make([]kxElem, 2*d-1)
	for i := 0; i < d; i++ {
		if kxIsZero(a[i]) {
			continue
		}
		for j := 0; j < d; j++ {
			if kxIsZero(b[j]) {
				continue
			}
			prod[i+j] = kxAdd(prod[i+j], r.f.kxMul(a[i], b[j]))
		}
	}
	for k := 2*d - 2; k >= d; k-- {
		c := prod[k]
		if kxIsZero(c) {
			continue
		}
		for i := 0; i < d; i++ {
			if r.p[i].isZero() {
				continue
			}
			prod[k-d+i] = kxSub(prod[k-d+i], r.f.kxMulConst(c, r.p[i]))
		}
		prod[k] = kxElem{}
	}
	return rkElem(prod[:d])
}

func (r *rkRing) isZero(a rkElem) bool {
	for _, c := range a {
		if !kxIsZero(c) {
			return false
		}
	}
	return true
}

func (r *rkRing) equal(a, b rkElem) bool {
	for i := 0; i < r.d; i++ {
		if !kxEqual(a[i], b[i]) {
			return false
		}
	}
	return true
}

// det is the determinant over R_K by Laplace expansion along row 0: ring operations only (Lang
// Prop. 4.16 needs nothing more of a commutative ring). The matrices are at most
// rkMaxDimension x rkMaxDimension, so the n! cost is irrelevant.
func (r *rkRing) det(m [][]rkElem) rkElem {
	switch len(m) {
	case 0:
		return r.one()
	case 1:
		return m[0][0]
	case 2:
		return r.sub(r.mul(m[0][0], m[1][1]), r.mul(m[0][1], m[1][0]))
	}
	acc := r.zero()
	for j := range m[0] {
		if r.isZero(m[0][j]) {
			continue
		}
		term := r.mul(m[0][j], r.det(ffMinor(m, 0, j)))
		if j%2 == 0 {
			acc = r.add(acc, term)
		} else {
			acc = r.sub(acc, term)
		}
	}
	return acc
}

// kxDet is the same Laplace determinant over K[x] itself, for the d x d matrix of multiplication by
// Delta, whose entries are K[x] elements.
func (f *kqField) kxDet(m [][]kxElem) kxElem {
	switch len(m) {
	case 0:
		return kxFromConst(kqOne())
	case 1:
		return m[0][0]
	case 2:
		return kxSub(f.kxMul(m[0][0], m[1][1]), f.kxMul(m[0][1], m[1][0]))
	}
	var acc kxElem
	for j := range m[0] {
		if kxIsZero(m[0][j]) {
			continue
		}
		term := f.kxMul(m[0][j], f.kxDet(ffMinor(m, 0, j)))
		if j%2 == 0 {
			acc = kxAdd(acc, term)
		} else {
			acc = kxSub(acc, term)
		}
	}
	return acc
}

// multiplicationMatrix is the n x n matrix over R_K of multiplication by vHat = sum vHat[k] y^k on
// the basis 1, y, ..., y^(n-1) of R_K[y]/(F): column j holds the coordinates of vHat*y^j mod F.
// F is monic with coefficients f[i] in Q[x]; the next column is the current one times y,
//
//	next[i] = cur[i-1] - f[i]*cur[n-1]      (next[0] = -f[0]*cur[n-1]).
func (r *rkRing) multiplicationMatrix(vHat []rkElem, f []hzPoly) [][]rkElem {
	n := len(vHat)
	m := make([][]rkElem, n)
	for i := range m {
		m[i] = make([]rkElem, n)
	}
	cur := vHat
	for j := 0; j < n; j++ {
		for i := 0; i < n; i++ {
			m[i][j] = cur[i]
		}
		top := cur[n-1]
		next := make([]rkElem, n)
		for i := 0; i < n; i++ {
			shifted := r.zero()
			if i > 0 {
				shifted = cur[i-1]
			}
			next[i] = r.sub(shifted, r.scaleX(top, f[i]))
		}
		cur = next
	}
	return m
}

// yMulMod multiplies two polynomials in y with coefficients in R_K and reduces the product modulo
// the monic F = y^n + sum_{i<n} f[i] y^i.
func (r *rkRing) yMulMod(a, b []rkElem, f []hzPoly) []rkElem {
	n := len(f) - 1
	prod := make([]rkElem, 2*n-1)
	for i := range prod {
		prod[i] = r.zero()
	}
	for i := range a {
		if r.isZero(a[i]) {
			continue
		}
		for j := range b {
			if r.isZero(b[j]) {
				continue
			}
			prod[i+j] = r.add(prod[i+j], r.mul(a[i], b[j]))
		}
	}
	for k := 2*n - 2; k >= n; k-- {
		c := prod[k]
		if r.isZero(c) {
			continue
		}
		for i := 0; i < n; i++ {
			prod[k-n+i] = r.sub(prod[k-n+i], r.scaleX(c, f[i]))
		}
		prod[k] = r.zero()
	}
	return prod[:n]
}

// firstAdjugateColumn returns the first column of the transposed cofactor matrix of m,
// U[i] = (-1)^i det(m without row 0 and column i), and Delta = sum_i m[0][i] U[i]: m*U = Delta*e_0
// by Lang Prop. 4.16, with no division.
func (r *rkRing) firstAdjugateColumn(m [][]rkElem) (u []rkElem, delta rkElem) {
	u = make([]rkElem, len(m))
	delta = r.zero()
	for i := range m {
		minor := r.det(ffMinor(m, 0, i))
		if i%2 == 1 {
			minor = r.sub(r.zero(), minor)
		}
		u[i] = minor
		delta = r.add(delta, r.mul(m[0][i], minor))
	}
	return u, delta
}

// adjugateColumnHolds checks m*U = Delta*e_0 exactly.
func (r *rkRing) adjugateColumnHolds(m [][]rkElem, u []rkElem, delta rkElem) bool {
	for row := range m {
		acc := r.zero()
		for i := range u {
			acc = r.add(acc, r.mul(m[row][i], u[i]))
		}
		want := r.zero()
		if row == 0 {
			want = delta
		}
		if !r.equal(acc, want) {
			return false
		}
	}
	return true
}

// ---------------------------------------------------------------------------------------
// Reading Q(x)(z)[y] elements over K into R_K-coordinates
// ---------------------------------------------------------------------------------------

// rkYCoeff is one y-coefficient N(x,z,c)/D(x,c) after reduction modulo P: num is N in the power
// basis of R_K and den the z-free denominator D in K[x].
type rkYCoeff struct {
	num     rkElem
	den     kxElem
	present bool
}

func (f *kqField) readYPoly(p *polynomial.PolyOverField, n int, xVar, yVar, zVar string, d int) ([]rkYCoeff, string) {
	out := make([]rkYCoeff, n)
	if p == nil || p.IsZero() {
		return out, ""
	}
	if p.Var != "" && p.Var != yVar {
		return nil, fmt.Sprintf("polynomial variable %q, want %q", p.Var, yVar)
	}
	read := func(exp int, rf *polynomial.RationalFunc) string {
		if rf == nil || rf.IsZero() {
			return ""
		}
		if exp < 0 || exp >= n {
			return fmt.Sprintf("y-degree %d is not below the curve degree %d", exp, n)
		}
		if out[exp].present {
			return fmt.Sprintf("two y^%d coefficients", exp)
		}
		if polyMVContainsVar(rf.Den, zVar) {
			return fmt.Sprintf("the y^%d coefficient keeps %s in its denominator after reduction", exp, zVar)
		}
		den := kxFromConst(kqOne())
		if rf.Den != nil {
			var ok bool
			den, ok = f.kqRead(rf.Den, xVar)
			if !ok {
				return fmt.Sprintf("the y^%d denominator is not a polynomial in %s and %s over Q", exp, xVar, f.cVar)
			}
			if kxIsZero(den) {
				return fmt.Sprintf("the y^%d denominator is zero", exp)
			}
		}
		parts, ok := polyMVPowerBasisNumerators(rf.Num, zVar, d)
		if !ok {
			return fmt.Sprintf("the y^%d numerator has %s-degree >= %d", exp, zVar, d)
		}
		num := make(rkElem, d)
		for i, part := range parts {
			e, ok := f.kqRead(part, xVar)
			if !ok {
				return fmt.Sprintf("the y^%d numerator has a coefficient that is not a polynomial in %s and %s over Q", exp, xVar, f.cVar)
			}
			num[i] = e
		}
		out[exp] = rkYCoeff{num: num, den: den, present: true}
		return ""
	}
	if why := read(0, p.Const); why != "" {
		return nil, why
	}
	for t := p.Head; t != nil; t = t.Next {
		if why := read(t.Exp, t.Coeff); why != "" {
			return nil, why
		}
	}
	return out, ""
}

// clearDenominators writes sum (N_k/D_k) y^k as sum vHat[k] y^k / common with common in Q[x]. Each
// K[x] denominator D_k is rationalized, N_k/D_k = N_k*conj(D_k)/Nm(D_k) with Nm(D_k) in Q[x], and
// common is a common multiple of the Nm(D_k) (ffLCM); vHat[k] = N_k*conj(D_k)*(common/Nm(D_k)).
// That common is a common multiple is not assumed: every quotient is checked by exact division.
func (r *rkRing) clearDenominators(cs []rkYCoeff) (vHat []rkElem, common hzPoly, why string) {
	norms := make([]hzPoly, len(cs))
	for k, c := range cs {
		if !c.present {
			continue
		}
		norms[k] = r.f.kxNorm(c.den)
		if len(norms[k]) == 0 {
			return nil, nil, fmt.Sprintf("the y^%d denominator has norm zero", k)
		}
		if common == nil {
			common = hzTrim(norms[k])
		} else {
			common = ffLCM(common, norms[k])
		}
	}
	if common == nil {
		common = hzInt(1)
	}
	vHat = make([]rkElem, len(cs))
	for k, c := range cs {
		if !c.present {
			vHat[k] = r.zero()
			continue
		}
		quo, rem, ok := hzDivMod(common, norms[k])
		if !ok || len(rem) != 0 {
			return nil, nil, fmt.Sprintf("the common denominator is not a multiple of the y^%d denominator norm", k)
		}
		vHat[k] = r.scaleKX(r.scaleX(c.num, quo), r.f.kxConj(c.den))
	}
	return vHat, common, ""
}

// ---------------------------------------------------------------------------------------
// The route
// ---------------------------------------------------------------------------------------

// rkMaxDimension bounds deg P for the Laplace determinants (CLAUDE.md section 7 override): the
// d x d multiplication matrix of Delta needs d minors of size d-1, each (d-1)! terms. Past it the
// route declines and the unchanged elimination runs. The correct version would use a fraction-free
// Bareiss determinant over K[x] with exact division through the norm.
const rkMaxDimension = 6

// algebraicDLogTraceFractionFreeOverK computes
//
//	Tr_{L/K}( c(z) * D(v)/v ),   L = K[z]/(P),   K = Q(alpha) quadratic,
//
// as an element of K(x)[y]/(F), F the curve's minimal polynomial, WITHOUT inverting anything in
// K(x). It returns (result, true, nil) on success and (nil, false, nil) on a DECLINE, never an
// error: the caller then falls back to solveAlgebraicDLogTraceOverField. The result is the SAME
// element that route computes, which is what the gate's comparison against h needs.
//
// THE MATHEMATICS is the absolute route's (see algebraicDLogTraceFractionFree): R_K = K[x][z]/(p),
// p = P/lead(P), is a commutative ring and R_K[y]/(F) is a free R_K-module on 1, y, ..., y^(n-1)
// (F is monic over Q[x]). Lang Prop. 4.16 on the matrix M of multiplication by vHat gives
// vHat*U = Delta (mod F, p) with U the first adjugate column of M and Delta = det M in R_K, so
// c*D(v)/v = (dV * c*G)/(dD * Delta) with G = dvHat*U mod F. Delta is inverted one level down with
// the same identity: the d x d matrix L of multiplication by Delta on 1, z, ..., z^(d-1) over K[x]
// has first adjugate column Delta* with Delta*Delta* = N1 = det L = N_{L(x)/K(x)}(Delta) in K[x].
// The relative trace is K(x)-linear in the z-coordinates, Tr(sum w_i z^i) = sum w_i s_i with s_i
// the K-valued power sums of the roots of P. The y^k coefficient of the answer is therefore
//
//	dV * sum_i s_i (c*G[k]*Delta*)[i]  /  (dD * N1),
//
// and N1 in K[x] is rationalized once, over conj(N1), so the denominator lies in Q[x] and the
// fraction is cancelled by one budgeted Euclid in Q[x] (ffMonicGCD) over the gcd of its three
// components.
//
// SCOPE (anything else declines): the coefficient field is Q with exactly one algebraic constant
// of degree 2; P a polynomial of degree 1..rkMaxDimension in a named variable z with coefficients
// in K; the curve monic after scaling, of degree 2..4, with coefficients in Q[x]; v and dv, after
// reduction modulo P, of y-degree < n with every coefficient N(x,z,c)/D(x,c) (D free of z, the
// z-degree of N below deg P, rational numbers and the variables x, z and the constant only).
func algebraicDLogTraceFractionFreeOverK(
	P *polynomial.PolyOverField,
	v, dv *AlgebraicFunction,
	cPoly *polynomial.PolyOverField,
	field *polynomial.DifferentialField,
) (*AlgebraicFunction, bool, error) {
	result, why := algebraicDLogTraceFractionFreeOverKCore(P, v, dv, cPoly, field)
	if result == nil {
		dlogFractionFreeRelStats.declined.Add(1)
		mrlDebugf("dlogFractionFreeOverK: declined: %s", why)
		return nil, false, nil
	}
	dlogFractionFreeRelStats.used.Add(1)
	return result, true, nil
}

func algebraicDLogTraceFractionFreeOverKCore(
	P *polynomial.PolyOverField,
	v, dv *AlgebraicFunction,
	cPoly *polynomial.PolyOverField,
	field *polynomial.DifferentialField,
) (*AlgebraicFunction, string) {
	if P == nil || v == nil || dv == nil || v.Rep == nil || dv.Rep == nil {
		return nil, "missing input"
	}
	kf, why := kqFieldOf(field)
	if kf == nil {
		return nil, why
	}
	ext := v.Extension
	if ext == nil || ext != dv.Extension || ext.MinimalPoly == nil {
		return nil, "v and dv do not share one extension"
	}
	xVar, yVar, zVar := ext.BaseVar, ext.ExtVar, P.Var
	d := P.Degree()
	if d < 1 || d > rkMaxDimension || zVar == "" {
		return nil, fmt.Sprintf("P is not a polynomial of degree 1..%d in a named variable", rkMaxDimension)
	}
	if xVar == "" || yVar == "" || xVar == yVar || zVar == xVar || zVar == yVar ||
		kf.cVar == xVar || kf.cVar == yVar || kf.cVar == zVar {
		return nil, fmt.Sprintf("the variables x=%q, y=%q, z=%q, c=%q are not distinct", xVar, yVar, zVar, kf.cVar)
	}
	if v.Rep.IsZero() {
		return nil, "v is zero"
	}
	n := ext.MinimalPoly.Degree()
	if n < 2 || n > 4 {
		return nil, fmt.Sprintf("curve degree %d is outside the supported range 2..4", n)
	}
	model, why := hessFiniteModel(ext)
	if model == nil {
		return nil, "curve model: " + why
	}
	f := model.F // monic: f[n] = 1, every f[i] in Q[x]
	if len(f) != n+1 {
		return nil, "curve model has an unexpected shape"
	}

	// P over K, scaled to the monic p(z) that defines R_K. The quotient ring is the same.
	pCoeffs, err := polyOverFieldCoeffsByDegree(P)
	if err != nil {
		return nil, "P: " + err.Error()
	}
	pK := make([]kqConst, d+1)
	for i := range pK {
		c, ok := kf.kqReadConst(pCoeffs[i], xVar)
		if !ok {
			return nil, fmt.Sprintf("the z^%d coefficient of P is not a constant of K", i)
		}
		pK[i] = c
	}
	leadInv, ok := kf.cInv(pK[d])
	if !ok {
		return nil, "the leading coefficient of P is zero in K"
	}
	ring := &rkRing{f: kf, d: d, p: make([]kqConst, d)}
	for i := 0; i < d; i++ {
		ring.p[i] = kf.cMul(pK[i], leadInv)
	}

	// c(z), reduced modulo p (exactly the reduction modulo P the other routes apply).
	cvec := []kqConst{kqZero(), kqOne()} // c(z) = z
	if cPoly != nil && !cPoly.IsZero() {
		if cPoly.Head != nil && cPoly.Var != zVar {
			return nil, "c(z) is not a polynomial in the residue variable"
		}
		cvec = make([]kqConst, cPoly.Degree()+1)
		for i := range cvec {
			cvec[i] = kqZero()
		}
		put := func(exp int, rf *polynomial.RationalFunc) bool {
			if exp < 0 || exp >= len(cvec) {
				return false
			}
			c, ok := kf.kqReadConst(rf, xVar)
			if !ok {
				return false
			}
			cvec[exp] = kf.cAdd(cvec[exp], c)
			return true
		}
		if cPoly.Const != nil && !cPoly.Const.IsZero() && !put(0, cPoly.Const) {
			return nil, "c(z) has a coefficient that is not a constant of K"
		}
		for t := cPoly.Head; t != nil; t = t.Next {
			if !put(t.Exp, t.Coeff) {
				return nil, "c(z) has a coefficient that is not a constant of K"
			}
		}
	}
	for j := len(cvec) - 1; j >= d; j-- {
		top := cvec[j]
		if top.isZero() {
			continue
		}
		for i := 0; i < d; i++ {
			cvec[j-d+i] = kf.cSub(cvec[j-d+i], kf.cMul(top, ring.p[i]))
		}
		cvec[j] = kqZero()
	}
	cElem := ring.zero()
	for i := 0; i < d && i < len(cvec); i++ {
		cElem[i] = kxFromConst(cvec[i])
	}

	sums := kf.powerSums(ring.p, d)

	// The same reduction the tower route applies first: every coefficient to its representative in
	// L(x) = K(x)[z]/(P), with a z-free denominator.
	vRep, err := reducePolyOverFieldCoeffsModulo(v.Rep, P, zVar, field)
	if err != nil {
		return nil, "reducing v modulo P: " + err.Error()
	}
	dvRep, err := reducePolyOverFieldCoeffsModulo(dv.Rep, P, zVar, field)
	if err != nil {
		return nil, "reducing dv modulo P: " + err.Error()
	}
	vCoeffs, why := kf.readYPoly(vRep, n, xVar, yVar, zVar, d)
	if why != "" {
		return nil, "v: " + why
	}
	dvCoeffs, why := kf.readYPoly(dvRep, n, xVar, yVar, zVar, d)
	if why != "" {
		return nil, "dv: " + why
	}
	vPresent := false
	for _, c := range vCoeffs {
		vPresent = vPresent || c.present
	}
	if !vPresent {
		return nil, "v reduces to zero modulo P"
	}

	// Step 1. v = vHat/dV and dv = dvHat/dD with vHat, dvHat in R_K[y] and dV, dD in Q[x].
	vHat, dV, why := ring.clearDenominators(vCoeffs)
	if why != "" {
		return nil, "v: " + why
	}
	dvHat, dD, why := ring.clearDenominators(dvCoeffs)
	if why != "" {
		return nil, "dv: " + why
	}

	// Steps 2-3. The multiplication matrix of vHat and its first adjugate column (Lang Prop. 4.16).
	m := ring.multiplicationMatrix(vHat, f)
	adj, delta := ring.firstAdjugateColumn(m)
	if !ring.adjugateColumnHolds(m, adj, delta) {
		return nil, "the adjugate identity M*U = Delta*e_0 failed"
	}
	if ring.isZero(delta) {
		return nil, "Delta = det M is zero"
	}

	// Step 4. G = dvHat * U mod F, checked against its defining relation vHat*G = Delta*dvHat, then
	// weighted by c(z).
	g0 := ring.yMulMod(dvHat, adj, f)
	vg := ring.yMulMod(vHat, g0, f)
	for k := 0; k < n; k++ {
		if !ring.equal(vg[k], ring.mul(delta, dvHat[k])) {
			return nil, "the identity vHat*G = Delta*dvHat failed"
		}
	}
	g := make([]rkElem, n)
	for k := range g {
		g[k] = ring.mul(cElem, g0[k])
	}

	// Step 5. Invert the single element Delta of R_K: L is the matrix of multiplication by Delta on
	// 1, z, ..., z^(d-1) over K[x], whose first adjugate column Delta* gives Delta*Delta* = N1 in
	// K[x]. (The Q route first divides out the content of Delta; that is only a size reduction and
	// the final Euclid below removes the same factor.)
	l := make([][]kxElem, d)
	for i := range l {
		l[i] = make([]kxElem, d)
	}
	column := delta
	for j := 0; j < d; j++ {
		for i := 0; i < d; i++ {
			l[i][j] = column[i]
		}
		column = ring.mulZ(column)
	}
	deltaStar := make(rkElem, d)
	var n1 kxElem
	for i := 0; i < d; i++ {
		minor := kf.kxDet(ffMinor(l, 0, i))
		if i%2 == 1 {
			minor = kxSub(kxElem{}, minor)
		}
		deltaStar[i] = minor
		n1 = kxAdd(n1, kf.kxMul(l[0][i], minor))
	}
	if kxIsZero(n1) {
		return nil, "N(Delta) = 0: Delta is a zero divisor of R_K, so P is reducible over K"
	}
	unit := ring.mul(delta, deltaStar)
	for i := range unit {
		var want kxElem
		if i == 0 {
			want = n1
		}
		if !kxEqual(unit[i], want) {
			return nil, "the identity Delta*Delta* = N1 failed"
		}
	}

	// Steps 6-7. The trace of every y-coefficient, N1 rationalized over its conjugate, and the final
	// cancellation in Q[x].
	n1Conj := kf.kxConj(n1)
	den := hzMul(dD, kf.kxNorm(n1))
	if len(den) == 0 {
		return nil, "the rationalized denominator is zero"
	}
	out := polynomial.NewPolyOverFieldZero()
	for k := 0; k < n; k++ {
		h := ring.mul(g[k], deltaStar)
		var trace kxElem
		for i := 0; i < d; i++ {
			trace = kxAdd(trace, kf.kxMulConst(h[i], sums[i]))
		}
		num := kf.kxMul(kxScaleX(trace, dV), n1Conj)
		if kxIsZero(num) {
			continue
		}
		num0, num1, denK := num[0], num[1], den
		// Cancel the common factor in Q[x] (CLAUDE.md section 7 guardrail, the same budgeted Euclid
		// as the absolute route): when the budget runs out the exact, unreduced fraction is returned,
		// which changes the representation only, never the value.
		common, okGCD := ffMonicGCD(denK, num0)
		if okGCD {
			common, okGCD = ffMonicGCD(common, num1)
		}
		if okGCD && hzDeg(common) > 0 {
			q0, r0, ok0 := hzDivMod(num0, common)
			q1, r1, ok1 := hzDivMod(num1, common)
			qd, rd, ok2 := hzDivMod(denK, common)
			if !ok0 || !ok1 || !ok2 || len(r0) != 0 || len(r1) != 0 || len(rd) != 0 {
				return nil, "the final gcd cancellation was not exact"
			}
			num0, num1, denK = q0, q1, qd
		}
		coeff := kf.kqToRF(num0, num1, denK, xVar)
		if coeff == nil || coeff.IsZero() {
			continue
		}
		if k == 0 {
			out = out.Add(polynomial.NewPolyOverFieldConst(coeff))
		} else {
			out = out.Add(polynomial.NewPolyOverFieldMonomial(yVar, coeff, k))
		}
	}
	return NewAlgebraicFunction(out, ext), ""
}

// powerSums returns s_0..s_{d-1}, the power sums of the roots of the monic p(z) = z^d + sum p[i] z^i
// over K, by Newton's identities: with e_i = (-1)^i p[d-i],
//
//	s_0 = d,  s_k = sum_{i=1}^{k-1} (-1)^(i-1) e_i s_{k-i} + (-1)^(k-1) k e_k       (k <= d).
//
// The i = k term of the convolution is REPLACED by k*e_k, as in residueRootPowerSumsOverK.
func (f *kqField) powerSums(p []kqConst, d int) []kqConst {
	e := make([]kqConst, d+1)
	e[0] = kqOne()
	for i := 1; i <= d; i++ {
		e[i] = p[d-i]
		if i%2 == 1 {
			e[i] = f.cNeg(e[i])
		}
	}
	s := make([]kqConst, d)
	s[0] = kqConst{big.NewRat(int64(d), 1), new(big.Rat)}
	for k := 1; k < d; k++ {
		sum := kqZero()
		for i := 1; i <= k-1; i++ {
			term := f.cMul(e[i], s[k-i])
			if i%2 == 0 {
				term = f.cNeg(term)
			}
			sum = f.cAdd(sum, term)
		}
		extra := f.cScale(e[k], big.NewRat(int64(k), 1))
		if k%2 == 0 {
			extra = f.cNeg(extra)
		}
		s[k] = f.cAdd(sum, extra)
	}
	return s
}

// kqToRF assembles (num0(x) + num1(x)*c) / den(x) as a RationalFunc in the repo's variables.
func (f *kqField) kqToRF(num0, num1, den hzPoly, xVar string) *polynomial.RationalFunc {
	numPoly := hzToPolyMV(num0, xVar)
	if len(hzTrim(num1)) > 0 {
		numPoly = numPoly.Add(hzToPolyMV(num1, xVar).Mul(polynomial.NewPolyVar(f.cVar)))
	}
	return polynomial.NewRationalFunc(numPoly, hzToPolyMV(den, xVar))
}
