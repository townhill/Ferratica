// algebraic/k_norm.go
//
// The norm of an element of K(x)[y]/(M) as a polynomial of K[x], K = Q[z]/(P), computed by
// evaluation and interpolation (Ferratica-vr98d).
//
// WHY. The divisor-sum exactness filters (kFiniteDivisorIsExactOrderL, kCandidateFiniteDivisorIsExact)
// read the finite zero divisor of a candidate u off deg_x Norm(u) (Trager p.277). AlgebraicFunction.Norm
// computes Res_y(M, u) by a subresultant PRS over the field Q(z)(x), reducing modulo P only at the
// end, and every coefficient operation there normalizes a bivariate rational function by a gcd. On
// y^6 = (1+2x)^2 (2-x)^3 with K of degree 6 (the residue field of ∫ (1+2x)^(1/3)/((3+x) sqrt(2-x)) dx)
// one norm of a degree-4 element took 0.9, 6.7, 31, 36 and 50 s at the orders l = 2..6, and the
// order scan never finished.
//
// THE MATH. Let n = deg_y M with M monic in y, u = Σ_e u_e(x) y^e of formal degree m, and L ∈ Q[x]
// the lcm of the denominators of the u_e, so ũ = L·u ∈ K[x][y].
//
//  1. Norm(u) = Res_y(M, u) for monic M (the convention of AlgebraicFunction.Norm), and the resultant
//     is the determinant of the Sylvester matrix, which has n rows of coefficients of the second
//     argument, so Res_y(M, ũ) = L^n · Res_y(M, u) (von zur Gathen & Gerhard, Modern Computer Algebra,
//     §6.3, the Sylvester matrix).
//  2. Evaluation at x = x0 is a ring homomorphism K[x] → K and the determinant is a polynomial in the
//     entries, so R := Res_y(M, ũ) satisfies R(x0) = det Syl(M(x0, y), ũ(x0, y)) with the FORMAL
//     degrees n and m, even where the leading coefficient of ũ vanishes at x0 (MCA Lemma 6.25 and its
//     proof: modulo the ideal, r̄ = lc(f̄)^i · res(f̄, ḡ), and lc(M) = 1).
//  3. deg_x R <= (n + m) · max(deg_x M, deg_x ũ) (MCA Theorem 6.22, with the roles of the variables
//     exchanged: the resultant eliminates y and its degree is bounded in x).
//  4. A polynomial of degree <= B over the field K is determined by its values at B+1 distinct points
//     (MCA §5.2, the uniqueness of the Lagrange interpolant; Newton's form, Exercise 5.11).
//  5. Norm(u) = R / L^n, an exact division in K[x] exactly when Norm(u) ∈ K[x] (no finite poles).
//
// So R is interpolated from B+1 determinants over K, each of size n+m, with every product reduced
// modulo P (kArith), and divided by L^n. The result is the same polynomial AlgebraicFunction.Norm
// returns, reduced into K; a nonzero remainder means Norm(u) has finite poles, which the callers
// already treat as "cannot judge". Shapes outside these hypotheses (M not monic, a denominator
// carrying z or anything but x, a symbol other than x and z) decline, and the callers fall back
// to AlgebraicFunction.Norm.
package algebraic

import (
	"math/big"

	"ferratica/polynomial"
)

// normStatus is the outcome of normInK.
type normStatus int

const (
	normUnsupported normStatus = iota // outside the hypotheses of the file comment
	normComputed                      // Norm(u) ∈ K[x], returned
	normHasPoles                      // R mod L^n != 0: Norm(u) has finite poles
)

// normForJudging returns Norm(u) as a polynomial of K[x] for the exactness filters, or ok=false
// ("cannot judge") when the norm has finite poles or cannot be computed. It uses normInK and falls
// back to AlgebraicFunction.Norm, reduced into K, only for inputs outside normInK's hypotheses.
func (k *kArith) normForJudging(u *polynomial.PolyOverField, ext *AlgebraicExtension) (kxPoly, bool) {
	switch p, status := k.normInK(u, ext); status {
	case normComputed:
		return p, true
	case normHasPoles:
		return nil, false
	}
	// Only the torsion generators over Q(params) use the closed form: every other caller keeps
	// declining to judge a parametric norm, and the routes after it depend on that.
	if k.eliminationWork != nil {
		if p, ok := k.quadraticNorm(u, ext); ok {
			return p, true
		}
	}
	norm, err := NewAlgebraicFunction(u, ext).Norm()
	if err != nil || norm == nil || norm.IsZero() || norm.Den == nil || !norm.Den.IsOne() {
		return nil, false
	}
	return k.polyMVToKx(norm.Num, ext.BaseVar)
}

// quadraticNorm is the norm of u = u0 + u1·y on y² = M in closed form, u0² − u1²·M, for coefficients
// that are polynomials in x over K. It covers what normInK leaves to the PRS, coefficients in
// Q(params) (Ferratica-6mf13). ok=false: not that shape.
func (k *kArith) quadraticNorm(u *polynomial.PolyOverField, ext *AlgebraicExtension) (kxPoly, bool) {
	if u == nil || ext == nil || u.Degree() > 1 {
		return nil, false
	}
	M, ok := extensionRadicand(ext)
	if !ok || ext.MinimalPoly == nil || ext.MinimalPoly.Degree() != 2 {
		return nil, false
	}
	xVar := ext.BaseVar
	u0, ok := k.xPolynomialRF(kCoeffAtExp(u, 0), xVar)
	if !ok {
		return nil, false
	}
	u1, ok := k.xPolynomialRF(kCoeffAtExp(u, 1), xVar)
	if !ok {
		return nil, false
	}
	m, ok := k.polyMVToKx(M, xVar)
	if !ok {
		return nil, false
	}
	u0Sq := k.kxMul(u0, u0)
	u1Sq := k.kxMul(u1, u1)
	if u0Sq == nil || u1Sq == nil {
		return nil, false
	}
	u1SqM := k.kxMul(u1Sq, m)
	if u1SqM == nil {
		return nil, false
	}
	neg := k.kxScale(u1SqM, polynomial.NewRationalConst(big.NewRat(-1, 1)))
	if neg == nil {
		return nil, false
	}
	norm := k.kxAdd(u0Sq, neg)
	if norm == nil || k.kxDeg(norm) < 0 {
		return nil, false // the zero norm of u = 0 judges nothing, as in the PRS path
	}
	return norm, true
}

// normInK returns Norm_{K(x)(y)/K(x)}(u) as a polynomial of K[x] (status normComputed), reports
// finite poles (normHasPoles), or declines a shape outside the hypotheses of the file comment or an
// arithmetic failure (normUnsupported, where the caller keeps AlgebraicFunction.Norm).
func (k *kArith) normInK(u *polynomial.PolyOverField, ext *AlgebraicExtension) (kxPoly, normStatus) {
	if k == nil || k.P == nil || u == nil || u.IsZero() || ext == nil || ext.MinimalPoly == nil {
		return nil, normUnsupported
	}
	xVar := ext.BaseVar
	M := ext.MinimalPoly
	n := M.Degree()
	if n < 1 || !k.onlyXAndZ(M, xVar) || !k.onlyXAndZ(u, xVar) {
		// Parameters in the coefficients: the determinants and the interpolation would run over
		// Q(params)[z]/(P), which is not shown to be cheaper than the PRS, so those keep it.
		return nil, normUnsupported
	}
	// The coefficients of M, as polynomials of K[x]; M must be monic in y.
	mc := make([]kxPoly, n+1)
	for i := 0; i <= n; i++ {
		c, ok := k.xPolynomialRF(kCoeffAtExp(M, i), xVar)
		if !ok {
			return nil, normUnsupported
		}
		mc[i] = c
	}
	if k.kxDeg(mc[n]) != 0 || !k.isZero(k.sub(mc[n][0], polynomial.NewRationalOne())) {
		return nil, normUnsupported
	}
	// ũ = L·u with L the lcm of the denominators of u's coefficients (step 1).
	m := u.Degree()
	L := polynomial.NewPolyConst(big.NewRat(1, 1))
	for e := 0; e <= m; e++ {
		c := kCoeffAtExp(u, e)
		if c == nil || c.IsZero() {
			continue
		}
		if !polyMVOnlyInVar(c.Den, xVar) {
			return nil, normUnsupported
		}
		g := polynomial.PolyMVGCD(L, c.Den)
		if g == nil || g.IsZero() {
			return nil, normUnsupported
		}
		cof, err := polynomial.PolyMVExactDiv(c.Den, g)
		if err != nil || cof == nil {
			return nil, normUnsupported
		}
		L = L.Mul(cof)
	}
	uc := make([]kxPoly, m+1)
	for e := 0; e <= m; e++ {
		c := kCoeffAtExp(u, e)
		if c == nil || c.IsZero() {
			uc[e] = kxPoly{}
			continue
		}
		cof, err := polynomial.PolyMVExactDiv(L, c.Den)
		if err != nil || cof == nil {
			return nil, normUnsupported
		}
		p, ok := k.polyMVToKx(c.Num.Mul(cof), xVar)
		if !ok {
			return nil, normUnsupported
		}
		uc[e] = p
	}
	// The degree bound of step 3.
	degX := 0
	for _, c := range mc {
		if d := k.kxDeg(c); d > degX {
			degX = d
		}
	}
	for _, c := range uc {
		if d := k.kxDeg(c); d > degX {
			degX = d
		}
	}
	B := (n + m) * degX
	// Values of R at x0 = 0, 1, ..., B (step 2).
	vals := make([]*polynomial.RationalFunc, B+1)
	for t := 0; t <= B; t++ {
		x0 := polynomial.NewRationalConst(big.NewRat(int64(t), 1))
		f := make([]*polynomial.RationalFunc, n+1)
		for i := range f {
			if f[i] = k.kxEvalRational(mc[i], x0); f[i] == nil {
				return nil, normUnsupported
			}
		}
		g := make([]*polynomial.RationalFunc, m+1)
		for i := range g {
			if g[i] = k.kxEvalRational(uc[i], x0); g[i] == nil {
				return nil, normUnsupported
			}
		}
		r, ok := k.detK(sylvesterK(f, g))
		if !ok {
			return nil, normUnsupported
		}
		vals[t] = r
	}
	// Interpolation (step 4) and the exact division by L^n (step 5).
	R, ok := k.interpolateConsecutive(vals)
	if !ok {
		return nil, normUnsupported
	}
	Lk, ok := k.polyMVToKx(L, xVar)
	if !ok {
		return nil, normUnsupported
	}
	Ln := k.kxPowFull(Lk, n)
	if Ln == nil {
		return nil, normUnsupported
	}
	quo, rem, ok := k.kxDivMod(R, Ln)
	if !ok {
		return nil, normUnsupported
	}
	if k.kxDeg(rem) >= 0 {
		return nil, normHasPoles
	}
	return quo, normComputed
}

// onlyXAndZ reports whether every coefficient of p (a polynomial in y) involves no symbol but x
// and the residue variable z.
func (k *kArith) onlyXAndZ(p *polynomial.PolyOverField, xVar string) bool {
	for e := 0; e <= p.Degree(); e++ {
		c := kCoeffAtExp(p, e)
		if c == nil {
			continue
		}
		for _, side := range []*polynomial.PolyMV{c.Num, c.Den} {
			for v := range polyMVVars(side) {
				if v != xVar && v != k.zVar {
					return false
				}
			}
		}
	}
	return true
}

// xPolynomialRF converts a rational function whose denominator is free of x (a polynomial of K[x]
// over a constant) into a kxPoly.
func (k *kArith) xPolynomialRF(rf *polynomial.RationalFunc, xVar string) (kxPoly, bool) {
	if rf == nil || rf.IsZero() {
		return kxPoly{}, true
	}
	if polyMVContainsVar(rf.Den, xVar) {
		return nil, false
	}
	num, ok := k.polyMVToKx(rf.Num, xVar)
	if !ok {
		return nil, false
	}
	scale := k.red(polynomial.NewRationalFunc(polynomial.NewPolyConst(big.NewRat(1, 1)), rf.Den))
	if scale == nil {
		return nil, false
	}
	return k.kxScale(num, scale), true
}

// polyMVOnlyInVar reports whether p is a nonzero polynomial in v alone (rational coefficients).
func polyMVOnlyInVar(p *polynomial.PolyMV, v string) bool {
	if p == nil || p.IsZero() {
		return false
	}
	if p.Var == "" {
		return true
	}
	if p.Var != v {
		return false
	}
	for t := p.Head; t != nil; t = t.Next {
		if t.Coeff != nil && t.Coeff.Var != "" {
			return false
		}
	}
	return true
}

// kxEvalRational evaluates a ∈ K[x] at the rational x0 by Horner's rule.
func (k *kArith) kxEvalRational(a kxPoly, x0 *polynomial.RationalFunc) *polynomial.RationalFunc {
	v := polynomial.NewRationalZero()
	for i := k.kxDeg(a); i >= 0; i-- {
		if v = k.add(v.Mul(x0), k.kxAt(a, i)); v == nil {
			return nil
		}
	}
	return v
}

// sylvesterK is the Sylvester matrix of f (degree n = len(f)-1, f[n] != 0) and g (FORMAL degree
// m = len(g)-1): m rows of f's coefficients, then n rows of g's, highest degree first.
func sylvesterK(f, g []*polynomial.RationalFunc) [][]*polynomial.RationalFunc {
	n, m := len(f)-1, len(g)-1
	size := n + m
	rows := make([][]*polynomial.RationalFunc, size)
	for r := range rows {
		rows[r] = make([]*polynomial.RationalFunc, size)
		for c := range rows[r] {
			rows[r][c] = polynomial.NewRationalZero()
		}
	}
	for r := 0; r < m; r++ {
		for j := 0; j <= n; j++ {
			rows[r][r+j] = f[n-j]
		}
	}
	for r := 0; r < n; r++ {
		for j := 0; j <= m; j++ {
			rows[m+r][r+j] = g[m-j]
		}
	}
	return rows
}

// detK is the determinant over the field K by Gaussian elimination (rows are modified in place).
func (k *kArith) detK(a [][]*polynomial.RationalFunc) (*polynomial.RationalFunc, bool) {
	size := len(a)
	if size == 0 {
		return polynomial.NewRationalOne(), true
	}
	det := polynomial.NewRationalOne()
	negate := false
	for c := 0; c < size; c++ {
		piv := -1
		for r := c; r < size; r++ {
			if !k.isZero(a[r][c]) {
				piv = r
				break
			}
		}
		if piv < 0 {
			return polynomial.NewRationalZero(), true
		}
		if piv != c {
			a[piv], a[c] = a[c], a[piv]
			negate = !negate
		}
		inv, err := k.inv(a[c][c])
		if err != nil {
			return nil, false
		}
		if det = k.mul(det, a[c][c]); det == nil {
			return nil, false
		}
		for r := c + 1; r < size; r++ {
			if k.isZero(a[r][c]) {
				continue
			}
			factor := k.mul(a[r][c], inv)
			if factor == nil {
				return nil, false
			}
			for j := c + 1; j < size; j++ {
				if k.isZero(a[c][j]) {
					continue
				}
				if a[r][j] = k.sub(a[r][j], k.mul(factor, a[c][j])); a[r][j] == nil {
					return nil, false
				}
			}
		}
	}
	if negate {
		det = det.Neg()
	}
	return det, true
}

// interpolateConsecutive returns the polynomial of degree < len(vals) over K taking vals[t] at
// x = t, by Newton's divided differences (the nodes are 0, 1, ..., so x_i - x_{i-j} = j).
func (k *kArith) interpolateConsecutive(vals []*polynomial.RationalFunc) (kxPoly, bool) {
	N := len(vals)
	if N == 0 {
		return kxPoly{}, true
	}
	a := make([]*polynomial.RationalFunc, N)
	copy(a, vals)
	for j := 1; j < N; j++ {
		inv := polynomial.NewRationalConst(big.NewRat(1, int64(j)))
		for i := N - 1; i >= j; i-- {
			if a[i] = k.sub(a[i], a[i-1]); a[i] == nil {
				return nil, false
			}
			a[i] = a[i].Mul(inv)
		}
	}
	// p = a[N-1]; p = p·(x - i) + a[i] for i = N-2, ..., 0.
	p := kxPoly{a[N-1]}
	for i := N - 2; i >= 0; i-- {
		next := make(kxPoly, len(p)+1)
		for d := range next {
			next[d] = polynomial.NewRationalZero()
		}
		shift := polynomial.NewRationalConst(big.NewRat(int64(-i), 1))
		for d, c := range p {
			if c == nil || c.IsZero() {
				continue
			}
			next[d+1] = k.add(next[d+1], c)
			next[d] = k.add(next[d], c.Mul(shift))
			if next[d+1] == nil || next[d] == nil {
				return nil, false
			}
		}
		if next[0] = k.add(next[0], a[i]); next[0] == nil {
			return nil, false
		}
		p = next
	}
	return p, true
}
