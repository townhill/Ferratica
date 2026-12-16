// algebraic/mixed_divisor_poly.go
//
// Exact dense arithmetic for the mixed-case divisor machinery (mixed_divisor_*.go).
//
// The setting is Bronstein's mixed case (Bronstein 1990, §1, pp.128-130): K = k(θ, y) with θ
// transcendental over k and y algebraic over k(θ). Here k = Q(params) — x is only a
// coefficient, the derivation plays no role — so every object below lives over the field k:
//
//   - mxPoly:  a univariate polynomial in θ (or in the chart variable s = 1/θ), dense, with
//     coefficients *polynomial.RationalFunc in the parameters (θ-free);
//   - mxYPoly: a polynomial in y with mxPoly coefficients, reduced by the binomial y^n = g;
//   - mxFrac:  an element of k(θ) as a reduced quotient of two mxPoly;
//   - Gaussian elimination over k (nullspaces) and over k(θ) (square solves).
//
// All of it is exact: RationalFunc arithmetic normalizes by a multivariate gcd, and no step
// samples or rounds. Nothing here is integration-specific.
package algebraic

import (
	"fmt"
	"math/big"

	"ferratica/polynomial"
)

// mxPoly is a dense polynomial: index i holds the coefficient of the variable's i-th power.
// The zero polynomial is the empty slice. Coefficients never mention the polynomial's own
// variable.
type mxPoly []*polynomial.RationalFunc

func mxRFZero(c *polynomial.RationalFunc) bool { return c == nil || c.IsZero() }

func mxRFEqual(a, b *polynomial.RationalFunc) bool {
	if mxRFZero(a) || mxRFZero(b) {
		return mxRFZero(a) && mxRFZero(b)
	}
	return a.Sub(b).IsZero()
}

// mxDense copies a, replacing nil entries by explicit zeros and dropping trailing zeros.
func mxDense(a mxPoly) mxPoly {
	n := len(a)
	for n > 0 && mxRFZero(a[n-1]) {
		n--
	}
	out := make(mxPoly, n)
	for i := 0; i < n; i++ {
		if a[i] == nil {
			out[i] = polynomial.NewRationalZero()
		} else {
			out[i] = a[i]
		}
	}
	return out
}

func mxDeg(a mxPoly) int {
	for i := len(a) - 1; i >= 0; i-- {
		if !mxRFZero(a[i]) {
			return i
		}
	}
	return -1
}

func mxIsZero(a mxPoly) bool { return mxDeg(a) < 0 }

func mxAt(a mxPoly, i int) *polynomial.RationalFunc {
	if i < 0 || i >= len(a) || a[i] == nil {
		return polynomial.NewRationalZero()
	}
	return a[i]
}

func mxLC(a mxPoly) *polynomial.RationalFunc { return mxAt(a, mxDeg(a)) }

func mxConst(c *polynomial.RationalFunc) mxPoly {
	if mxRFZero(c) {
		return nil
	}
	return mxPoly{c}
}

func mxOne() mxPoly { return mxPoly{polynomial.NewRationalOne()} }

func mxRatConst(v int64) *polynomial.RationalFunc {
	return polynomial.NewRationalConst(big.NewRat(v, 1))
}

// mxMonomial returns c·v^k.
func mxMonomial(c *polynomial.RationalFunc, k int) mxPoly {
	if mxRFZero(c) || k < 0 {
		return nil
	}
	out := make(mxPoly, k+1)
	for i := range out {
		out[i] = polynomial.NewRationalZero()
	}
	out[k] = c
	return out
}

func mxAdd(a, b mxPoly) mxPoly {
	n := max(len(a), len(b))
	out := make(mxPoly, n)
	for i := 0; i < n; i++ {
		out[i] = mxAt(a, i).Add(mxAt(b, i))
	}
	return mxDense(out)
}

func mxNeg(a mxPoly) mxPoly {
	out := make(mxPoly, len(a))
	for i := range a {
		out[i] = mxAt(a, i).Neg()
	}
	return mxDense(out)
}

func mxSub(a, b mxPoly) mxPoly { return mxAdd(a, mxNeg(b)) }

func mxScale(a mxPoly, c *polynomial.RationalFunc) mxPoly {
	if mxRFZero(c) {
		return nil
	}
	out := make(mxPoly, len(a))
	for i := range a {
		out[i] = mxAt(a, i).Mul(c)
	}
	return mxDense(out)
}

func mxMul(a, b mxPoly) mxPoly {
	da, db := mxDeg(a), mxDeg(b)
	if da < 0 || db < 0 {
		return nil
	}
	out := make(mxPoly, da+db+1)
	for i := range out {
		out[i] = polynomial.NewRationalZero()
	}
	for i := 0; i <= da; i++ {
		ai := mxAt(a, i)
		if ai.IsZero() {
			continue
		}
		for j := 0; j <= db; j++ {
			bj := mxAt(b, j)
			if bj.IsZero() {
				continue
			}
			out[i+j] = out[i+j].Add(ai.Mul(bj))
		}
	}
	return mxDense(out)
}

// mxDivMod returns (q, r) with a = q·b + r and deg r < deg b.
func mxDivMod(a, b mxPoly) (mxPoly, mxPoly, error) {
	db := mxDeg(b)
	if db < 0 {
		return nil, nil, fmt.Errorf("mixed divisor: polynomial division by zero")
	}
	inv := mxAt(b, db).Inv()
	rem := mxDense(a)
	if mxDeg(rem) < db {
		return nil, rem, nil
	}
	quo := make(mxPoly, mxDeg(rem)-db+1)
	for i := range quo {
		quo[i] = polynomial.NewRationalZero()
	}
	for dr := mxDeg(rem); dr >= db; dr-- {
		if rem[dr].IsZero() {
			continue
		}
		coef := rem[dr].Mul(inv)
		quo[dr-db] = coef
		for i := 0; i < db; i++ {
			bi := mxAt(b, i)
			if bi.IsZero() {
				continue
			}
			rem[dr-db+i] = rem[dr-db+i].Sub(coef.Mul(bi))
		}
		rem[dr] = polynomial.NewRationalZero()
	}
	return mxDense(quo), mxDense(rem), nil
}

// mxMod returns a mod m; a nil or constant m reduces everything to zero (k[v]/(1) = 0).
func mxMod(a, m mxPoly) mxPoly {
	if mxDeg(m) < 1 {
		return nil
	}
	_, r, _ := mxDivMod(a, m)
	return r
}

// mxExactDiv returns a/b when b divides a.
func mxExactDiv(a, b mxPoly) (mxPoly, bool) {
	q, r, err := mxDivMod(a, b)
	if err != nil || !mxIsZero(r) {
		return nil, false
	}
	return q, true
}

func mxMonic(a mxPoly) mxPoly {
	if mxIsZero(a) {
		return nil
	}
	return mxScale(a, mxLC(a).Inv())
}

// mxGCD returns the monic gcd (zero for gcd(0, 0)).
func mxGCD(a, b mxPoly) mxPoly {
	a, b = mxDense(a), mxDense(b)
	for !mxIsZero(b) {
		_, r, _ := mxDivMod(a, b)
		a, b = b, r
	}
	return mxMonic(a)
}

func mxCoprime(a, b mxPoly) bool { return mxDeg(mxGCD(a, b)) == 0 }

// mxInvMod returns a^{-1} mod m by the extended Euclidean algorithm; ok=false when gcd(a, m)
// is not 1. Requires deg m >= 1.
func mxInvMod(a, m mxPoly) (mxPoly, bool) {
	if mxDeg(m) < 1 {
		return nil, false
	}
	r0, r1 := mxDense(m), mxMod(a, m)
	s0, s1 := mxPoly(nil), mxOne()
	for mxDeg(r1) > 0 {
		q, r, _ := mxDivMod(r0, r1)
		r0, r1 = r1, r
		s0, s1 = s1, mxSub(s0, mxMul(q, s1))
	}
	if mxIsZero(r1) {
		return nil, false
	}
	return mxMod(mxScale(s1, mxAt(r1, 0).Inv()), m), true
}

func mxPow(a mxPoly, e int) mxPoly {
	out := mxOne()
	for i := 0; i < e; i++ {
		out = mxMul(out, a)
	}
	return out
}

func mxDerivative(a mxPoly) mxPoly {
	if mxDeg(a) < 1 {
		return nil
	}
	out := make(mxPoly, mxDeg(a))
	for i := 1; i <= mxDeg(a); i++ {
		out[i-1] = mxAt(a, i).Mul(mxRatConst(int64(i)))
	}
	return mxDense(out)
}

func mxEqual(a, b mxPoly) bool { return mxIsZero(mxSub(a, b)) }

// mxReverse returns v^d·a(1/v); requires d >= deg a.
func mxReverse(a mxPoly, d int) mxPoly {
	out := make(mxPoly, d+1)
	for i := 0; i <= d; i++ {
		out[i] = mxAt(a, d-i)
	}
	return mxDense(out)
}

// mxMultiplicity returns the largest j with p^j | a, for a != 0 and deg p >= 1. For a squarefree
// p this is the minimum over the irreducible factors P' of p of v_{P'}(a): p^j | a iff every
// P'^j | a.
func mxMultiplicity(p, a mxPoly) int {
	if mxIsZero(a) || mxDeg(p) < 1 {
		return 0
	}
	count := 0
	for {
		q, ok := mxExactDiv(a, p)
		if !ok {
			return count
		}
		a = q
		count++
	}
}

// mxSquarefreeDecomposition returns (lc, s) with a = lc·Π_j s[j]^(j+1), each s[j] monic and
// squarefree, the s[j] pairwise coprime (Yun's algorithm; characteristic zero).
func mxSquarefreeDecomposition(a mxPoly) (*polynomial.RationalFunc, []mxPoly) {
	if mxDeg(a) < 1 {
		return mxLC(a), nil
	}
	lc := mxLC(a)
	f := mxMonic(a)
	fp := mxDerivative(f)
	b := mxGCD(f, fp)
	c, _ := mxExactDiv(f, b)
	w, _ := mxExactDiv(fp, b)
	d := mxSub(w, mxDerivative(c))
	var out []mxPoly
	for mxDeg(c) > 0 {
		ai := mxGCD(c, d)
		c, _ = mxExactDiv(c, ai)
		dq, _ := mxExactDiv(d, ai)
		d = mxSub(dq, mxDerivative(c))
		out = append(out, ai)
	}
	for len(out) > 0 && mxDeg(out[len(out)-1]) == 0 {
		out = out[:len(out)-1]
	}
	return lc, out
}

// mxPiece is a factor of a squarefree p on which a given polynomial b has uniform multiplicity:
// every irreducible factor of piece divides b exactly mult times.
type mxPiece struct {
	piece mxPoly
	mult  int
}

// mxRefineByMultiplicity splits the squarefree p into coprime pieces on each of which b != 0
// has uniform multiplicity (a gcd-only coprime refinement; no factorization over k).
func mxRefineByMultiplicity(p, b mxPoly) []mxPiece {
	var out []mxPiece
	cur, rem := mxMonic(p), mxDense(b)
	for m := 0; mxDeg(cur) > 0; m++ {
		g := mxGCD(cur, rem)
		h, _ := mxExactDiv(cur, g)
		if mxDeg(h) > 0 {
			out = append(out, mxPiece{piece: h, mult: m})
		}
		if mxDeg(g) < 1 {
			break
		}
		cur = g
		rem, _ = mxExactDiv(rem, g)
	}
	return out
}

// mxRefineByAll refines p so that every polynomial of bs has uniform multiplicity on each piece.
// The returned multiplicities are those of bs[0]; mults[k][i] gives bs[k] on piece i.
func mxRefineByAll(p mxPoly, bs []mxPoly) ([]mxPoly, [][]int) {
	pieces := []mxPoly{mxMonic(p)}
	for _, b := range bs {
		var next []mxPoly
		for _, pc := range pieces {
			for _, r := range mxRefineByMultiplicity(pc, b) {
				next = append(next, r.piece)
			}
		}
		pieces = next
	}
	mults := make([][]int, len(bs))
	for k, b := range bs {
		mults[k] = make([]int, len(pieces))
		for i, pc := range pieces {
			mults[k][i] = mxMultiplicity(pc, b)
		}
	}
	return pieces, mults
}

// mxRFContainsVar reports whether r mentions v.
func mxRFContainsVar(r *polynomial.RationalFunc, v string) bool {
	if r == nil {
		return false
	}
	return polyMVContainsVar(r.Num, v) || polyMVContainsVar(r.Den, v)
}

// mxFromPolyOverField densifies a polynomial in v whose coefficients must not mention v.
func mxFromPolyOverField(p *polynomial.PolyOverField, v string) (mxPoly, error) {
	if p == nil || p.IsZero() {
		return nil, nil
	}
	if p.Head != nil && p.Var != v {
		return nil, fmt.Errorf("mixed divisor: polynomial in %q where %q was expected", p.Var, v)
	}
	out := make(mxPoly, max(p.Degree(), 0)+1)
	for i := range out {
		out[i] = polynomial.NewRationalZero()
	}
	if p.Const != nil {
		out[0] = out[0].Add(p.Const)
	}
	for t := p.Head; t != nil; t = t.Next {
		if t.Coeff == nil {
			continue
		}
		if t.Exp < 0 || t.Exp >= len(out) {
			return nil, fmt.Errorf("mixed divisor: malformed polynomial term exponent %d", t.Exp)
		}
		out[t.Exp] = out[t.Exp].Add(t.Coeff)
	}
	for _, c := range out {
		if mxRFContainsVar(c, v) {
			return nil, fmt.Errorf("mixed divisor: coefficient %v still mentions %q", c, v)
		}
	}
	return mxDense(out), nil
}

func mxFromPolyMV(p *polynomial.PolyMV, v string) (mxPoly, error) {
	if p == nil || p.IsZero() {
		return nil, nil
	}
	pof, err := polynomial.PolyMVToPolyOverFieldSafe(p, v)
	if err != nil {
		return nil, fmt.Errorf("mixed divisor: converting to a polynomial in %q: %w", v, err)
	}
	return mxFromPolyOverField(pof, v)
}

// mxFromRF splits r ∈ k(v) into num/den with den monic in v.
func mxFromRF(r *polynomial.RationalFunc, v string) (mxPoly, mxPoly, error) {
	if mxRFZero(r) {
		return nil, mxOne(), nil
	}
	num, err := mxFromPolyMV(r.Num, v)
	if err != nil {
		return nil, nil, err
	}
	den, err := mxFromPolyMV(r.Den, v)
	if err != nil {
		return nil, nil, err
	}
	if mxIsZero(den) {
		return nil, nil, fmt.Errorf("mixed divisor: zero denominator")
	}
	lcInv := mxLC(den).Inv()
	return mxScale(num, lcInv), mxScale(den, lcInv), nil
}

// mxPolyFromRF converts r, which must be a polynomial in v, into an mxPoly.
func mxPolyFromRF(r *polynomial.RationalFunc, v string) (mxPoly, error) {
	num, den, err := mxFromRF(r, v)
	if err != nil {
		return nil, err
	}
	if mxDeg(den) != 0 {
		return nil, fmt.Errorf("mixed divisor: %v is not a polynomial in %q", r, v)
	}
	return num, nil
}

func mxVarRF(v string) *polynomial.RationalFunc {
	return polynomial.NewRationalFunc(polynomial.NewPolyVar(v), polynomial.NewPolyConst(big.NewRat(1, 1)))
}

// mxToRF returns Σ a_i v^i as a RationalFunc.
func mxToRF(a mxPoly, v string) *polynomial.RationalFunc {
	out := polynomial.NewRationalZero()
	x := mxVarRF(v)
	for i := mxDeg(a); i >= 0; i-- {
		out = out.Mul(x).Add(mxAt(a, i))
	}
	return out
}

// mxFrac is an element num/den of k(v), reduced, with den monic.
type mxFrac struct{ num, den mxPoly }

func mxFracOf(num, den mxPoly) (mxFrac, error) {
	if mxIsZero(den) {
		return mxFrac{}, fmt.Errorf("mixed divisor: fraction with zero denominator")
	}
	if mxIsZero(num) {
		return mxFrac{den: mxOne()}, nil
	}
	g := mxGCD(num, den)
	n, _ := mxExactDiv(num, g)
	d, _ := mxExactDiv(den, g)
	lcInv := mxLC(d).Inv()
	return mxFrac{num: mxScale(n, lcInv), den: mxScale(d, lcInv)}, nil
}

func (a mxFrac) isZero() bool { return mxIsZero(a.num) }

// mxNullspace returns a basis of {v ∈ k^ncols : rows·v = 0} by Gauss-Jordan elimination.
func mxNullspace(rows [][]*polynomial.RationalFunc, ncols int) [][]*polynomial.RationalFunc {
	mat := make([][]*polynomial.RationalFunc, 0, len(rows))
	for _, r := range rows {
		row := make([]*polynomial.RationalFunc, ncols)
		nonzero := false
		for j := 0; j < ncols; j++ {
			if j < len(r) && !mxRFZero(r[j]) {
				row[j] = r[j]
				nonzero = true
			} else {
				row[j] = polynomial.NewRationalZero()
			}
		}
		if nonzero {
			mat = append(mat, row)
		}
	}
	var pivots []int
	rank := 0
	for col := 0; col < ncols && rank < len(mat); col++ {
		piv := -1
		for r := rank; r < len(mat); r++ {
			if !mat[r][col].IsZero() {
				piv = r
				break
			}
		}
		if piv < 0 {
			continue
		}
		mat[rank], mat[piv] = mat[piv], mat[rank]
		inv := mat[rank][col].Inv()
		for j := col; j < ncols; j++ {
			mat[rank][j] = mat[rank][j].Mul(inv)
		}
		for r := 0; r < len(mat); r++ {
			if r == rank || mat[r][col].IsZero() {
				continue
			}
			f := mat[r][col]
			for j := col; j < ncols; j++ {
				if !mat[rank][j].IsZero() {
					mat[r][j] = mat[r][j].Sub(f.Mul(mat[rank][j]))
				}
			}
		}
		pivots = append(pivots, col)
		rank++
	}
	isPivot := make(map[int]int, len(pivots))
	for r, c := range pivots {
		isPivot[c] = r
	}
	var basis [][]*polynomial.RationalFunc
	for free := 0; free < ncols; free++ {
		if _, ok := isPivot[free]; ok {
			continue
		}
		v := make([]*polynomial.RationalFunc, ncols)
		for j := range v {
			v[j] = polynomial.NewRationalZero()
		}
		v[free] = polynomial.NewRationalOne()
		for r, c := range pivots {
			v[c] = mat[r][free].Neg()
		}
		basis = append(basis, v)
	}
	return basis
}

// mxYPoly is a polynomial in y (index = power of y) with mxPoly coefficients.
type mxYPoly []mxPoly

func mxYDeg(a mxYPoly) int {
	for i := len(a) - 1; i >= 0; i-- {
		if !mxIsZero(a[i]) {
			return i
		}
	}
	return -1
}

func mxYAt(a mxYPoly, i int) mxPoly {
	if i < 0 || i >= len(a) {
		return nil
	}
	return a[i]
}

// mxYReduce folds y^n = g (n >= 1) and reduces every coefficient modulo M (M of degree < 1
// means no coefficient reduction). The result has exactly n entries.
func mxYReduce(a mxYPoly, n int, g, M mxPoly) mxYPoly {
	work := make(mxYPoly, max(len(a), n))
	copy(work, a)
	for k := len(work) - 1; k >= n; k-- {
		if mxIsZero(work[k]) {
			continue
		}
		work[k-n] = mxAdd(work[k-n], mxMul(work[k], g))
		work[k] = nil
	}
	out := make(mxYPoly, n)
	for i := 0; i < n; i++ {
		if mxDeg(M) >= 1 {
			out[i] = mxMod(work[i], M)
		} else {
			out[i] = mxDense(work[i])
		}
	}
	return out
}

func mxYMulMod(a, b mxYPoly, n int, g, M mxPoly) mxYPoly {
	da, db := mxYDeg(a), mxYDeg(b)
	if da < 0 || db < 0 {
		return make(mxYPoly, n)
	}
	prod := make(mxYPoly, da+db+1)
	for i := 0; i <= da; i++ {
		if mxIsZero(a[i]) {
			continue
		}
		for j := 0; j <= db; j++ {
			if mxIsZero(b[j]) {
				continue
			}
			t := mxMul(a[i], b[j])
			if mxDeg(M) >= 1 {
				t = mxMod(t, M)
			}
			prod[i+j] = mxAdd(prod[i+j], t)
		}
	}
	return mxYReduce(prod, n, g, M)
}

// mxYMulPlain multiplies a and b in (k[v]/(M))[y] without any reduction in y.
func mxYMulPlain(a, b mxYPoly, M mxPoly) mxYPoly {
	da, db := mxYDeg(a), mxYDeg(b)
	if da < 0 || db < 0 {
		return mxYPoly{}
	}
	prod := make(mxYPoly, da+db+1)
	for i := 0; i <= da; i++ {
		for j := 0; j <= db; j++ {
			prod[i+j] = mxMod(mxAdd(prod[i+j], mxMul(a[i], b[j])), M)
		}
	}
	return prod
}

func mxYPowMod(a mxYPoly, e, n int, g, M mxPoly) mxYPoly {
	out := make(mxYPoly, n)
	out[0] = mxOne()
	for i := 0; i < e; i++ {
		out = mxYMulMod(out, a, n, g, M)
	}
	return out
}

// mxYDivMonic divides a by the monic (in y) b over k[v]/(M), with coefficients reduced mod M.
func mxYDivMonic(a, b mxYPoly, M mxPoly) (mxYPoly, mxYPoly, error) {
	db := mxYDeg(b)
	if db < 0 || !mxIsZero(mxMod(mxSub(b[db], mxOne()), M)) {
		return nil, nil, fmt.Errorf("mixed divisor: divisor is not monic in y")
	}
	rem := make(mxYPoly, len(a))
	for i := range a {
		rem[i] = mxMod(a[i], M)
	}
	da := mxYDeg(rem)
	if da < db {
		return mxYPoly{}, rem, nil
	}
	quo := make(mxYPoly, da-db+1)
	for k := da; k >= db; k-- {
		coef := mxMod(rem[k], M)
		if mxIsZero(coef) {
			continue
		}
		quo[k-db] = coef
		for i := 0; i <= db; i++ {
			rem[k-db+i] = mxMod(mxSub(rem[k-db+i], mxMul(coef, b[i])), M)
		}
	}
	return quo, rem, nil
}

func mxYReduceCoeffs(a mxYPoly, M mxPoly) mxYPoly {
	out := make(mxYPoly, len(a))
	for i := range a {
		out[i] = mxMod(a[i], M)
	}
	return out
}

// mxRFRat returns the rational value of a constant RationalFunc.
func mxRFRat(r *polynomial.RationalFunc) (*big.Rat, bool) {
	if mxRFZero(r) {
		return new(big.Rat), true
	}
	if r.Num == nil || r.Den == nil || !r.Num.IsConstant() || !r.Den.IsConstant() {
		return nil, false
	}
	num, den := r.Num.Const, r.Den.Const
	if num == nil {
		num = new(big.Rat)
	}
	if den == nil || den.Sign() == 0 {
		return nil, false
	}
	return new(big.Rat).Quo(num, den), true
}
