// algebraic/mixed_divisor_poly.go
//
// Exact dense arithmetic for the mixed-case divisor machinery (mixed_divisor_*.go).
//
// The setting is Bronstein's mixed case (Bronstein 1990, §1, pp.128-130): K = k(θ, y) with θ
// transcendental over k and y algebraic over k(θ). Here k = Q(params) — x is only a
// coefficient, the derivation plays no role — or k = E(params) for a number field E = Q[z]/(P)
// (mixed_divisor_field.go: the methods take the field as their receiver, and a nil *mxField is
// Q(params)). Every object below lives over the field k:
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

func (F *mxField) scale(a mxPoly, c *polynomial.RationalFunc) mxPoly {
	if mxRFZero(c) {
		return nil
	}
	out := make(mxPoly, len(a))
	for i := range a {
		out[i] = F.cmul(mxAt(a, i), c)
	}
	return mxDense(out)
}

func (F *mxField) mul(a, b mxPoly) mxPoly {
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
			out[i+j] = out[i+j].Add(F.cmul(ai, bj))
		}
	}
	return mxDense(out)
}

// divMod returns (q, r) with a = q·b + r and deg r < deg b.
func (F *mxField) divMod(a, b mxPoly) (mxPoly, mxPoly, error) {
	db := mxDeg(b)
	if db < 0 {
		return nil, nil, fmt.Errorf("mixed divisor: polynomial division by zero")
	}
	inv := F.cinv(mxAt(b, db))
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
		coef := F.cmul(rem[dr], inv)
		quo[dr-db] = coef
		for i := 0; i < db; i++ {
			bi := mxAt(b, i)
			if bi.IsZero() {
				continue
			}
			rem[dr-db+i] = rem[dr-db+i].Sub(F.cmul(coef, bi))
		}
		rem[dr] = polynomial.NewRationalZero()
	}
	return mxDense(quo), mxDense(rem), nil
}

// mod returns a mod m; a nil or constant m reduces everything to zero (k[v]/(1) = 0).
func (F *mxField) mod(a, m mxPoly) mxPoly {
	if mxDeg(m) < 1 {
		return nil
	}
	_, r, _ := F.divMod(a, m)
	return r
}

// exactDiv returns a/b when b divides a.
func (F *mxField) exactDiv(a, b mxPoly) (mxPoly, bool) {
	q, r, err := F.divMod(a, b)
	if err != nil || !mxIsZero(r) {
		return nil, false
	}
	return q, true
}

func (F *mxField) monic(a mxPoly) mxPoly {
	if mxIsZero(a) {
		return nil
	}
	return F.scale(a, F.cinv(mxLC(a)))
}

// gcd returns the monic gcd (zero for gcd(0, 0)).
func (F *mxField) gcd(a, b mxPoly) mxPoly {
	a, b = mxDense(a), mxDense(b)
	for !mxIsZero(b) {
		_, r, _ := F.divMod(a, b)
		a, b = b, r
	}
	return F.monic(a)
}

func (F *mxField) coprime(a, b mxPoly) bool { return mxDeg(F.gcd(a, b)) == 0 }

// invMod returns a^{-1} mod m by the extended Euclidean algorithm; ok=false when gcd(a, m)
// is not 1. Requires deg m >= 1.
func (F *mxField) invMod(a, m mxPoly) (mxPoly, bool) {
	if mxDeg(m) < 1 {
		return nil, false
	}
	r0, r1 := mxDense(m), F.mod(a, m)
	s0, s1 := mxPoly(nil), mxOne()
	for mxDeg(r1) > 0 {
		q, r, _ := F.divMod(r0, r1)
		r0, r1 = r1, r
		s0, s1 = s1, mxSub(s0, F.mul(q, s1))
	}
	if mxIsZero(r1) {
		return nil, false
	}
	return F.mod(F.scale(s1, F.cinv(mxAt(r1, 0))), m), true
}

func (F *mxField) pow(a mxPoly, e int) mxPoly {
	out := mxOne()
	for i := 0; i < e; i++ {
		out = F.mul(out, a)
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

// multiplicity returns the largest j with p^j | a, for a != 0 and deg p >= 1. For a squarefree
// p this is the minimum over the irreducible factors P' of p of v_{P'}(a): p^j | a iff every
// P'^j | a.
func (F *mxField) multiplicity(p, a mxPoly) int {
	if mxIsZero(a) || mxDeg(p) < 1 {
		return 0
	}
	count := 0
	for {
		q, ok := F.exactDiv(a, p)
		if !ok {
			return count
		}
		a = q
		count++
	}
}

// squarefreeDecomposition returns (lc, s) with a = lc·Π_j s[j]^(j+1), each s[j] monic and
// squarefree, the s[j] pairwise coprime (Yun's algorithm; characteristic zero).
func (F *mxField) squarefreeDecomposition(a mxPoly) (*polynomial.RationalFunc, []mxPoly) {
	if mxDeg(a) < 1 {
		return mxLC(a), nil
	}
	lc := mxLC(a)
	f := F.monic(a)
	fp := mxDerivative(f)
	b := F.gcd(f, fp)
	c, _ := F.exactDiv(f, b)
	w, _ := F.exactDiv(fp, b)
	d := mxSub(w, mxDerivative(c))
	var out []mxPoly
	for mxDeg(c) > 0 {
		ai := F.gcd(c, d)
		c, _ = F.exactDiv(c, ai)
		dq, _ := F.exactDiv(d, ai)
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

// refineByMultiplicity splits the squarefree p into coprime pieces on each of which b != 0
// has uniform multiplicity (a gcd-only coprime refinement; no factorization over k).
func (F *mxField) refineByMultiplicity(p, b mxPoly) []mxPiece {
	var out []mxPiece
	cur, rem := F.monic(p), mxDense(b)
	for m := 0; mxDeg(cur) > 0; m++ {
		g := F.gcd(cur, rem)
		h, _ := F.exactDiv(cur, g)
		if mxDeg(h) > 0 {
			out = append(out, mxPiece{piece: h, mult: m})
		}
		if mxDeg(g) < 1 {
			break
		}
		cur = g
		rem, _ = F.exactDiv(rem, g)
	}
	return out
}

// refineByAll refines p so that every polynomial of bs has uniform multiplicity on each piece.
// The returned multiplicities are those of bs[0]; mults[k][i] gives bs[k] on piece i.
func (F *mxField) refineByAll(p mxPoly, bs []mxPoly) ([]mxPoly, [][]int) {
	pieces := []mxPoly{F.monic(p)}
	for _, b := range bs {
		var next []mxPoly
		for _, pc := range pieces {
			for _, r := range F.refineByMultiplicity(pc, b) {
				next = append(next, r.piece)
			}
		}
		pieces = next
	}
	mults := make([][]int, len(bs))
	for k, b := range bs {
		mults[k] = make([]int, len(pieces))
		for i, pc := range pieces {
			mults[k][i] = F.multiplicity(pc, b)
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

// fromRF splits r ∈ k(v) into num/den with den monic in v.
func (F *mxField) fromRF(r *polynomial.RationalFunc, v string) (mxPoly, mxPoly, error) {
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
	num, den = F.canonPoly(num), F.canonPoly(den)
	if mxIsZero(den) {
		return nil, nil, fmt.Errorf("mixed divisor: zero denominator")
	}
	lcInv := F.cinv(mxLC(den))
	return F.scale(num, lcInv), F.scale(den, lcInv), nil
}

// polyFromRF converts r, which must be a polynomial in v, into an mxPoly.
func (F *mxField) polyFromRF(r *polynomial.RationalFunc, v string) (mxPoly, error) {
	num, den, err := F.fromRF(r, v)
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

func (F *mxField) fracOf(num, den mxPoly) (mxFrac, error) {
	if mxIsZero(den) {
		return mxFrac{}, fmt.Errorf("mixed divisor: fraction with zero denominator")
	}
	if mxIsZero(num) {
		return mxFrac{den: mxOne()}, nil
	}
	g := F.gcd(num, den)
	n, _ := F.exactDiv(num, g)
	d, _ := F.exactDiv(den, g)
	lcInv := F.cinv(mxLC(d))
	return mxFrac{num: F.scale(n, lcInv), den: F.scale(d, lcInv)}, nil
}

func (a mxFrac) isZero() bool { return mxIsZero(a.num) }

// nullspace returns a basis of {v ∈ k^ncols : rows·v = 0} by Gauss-Jordan elimination.
func (F *mxField) nullspace(rows [][]*polynomial.RationalFunc, ncols int) [][]*polynomial.RationalFunc {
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
		inv := F.cinv(mat[rank][col])
		for j := col; j < ncols; j++ {
			mat[rank][j] = F.cmul(mat[rank][j], inv)
		}
		for r := 0; r < len(mat); r++ {
			if r == rank || mat[r][col].IsZero() {
				continue
			}
			f := mat[r][col]
			for j := col; j < ncols; j++ {
				if !mat[rank][j].IsZero() {
					mat[r][j] = mat[r][j].Sub(F.cmul(f, mat[rank][j]))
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

// yReduce folds y^n = g (n >= 1) and reduces every coefficient modulo M (M of degree < 1
// means no coefficient reduction). The result has exactly n entries.
func (F *mxField) yReduce(a mxYPoly, n int, g, M mxPoly) mxYPoly {
	work := make(mxYPoly, max(len(a), n))
	copy(work, a)
	for k := len(work) - 1; k >= n; k-- {
		if mxIsZero(work[k]) {
			continue
		}
		work[k-n] = mxAdd(work[k-n], F.mul(work[k], g))
		work[k] = nil
	}
	out := make(mxYPoly, n)
	for i := 0; i < n; i++ {
		if mxDeg(M) >= 1 {
			out[i] = F.mod(work[i], M)
		} else {
			out[i] = mxDense(work[i])
		}
	}
	return out
}

func (F *mxField) yMulMod(a, b mxYPoly, n int, g, M mxPoly) mxYPoly {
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
			t := F.mul(a[i], b[j])
			if mxDeg(M) >= 1 {
				t = F.mod(t, M)
			}
			prod[i+j] = mxAdd(prod[i+j], t)
		}
	}
	return F.yReduce(prod, n, g, M)
}

// yMulPlain multiplies a and b in (k[v]/(M))[y] without any reduction in y.
func (F *mxField) yMulPlain(a, b mxYPoly, M mxPoly) mxYPoly {
	da, db := mxYDeg(a), mxYDeg(b)
	if da < 0 || db < 0 {
		return mxYPoly{}
	}
	prod := make(mxYPoly, da+db+1)
	for i := 0; i <= da; i++ {
		for j := 0; j <= db; j++ {
			prod[i+j] = F.mod(mxAdd(prod[i+j], F.mul(a[i], b[j])), M)
		}
	}
	return prod
}

func (F *mxField) yPowMod(a mxYPoly, e, n int, g, M mxPoly) mxYPoly {
	out := make(mxYPoly, n)
	out[0] = mxOne()
	for i := 0; i < e; i++ {
		out = F.yMulMod(out, a, n, g, M)
	}
	return out
}

// yDivMonic divides a by the monic (in y) b over k[v]/(M), with coefficients reduced mod M.
func (F *mxField) yDivMonic(a, b mxYPoly, M mxPoly) (mxYPoly, mxYPoly, error) {
	db := mxYDeg(b)
	if db < 0 || !mxIsZero(F.mod(mxSub(b[db], mxOne()), M)) {
		return nil, nil, fmt.Errorf("mixed divisor: divisor is not monic in y")
	}
	rem := make(mxYPoly, len(a))
	for i := range a {
		rem[i] = F.mod(a[i], M)
	}
	da := mxYDeg(rem)
	if da < db {
		return mxYPoly{}, rem, nil
	}
	quo := make(mxYPoly, da-db+1)
	for k := da; k >= db; k-- {
		coef := F.mod(rem[k], M)
		if mxIsZero(coef) {
			continue
		}
		quo[k-db] = coef
		for i := 0; i <= db; i++ {
			rem[k-db+i] = F.mod(mxSub(rem[k-db+i], F.mul(coef, b[i])), M)
		}
	}
	return quo, rem, nil
}

func (F *mxField) yReduceCoeffs(a mxYPoly, M mxPoly) mxYPoly {
	out := make(mxYPoly, len(a))
	for i := range a {
		out[i] = F.mod(a[i], M)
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
