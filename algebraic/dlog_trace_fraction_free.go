// algebraic/dlog_trace_fraction_free.go
//
// Fraction-free exact trace  Tr_{K/Q}( c(z) · D(v)/v )  for the RootSum derivative gate
// (Ferratica-32hws).
//
// The gate (log_part_verify.go) differentiates every term  Σ_{P(z)=0} c(z)·log v(x,y,z)  and
// compares the sum with the reduced integrand, so each term needs that trace as an element of
// Q(x)[y]/(F). This file computes it with ring operations in R = Q[x][z]/(P) only: no pivot is
// ever inverted in K(x), and the inversion and the final cancellation run on dense polynomials
// over Q (the hz* toolkit of riemann_roch_hess_local.go, with a budgeted plain Euclid of its own,
// ffMonicGCD) instead of polynomial.PolyMVGCD. Only the reduction of the inputs modulo P, which the
// tower route performs identically, and the last conversion of a fraction to a RationalFunc still
// touch the repo's multivariate rational-function code, and both act on small inputs.
package algebraic

import (
	"fmt"
	"math/big"
	"sync/atomic"

	"ferratica/polynomial"
)

// dlogFractionFreeStats counts how often the fraction-free route answered and how often it
// declined, so a test can prove WHICH route ran without timing anything. A decline of any kind
// (unsupported shape or a failed internal identity) is counted once, at the single wrapper.
var dlogFractionFreeStats struct {
	used     atomic.Int64
	declined atomic.Int64
}

// dlogFractionFreeSnapshot returns the (used, declined) counters. Tests take a snapshot before
// and after a computation and compare the difference.
func dlogFractionFreeSnapshot() (used, declined int64) {
	return dlogFractionFreeStats.used.Load(), dlogFractionFreeStats.declined.Load()
}

// ---------------------------------------------------------------------------------------
// The commutative ring R = Q[x][z]/(p), p monic of degree d. No division anywhere.
// ---------------------------------------------------------------------------------------

// ffElem is an element of R in the power basis 1, z, ..., z^(d-1): index = power of z, entry =
// coordinate polynomial in x (an hzPoly whose variable is x). Every ring operation returns a
// fresh value with each coordinate hzTrim'd, so a zero coordinate is exactly the empty slice and
// an ffElem is never mutated after it is built.
type ffElem []hzPoly

// ffRing is R = Q[x][z]/(p) with p(z) = z^d + Σ_{i<d} p[i] z^i monic. P itself need not be monic;
// it is scaled to monic first, which changes neither its roots nor the quotient ring.
type ffRing struct {
	d int
	p []*big.Rat // p[i] is the coefficient of z^i, so z^d = -Σ p[i] z^i in R
}

func (r *ffRing) zero() ffElem { return make(ffElem, r.d) }

func (r *ffRing) one() ffElem {
	e := r.zero()
	e[0] = hzInt(1)
	return e
}

// fromRationalVector is the element whose z^i coordinate is the rational constant c[i]; it is how
// c(z), reduced modulo p over Q, enters the ring.
func (r *ffRing) fromRationalVector(c hzPoly) ffElem {
	e := r.zero()
	for i := 0; i < r.d && i < len(c); i++ {
		e[i] = hzConst(c[i])
	}
	return e
}

func (r *ffRing) add(a, b ffElem) ffElem {
	out := make(ffElem, r.d)
	for i := range out {
		out[i] = hzAdd(a[i], b[i])
	}
	return out
}

func (r *ffRing) sub(a, b ffElem) ffElem {
	out := make(ffElem, r.d)
	for i := range out {
		out[i] = hzSub(a[i], b[i])
	}
	return out
}

// scaleX multiplies every coordinate by a polynomial s in x.
func (r *ffRing) scaleX(a ffElem, s hzPoly) ffElem {
	out := make(ffElem, r.d)
	for i := range out {
		out[i] = hzMul(a[i], s)
	}
	return out
}

// mulZ is multiplication by z: a shift up, with the overflow z^d folded back through p.
func (r *ffRing) mulZ(a ffElem) ffElem {
	out := make(ffElem, r.d)
	top := a[r.d-1]
	for i := 0; i < r.d; i++ {
		var lower hzPoly
		if i > 0 {
			lower = a[i-1]
		}
		out[i] = hzSub(lower, hzScale(top, r.p[i]))
	}
	return out
}

// mul is the schoolbook product: a convolution to length 2d-1, then the coefficients of z^k for
// k = 2d-2 down to d are folded into the lower ones with z^d = -Σ p[i] z^i.
func (r *ffRing) mul(a, b ffElem) ffElem {
	d := r.d
	prod := make([]hzPoly, 2*d-1)
	for i := 0; i < d; i++ {
		if len(a[i]) == 0 {
			continue
		}
		for j := 0; j < d; j++ {
			if len(b[j]) == 0 {
				continue
			}
			prod[i+j] = hzAdd(prod[i+j], hzMul(a[i], b[j]))
		}
	}
	for k := 2*d - 2; k >= d; k-- {
		c := prod[k]
		if len(c) == 0 {
			continue
		}
		for i := 0; i < d; i++ {
			if r.p[i].Sign() == 0 {
				continue
			}
			prod[k-d+i] = hzSub(prod[k-d+i], hzScale(c, r.p[i]))
		}
		prod[k] = nil
	}
	out := make(ffElem, d)
	copy(out, prod[:d])
	return out
}

func (r *ffRing) isZero(a ffElem) bool {
	for _, c := range a {
		if len(c) != 0 {
			return false
		}
	}
	return true
}

func (r *ffRing) equal(a, b ffElem) bool {
	for i := range a {
		if !hzEq(a[i], b[i]) {
			return false
		}
	}
	return true
}

// ffMinor deletes one row and one column of a square matrix.
func ffMinor[T any](m [][]T, row, col int) [][]T {
	out := make([][]T, 0, len(m)-1)
	for i := range m {
		if i == row {
			continue
		}
		line := make([]T, 0, len(m[i])-1)
		for j := range m[i] {
			if j != col {
				line = append(line, m[i][j])
			}
		}
		out = append(out, line)
	}
	return out
}

// det is the determinant over R by Laplace expansion along row 0. It uses ring operations only,
// which is what Lang's Prop. 4.16 requires of a commutative ring, and the matrices here are at
// most 4x4 (3x3 minors), so the n! cost is irrelevant.
func (r *ffRing) det(m [][]ffElem) ffElem {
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

// multiplicationMatrix is the n x n matrix over R of multiplication by vHat = Σ vHat[k] y^k on the
// basis 1, y, ..., y^(n-1) of R[y]/(F): column j holds the coordinates of vHat·y^j mod F. F is
// monic with coefficients f[i] in Q[x]; the next column is the current one times y,
//
//	next[i] = cur[i-1] - f[i]·cur[n-1]   (next[0] = -f[0]·cur[n-1]),
//
// the same recurrence hessNormNumerator runs over Q[x], here with R-valued coordinates.
func (r *ffRing) multiplicationMatrix(vHat []ffElem, f []hzPoly) [][]ffElem {
	n := len(vHat)
	m := make([][]ffElem, n)
	for i := range m {
		m[i] = make([]ffElem, n)
	}
	cur := vHat
	for j := 0; j < n; j++ {
		for i := 0; i < n; i++ {
			m[i][j] = cur[i]
		}
		top := cur[n-1]
		next := make([]ffElem, n)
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

// yMulMod multiplies two polynomials in y with coefficients in R and reduces the product modulo
// the monic F = y^n + Σ_{i<n} f[i] y^i (f has n+1 entries, f[n] = 1): the coefficient c of y^k
// for k = 2n-2 down to n is folded into y^(k-n+i) with y^n = -Σ f[i] y^i.
func (r *ffRing) yMulMod(a, b []ffElem, f []hzPoly) []ffElem {
	n := len(f) - 1
	prod := make([]ffElem, 2*n-1)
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
//
//	U[i] = (-1)^i · det(m with row 0 and column i deleted),
//
// and Δ = Σ_i m[0][i]·U[i], the expansion of det m along row 0. By Lang, Algebra (GTM 211), Ch.
// XIII §4, Prop. 4.16 (printed p.518), for an n x n matrix A over a COMMUTATIVE RING, A·Ã = Ã·A =
// det(A)·I with Ã_ij = (-1)^(i+j)·det(A_ji); its column 0 is U, so m·U = Δ·e_0. No division
// occurs: this is the inverse of m up to the determinant.
func (r *ffRing) firstAdjugateColumn(m [][]ffElem) (u []ffElem, delta ffElem) {
	u = make([]ffElem, len(m))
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

// adjugateColumnHolds checks m·U = Δ·e_0 exactly: row 0 of m·U is Δ by construction, and every
// other row must vanish. A failure means the cofactor code (not the mathematics) is wrong.
func (r *ffRing) adjugateColumnHolds(m [][]ffElem, u []ffElem, delta ffElem) bool {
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
// Reading Q(x)(z)[y] elements into R-coordinates
// ---------------------------------------------------------------------------------------

// ffYCoeff is one y-coefficient N(x,z)/D(x) of a function-field element after reduction modulo P:
// num is N in the power basis of R and den the z-free denominator D, a nonzero polynomial in x.
type ffYCoeff struct {
	num     ffElem
	den     hzPoly
	present bool
}

// ffReadYPoly reads p (y-degree < n, each coefficient N(x,z)/D(x) with D free of z and N of
// z-degree below d, rational numbers and the variables x and z only) into R-coordinates. A
// non-empty reason string is a decline: any other variable, a symbolic parameter, an algebraic
// constant, a z left in a denominator, or an unreduced z-degree.
func ffReadYPoly(p *polynomial.PolyOverField, n int, xVar, yVar, zVar string, d int) ([]ffYCoeff, string) {
	out := make([]ffYCoeff, n)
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
		den := hzInt(1)
		if rf.Den != nil {
			dc, ok := polyMVConstCoeffsInVar(rf.Den, xVar)
			if !ok {
				return fmt.Sprintf("the y^%d denominator is not a rational polynomial in %s", exp, xVar)
			}
			den = hzTrim(hzPoly(dc))
			if len(den) == 0 {
				return fmt.Sprintf("the y^%d denominator is zero", exp)
			}
		}
		parts, ok := polyMVPowerBasisNumerators(rf.Num, zVar, d)
		if !ok {
			return fmt.Sprintf("the y^%d numerator has %s-degree >= %d", exp, zVar, d)
		}
		num := make(ffElem, d)
		for i, part := range parts {
			cs, ok := polyMVConstCoeffsInVar(part, xVar)
			if !ok {
				return fmt.Sprintf("the y^%d numerator has a coefficient that is not a rational polynomial in %s", exp, xVar)
			}
			num[i] = hzTrim(hzPoly(cs))
		}
		out[exp] = ffYCoeff{num: num, den: den, present: true}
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

// ---------------------------------------------------------------------------------------
// A budgeted plain Euclid in Q[x]
// ---------------------------------------------------------------------------------------

// ffGCDWorkBudget and ffGCDMaxCoeffBits bound ffMonicGCD (CLAUDE.md §7 guardrail). The work budget
// counts one unit per coefficient update of the long divisions of the remainder sequence; the bit
// bound is the largest numerator or denominator, in bits, a remainder coefficient may reach. Both
// are deterministic, with no wall-clock time anywhere, and both bound COST ONLY: a miss makes
// ffMonicGCD report ok = false and every caller then proceeds without the gcd, which changes the
// REPRESENTATION of an exact value (an unreduced fraction, a content of 1, a plain product for an
// lcm), never the value. The correct version always has the gcd. They exist because the extended
// Euclid this replaces cost 1.1 s on coprime inputs of degree 52 and 5.8 s at degree 70, a cliff
// inside a route whose purpose is to have none (the cofactors it computed were the cost: the plain
// Euclid below takes 9 ms and 20 ms on the same inputs and 0.7 s at degree 200), and the budgets
// keep any coprime input of large degree from reintroducing one. They are variables so that a test
// can lower them.
var (
	ffGCDWorkBudget   = 200000
	ffGCDMaxCoeffBits = 8192
)

// ffCoeffTooBig reports whether a remainder coefficient has outgrown ffGCDMaxCoeffBits.
func ffCoeffTooBig(c *big.Rat) bool {
	return c.Num().BitLen() > ffGCDMaxCoeffBits || c.Denom().BitLen() > ffGCDMaxCoeffBits
}

// ffMonicGCD returns the monic gcd of a and b in Q[x] by the plain Euclidean remainder sequence
// (no cofactors), every remainder made monic. ok = false means the deterministic work budget ran
// out before the sequence ended; the caller then proceeds WITHOUT the gcd. gcd(0, 0) = nil with
// ok = true, and gcd(a, 0) = monic(a).
func ffMonicGCD(a, b hzPoly) (g hzPoly, ok bool) {
	g, ok, _ = ffMonicGCDCounted(a, b)
	return g, ok
}

// ffMonicGCDCounted is ffMonicGCD that also returns the work units consumed, which the tests log.
//
// Every divisor is monic, so each quotient coefficient is just the current leading coefficient and
// the leading term cancels without being computed: a division step updates the deg(divisor)
// coefficients below it, and that is what is charged (deg(divisor) + 1 per step, counting the
// cancelled leading one). The budget is checked once per step and the bit bound after each updated
// coefficient, so a single oversized division cannot run far past either bound.
func ffMonicGCDCounted(a, b hzPoly) (g hzPoly, ok bool, work int) {
	r0, r1 := hzMonic(a), hzMonic(b)
	for len(r1) > 0 {
		db := len(r1) - 1
		rem := make(hzPoly, len(r0))
		for i := range r0 {
			rem[i] = new(big.Rat).Set(r0[i])
		}
		for len(rem) > db {
			work += db + 1
			if work > ffGCDWorkBudget {
				return nil, false, work
			}
			top := len(rem) - 1
			lead := rem[top]
			shift := top - db
			for j := 0; j < db; j++ {
				if r1[j].Sign() == 0 {
					continue
				}
				rem[shift+j].Sub(rem[shift+j], new(big.Rat).Mul(lead, r1[j]))
				if ffCoeffTooBig(rem[shift+j]) {
					return nil, false, work
				}
			}
			rem = rem[:top]
			for len(rem) > 0 && rem[len(rem)-1].Sign() == 0 {
				rem = rem[:len(rem)-1]
			}
		}
		r0, r1 = r1, hzMonic(rem)
		for _, c := range r1 {
			if ffCoeffTooBig(c) {
				return nil, false, work
			}
		}
	}
	return r0, true, work
}

// ffLCM returns a common multiple of the nonzero polynomials a and b. Equal polynomials need no gcd
// at all, which is the common case (the y-coefficients of a log argument usually share one
// denominator), so that is checked first. Otherwise it is a·b/gcd when the budgeted gcd is
// available and the plain product a·b when it is not, which is still a common multiple. It is not
// necessarily the least one nor monic; the callers divide it exactly by every denominator and
// check the remainder, so nothing relies on that.
func ffLCM(a, b hzPoly) hzPoly {
	if hzEq(a, b) {
		return hzTrim(a)
	}
	if g, ok := ffMonicGCD(a, b); ok && hzDeg(g) > 0 {
		if quo, rem, okDiv := hzDivMod(a, g); okDiv && len(rem) == 0 {
			return hzMul(quo, b)
		}
	}
	return hzMul(a, b)
}

// clearDenominators writes an element Σ (N_k/D_k) y^k as Σ vHat[k] y^k / common with common a
// common multiple of the denominators of the nonzero coefficients (ffLCM) and
// vHat[k] = N_k·(common/D_k) in R. That `common` is a common multiple is not assumed: each
// quotient is checked by exact division.
func (r *ffRing) clearDenominators(cs []ffYCoeff) (vHat []ffElem, common hzPoly, why string) {
	for _, c := range cs {
		if !c.present {
			continue
		}
		if common == nil {
			common = hzTrim(c.den)
		} else {
			common = ffLCM(common, c.den)
		}
	}
	if common == nil {
		common = hzInt(1) // no nonzero coefficient: there is nothing to clear
	}
	vHat = make([]ffElem, len(cs))
	for k, c := range cs {
		if !c.present {
			vHat[k] = r.zero()
			continue
		}
		quo, rem, ok := hzDivMod(common, c.den)
		if !ok || len(rem) != 0 {
			return nil, nil, fmt.Sprintf("the common denominator is not a multiple of the y^%d denominator", k)
		}
		vHat[k] = r.scaleX(c.num, quo)
	}
	return vHat, common, ""
}

// ---------------------------------------------------------------------------------------
// The route
// ---------------------------------------------------------------------------------------

// algebraicDLogTraceFractionFree computes
//
//	Tr_{K/Q}( c(z) · D(v)/v ),   K = Q[z]/(P),
//
// as an element of Q(x)[y]/(F), F the curve's minimal polynomial in y, WITHOUT inverting anything
// in K(x). cPoly is the RootSum coefficient c(z); nil (or zero) means Trager's bare coefficient
// c(z) = z, exactly as in algebraicDLogTraceByTowerInverse, whose contract this shares: it returns
// (result, true, nil) on success and (nil, false, nil) on a DECLINE, never an error, and the
// caller then falls back to the tower route. A decline is not a verdict about v; it only says
// this route does not apply.
//
// WHY A SECOND ROUTE (Ferratica-32hws). algebraicDLogTraceByTowerInverse inverts v by
// Gauss-Jordan elimination in K(x)[y] (invertPolyOverFieldCoeffsModulo) and divides by every pivot
// through kArith.inv, i.e. polynomial.InvertInK. Each such inversion rationalizes through the norm
// N_{K/Q} of the pivot, whose x-degree is [K:Q] times the pivot's, and the rational-function
// arithmetic that is supposed to cancel the result relies on polynomial.PolyMVGCD, which gives up
// above maxGCDTermSize = 500 counted terms. So the pivots of the next elimination step are built
// from fractions that were never reduced, and the swell compounds with every one of the n pivots
// and grows with [K:Q]. Measured on the degree-6 lattice terms of 1/((x+1)·y), y^3 = x^3 + 2
// (deg P = 6, v of x-degree 6): 3h39m without finishing the FIRST term, while the true inverse is
// tiny. The swell is an artefact of normalizing in a FIELD at every step, not a property of the
// quantity being computed.
//
// THE MATHEMATICS. R = Q[x][z]/(p), p = P/lead(P), is a COMMUTATIVE RING and R[y]/(F) is a free
// R-module of rank n on 1, y, ..., y^(n-1) (F is monic over Q[x]). Lang, Algebra (GTM 211), Ch.
// XIII §4, Prop. 4.16 (printed p.518): for an n x n matrix A over a commutative ring, with
// Ã_ij = (-1)^(i+j)·det(A_ji) the transposed cofactor matrix, A·Ã = Ã·A = det(A)·I. Apply it to
// the matrix M of multiplication by V̂ on R[y]/(F): its first adjugate column U gives
//
//	V̂ · U(y) = Δ  (mod F, p),   Δ = det M ∈ R,
//
// so U/Δ is the inverse of V̂ with ring operations only. Here v = V̂/dV and dv = D̂V/dD with dV, dD
// the lcm's of the denominators (polynomials in x) and V̂, D̂V in R[y]. Then
//
//	c·D(v)/v = (dV · c·G) / (dD · Δ),   G = D̂V · U(y) mod F,
//
// exactly. The single element Δ of R is inverted the same way, one level down: with q the monic gcd
// in Q[x] of its d coordinates and Δ1 = Δ/q, the d x d matrix L of multiplication by Δ1 on 1, z,
// ..., z^(d-1) has the same property over the ring Q[x], giving Δ1·Δ1* = N1 (mod p) with Δ1* the
// first adjugate column of L and N1 = det L = N_{K(x)/Q(x)}(Δ1) in Q[x]. So 1/Δ = Δ1*/(q·N1), and
// the trace, which is Q(x)-linear in the z-coordinates, is Σ_i s_i·(coordinate i) with s_i = Tr(z^i)
// the power sums of the roots of P (residueRootPowerSums). The y^k coefficient of the answer is
//
//	dV · Σ_i s_i·(c·G[k]·Δ1*)[i]  /  (dD · q · N1),
//
// cancelled by one budgeted Euclid in Q[x] at the end (ffMonicGCD; when its work budget runs out
// the exact fraction is returned unreduced). The three routes (this one, the tower inverse and
// the flattened compositum solve) compute the SAME element of Q(x)[y]/(F), so the gate's
// comparison against h is unchanged: only the way the element is reached differs, and
// dlog_trace_fraction_free_test.go checks the agreement exactly.
//
// Every identity it relies on is checked exactly, never trusted, and a failure is a decline: the
// divisibility behind each common denominator, M·U = Δ·e_0 (Prop. 4.16 on the actual matrix),
// V̂·G = Δ·D̂V (the product and the reduction modulo F), the exact division by q, and
// Δ1·Δ1* = N1 (the second use of Prop. 4.16). N1 = 0 means Δ is a zero divisor of R, i.e. P is
// reducible; that is a decline as well.
//
// SCOPE (anything else declines): P over Q with a named variable z distinct from x and y; the
// curve a monic-after-scaling polynomial of degree 2..4 whose coefficients lie in Q[x] (the
// existing route has the same n <= 4 limit); v and dv, after reduction modulo P, of y-degree < n
// with every coefficient N(x,z)/D(x) (D free of z, z-degree of N below deg P, rational numbers and
// the variables x and z only). A symbolic parameter or an algebraic constant anywhere declines.
func algebraicDLogTraceFractionFree(
	P *polynomial.PolyOverField,
	v, dv *AlgebraicFunction,
	cPoly *polynomial.PolyOverField,
) (*AlgebraicFunction, bool, error) {
	result, why := algebraicDLogTraceFractionFreeCore(P, v, dv, cPoly)
	if result == nil {
		dlogFractionFreeStats.declined.Add(1)
		mrlDebugf("dlogFractionFree: declined: %s", why)
		return nil, false, nil
	}
	dlogFractionFreeStats.used.Add(1)
	return result, true, nil
}

// algebraicDLogTraceFractionFreeCore does the work of algebraicDLogTraceFractionFree. It returns
// the answer with an empty reason, or nil with the reason for the decline.
func algebraicDLogTraceFractionFreeCore(
	P *polynomial.PolyOverField,
	v, dv *AlgebraicFunction,
	cPoly *polynomial.PolyOverField,
) (*AlgebraicFunction, string) {
	if P == nil || v == nil || dv == nil || v.Rep == nil || dv.Rep == nil {
		return nil, "missing input"
	}
	ext := v.Extension
	if ext == nil || ext != dv.Extension || ext.MinimalPoly == nil {
		return nil, "v and dv do not share one extension"
	}
	xVar, yVar, zVar := ext.BaseVar, ext.ExtVar, P.Var
	d := P.Degree()
	if d < 1 || zVar == "" {
		return nil, "P is not a polynomial of positive degree in a named variable"
	}
	if xVar == "" || yVar == "" || xVar == yVar || zVar == xVar || zVar == yVar {
		return nil, fmt.Sprintf("the variables x=%q, y=%q, z=%q are not distinct", xVar, yVar, zVar)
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

	// P over Q, scaled to the monic p(z) that defines R. The quotient ring is the same.
	pDense, ok := hessPOFToDense(P)
	if !ok || hzDeg(pDense) != d {
		return nil, "P has a coefficient that is not a rational number"
	}
	pMonic := hzMonic(pDense)
	ring := &ffRing{d: d, p: make([]*big.Rat, d)}
	for i := 0; i < d; i++ {
		ring.p[i] = new(big.Rat).Set(hzCoef(pMonic, i))
	}

	// c(z), reduced modulo p over Q (exactly the reduction modulo P the other routes apply).
	cDense := hzVar()
	if cPoly != nil && !cPoly.IsZero() {
		if cPoly.Head != nil && cPoly.Var != zVar {
			return nil, "c(z) is not a polynomial in the residue variable"
		}
		cDense, ok = hessPOFToDense(cPoly)
		if !ok {
			return nil, "c(z) has a coefficient that is not a rational number"
		}
	}
	_, cRem, _ := hzDivMod(cDense, pMonic)
	cElem := ring.fromRationalVector(cRem)

	sums, err := residueRootPowerSums(P, d)
	if err != nil {
		return nil, "power sums: " + err.Error()
	}

	// The same reduction the tower route applies first: every coefficient to its representative in
	// K(x) = Q(x)[z]/(P), with a z-free denominator.
	vRep, err := reducePolyOverFieldCoeffsModulo(v.Rep, P, zVar)
	if err != nil {
		return nil, "reducing v modulo P: " + err.Error()
	}
	dvRep, err := reducePolyOverFieldCoeffsModulo(dv.Rep, P, zVar)
	if err != nil {
		return nil, "reducing dv modulo P: " + err.Error()
	}
	vCoeffs, why := ffReadYPoly(vRep, n, xVar, yVar, zVar, d)
	if why != "" {
		return nil, "v: " + why
	}
	dvCoeffs, why := ffReadYPoly(dvRep, n, xVar, yVar, zVar, d)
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

	// Step 1. v = vHat/dV and dv = dvHat/dD with vHat, dvHat in R[y] and dV, dD in Q[x].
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
		return nil, "the adjugate identity M·U = Δ·e_0 failed"
	}
	if ring.isZero(delta) {
		return nil, "Δ = det M is zero"
	}

	// Step 4. G = dvHat · U mod F, checked against its defining relation vHat·G = Δ·dvHat, then
	// weighted by c(z).
	g0 := ring.yMulMod(dvHat, adj, f)
	vg := ring.yMulMod(vHat, g0, f)
	for k := 0; k < n; k++ {
		if !ring.equal(vg[k], ring.mul(delta, dvHat[k])) {
			return nil, "the identity vHat·G = Δ·dvHat failed"
		}
	}
	g := make([]ffElem, n)
	for k := range g {
		g[k] = ring.mul(cElem, g0[k])
	}

	// Step 5. Invert the single element Δ of R. q is the monic gcd in Q[x] of its coordinates and
	// Δ1 = Δ/q; L is the matrix of multiplication by Δ1 on 1, z, ..., z^(d-1) over Q[x], whose first
	// adjugate column Δ1* gives Δ1·Δ1* = N1 in Q[x].
	// The content q is only a size reduction, so it is optional: a constant gcd stops the fold early,
	// and when the budgeted Euclid (ffMonicGCD) runs out the content is taken to be 1, which leaves
	// Δ1 = Δ and a larger but equally exact N1.
	var q hzPoly
	for _, c := range delta {
		if len(c) == 0 {
			continue
		}
		if q == nil {
			q = hzMonic(c)
			continue
		}
		g, okGCD := ffMonicGCD(q, c)
		if !okGCD {
			q = nil
			break
		}
		q = g
		if hzDeg(q) < 1 {
			break
		}
	}
	if hzDeg(q) < 1 {
		q = hzInt(1)
	}
	delta1 := make(ffElem, d)
	for i, c := range delta {
		quo, rem, okDiv := hzDivMod(c, q)
		if !okDiv || len(rem) != 0 {
			return nil, "Δ is not divisible by the gcd of its coordinates"
		}
		delta1[i] = quo
	}
	l := make([][]hzPoly, d)
	for i := range l {
		l[i] = make([]hzPoly, d)
	}
	column := delta1
	for j := 0; j < d; j++ {
		for i := 0; i < d; i++ {
			l[i][j] = column[i]
		}
		column = ring.mulZ(column)
	}
	deltaStar := make(ffElem, d)
	var n1 hzPoly
	for i := 0; i < d; i++ {
		minor := hzDetBareiss(ffMinor(l, 0, i))
		if i%2 == 1 {
			minor = hzNeg(minor)
		}
		deltaStar[i] = minor
		n1 = hzAdd(n1, hzMul(l[0][i], minor))
	}
	if len(n1) == 0 {
		return nil, "N(Δ) = 0: Δ is a zero divisor of R, so P is reducible"
	}
	unit := ring.mul(delta1, deltaStar)
	for i := range unit {
		var want hzPoly
		if i == 0 {
			want = n1
		}
		if !hzEq(unit[i], want) {
			return nil, "the identity Δ1·Δ1* = N1 failed"
		}
	}

	// Steps 6-7. The trace of every y-coefficient and the final cancellation in Q[x].
	den := hzMul(hzMul(dD, q), n1)
	out := polynomial.NewPolyOverFieldZero()
	for k := 0; k < n; k++ {
		h := ring.mul(g[k], deltaStar)
		var trace hzPoly
		for i := 0; i < d; i++ {
			trace = hzAdd(trace, hzScale(h[i], sums[i]))
		}
		num := hzMul(dV, trace)
		if len(num) == 0 {
			continue
		}
		// Cancel the common factor in Q[x]. The unreduced fraction is exact but carries the whole of
		// N1 = N_{K/Q}(Δ1), a degree up to deg P times that of Δ1, while the true coefficient is
		// usually far smaller (the degree-6 lattice terms cancel 35 of 39 degrees). CLAUDE.md §7
		// guardrail: the gcd comes from ffMonicGCD, a plain Euclid under a deterministic work budget
		// (ffGCDWorkBudget coefficient updates, ffGCDMaxCoeffBits per coefficient). When the budget
		// runs out the cancellation is skipped and the exact, unreduced fraction is returned; that
		// changes the representation only, never the value, and the downstream zero tests are exact
		// on it. The correct version always cancels; the budget only bounds what a coprime input of
		// large degree may cost.
		numK, denK := num, den
		if common, okGCD := ffMonicGCD(numK, denK); okGCD && hzDeg(common) > 0 {
			qn, rn, _ := hzDivMod(numK, common)
			qd, rd, _ := hzDivMod(denK, common)
			if len(rn) != 0 || len(rd) != 0 {
				return nil, "the final gcd cancellation was not exact"
			}
			numK, denK = qn, qd
		}
		coeff := hzToRF(numK, denK, xVar)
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
