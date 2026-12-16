package algebraic

import (
	"fmt"
	"math/big"
	"sort"
	"strings"

	"ferratica/polynomial"
)

// The order bound of the torsion log part (quadratic_torsion_log_part.go): which orders l the
// generator search has to try for the class [D_z − ι(D_z)] of one residue orbit.
//
// THE THEOREM. Trager, Integration of Algebraic Functions, Ch.6 §6.2 (printed p.283, Trager/images/
// Chapter 6/page_281.png): reduction by a discrete valuation of the constant field with good
// reduction is a homomorphism of divisor class groups (principal divisors map to principal
// divisors), Thm 6.4 makes it an isomorphism on classes of order prime to the residue
// characteristic p, and Cor 6.5 gives the consequence used here: a class of order p^k·n,
// gcd(n, p) = 1, reduces to a class of order p^j·n with j <= k. So a TORSION class of order N has
// reduced order N/p^a for some a >= 0, i.e. N ∈ {ord_p·p^a : a >= 0}. Silverman, AEC, VII Prop
// 3.1(b) (printed p.192) is the same statement for elliptic curves. Two reductions of different
// characteristics p ≠ q pin N: the set {ord_p·p^a} ∩ {ord_q·q^b} is either EMPTY (no torsion
// order reduces to both, so the class is non-torsion; Trager's "simple test that will frequently
// yield an early termination", same page) or the single value lcm(ord_p, ord_q). For r ∉ {p, q}
// v_r(N) = v_r(ord_p) = v_r(ord_q), v_p(N) = v_p(ord_q) and v_q(N) = v_q(ord_p); with more primes
// the intersection is non-empty iff N = lcm of all the orders satisfies N/ord_i ∈ p_i^Z>=0 for
// every i (pairwise compatibility already implies it, since v_r(ord_i) >= v_r(ord_j) for every
// r ≠ p_i). goodReductionCommonOrder decides exactly this.
//
// THE REDUCTION. The class lives on y² = M(x) over K_z = Q[z]/(P), P the orbit's factor of
// Trager's R(z). The valuation is a DEGREE-ONE prime of K_z: an odd prime p at which P/lc(P) is
// p-integral and has a SIMPLE root ρ̄ mod p. Hensel's lemma lifts ρ̄ to a root of P in Z_p, i.e. an
// embedding K_z → Q_p under which every element written as a polynomial in z with p-integral
// coefficients lands in Z_p and reduces to its value at ρ̄ (the residue field is F_p). The curve has
// good reduction in Trager's sense (printed p.282: the monic defining polynomial y² − M reduces to
// an absolutely irreducible one of the same genus) when M is p-integral, keeps its degree and stays
// squarefree mod p, p odd; then y² = M̄ is smooth of the same genus. hyperellipticJacobianOrderModP
// checks exactly these conditions and declines otherwise.
//
// D_z is given by the orbit's branch blocks (kResidueBranchBlocks): per K_z-irreducible pole prime
// q, the residue-z place over each root x0 of q is (x0, r(x0)) with y ≡ r (mod q). Its reduction is
// Σ (x̄0, r̄(x̄0)) over the roots of q̄ — when q and r are 𝔭-integral, q̄ keeps its degree, the q̄'s
// multiply to a squarefree Q̄ prime to M̄ (distinct, unramified places, none colliding with its
// ι-image), and r̄² ≡ M̄ (mod q̄), checked exactly in F_p[x]. A prime failing any check is SKIPPED:
// that loses information and never changes a verdict.
//
// THE ORDER MOD p. l·(D̄ − ι(D̄)) is principal on y² = M̄ over F_p iff the F_p-span
// {xʲ, xʲ·y : 2j + i·deg M <= 2l·deg Q̄} has a nonzero N = A + B·y with A + B·Y_q ≡ 0 (mod q̄^{2l})
// for every block, Y_q the Hensel lift of r̄ modulo q̄^{2l}. This is the exact search of
// quadraticAntiInvariantGenerator verbatim over F_p: the file comment there proves the span is
// L(l·div_∞(Q̄)) ∩ F_p[x][y] (it uses only char ≠ 2 and M̄ squarefree, so F_p[x][y] is the integral
// closure) and that div(N/Q̄^l) = l·(D̄ − ι(D̄)) then holds exactly, so the nullspace is non-zero iff
// the divisor is principal, and it has dimension <= 1 (degree 0). The order divides the class
// number h = #Cl⁰(F_p(x, y)) = L(1) (Stichtenoth, Algebraic Function Fields and Codes, Thm
// 5.1.15(c), printed p.193), which hyperellipticJacobianOrderModP computes exactly; the order is the
// least divisor d of h with d·(D̄ − ι(D̄)) principal.
//
// GENUS 0. deg M <= 2: every degree-0 divisor A has ℓ(A) >= deg A + 1 − g = 1 (Riemann-Roch,
// Stichtenoth Thm 1.5.15, printed p.30), so A is equivalent to an effective divisor of degree 0,
// i.e. principal: the order is 1 and no prime is needed.
//
// WHAT THE BOUND IS NOT. It never proves anything by itself here: a non-torsion class means this
// route cannot build a torsion log part, so it DECLINES, and a search that finds nothing at the
// pinned order declines too. Non-elementarity of a non-torsion class needs the finite-place
// certificate's own proof (finite_place_orbit_certificate.go). Nor does the route's soundness rest
// on it: a generator found at any l is checked exactly (kFiniteDivisorIsExactOrderL), and the
// verdict is the remainder certificate's, so a wrong bound could only lose coverage.

// quadraticTorsionBoundPrimes is the number of usable reductions collected. Two pin the order
// (Cor 6.5); the third makes an accidental agreement of a non-torsion class's reductions, which
// would cost one exact search at the agreed order, much less likely. The scan stops at the first
// incompatible pair.
const quadraticTorsionBoundPrimes = 3

// quadraticTorsionPrimeScanLimit bounds the primes scanned for usable reductions. It is a scan, not
// a mathematical bound: each prime is used or skipped, and finding fewer than two usable primes
// only falls back to the capped search (never a verdict).
const quadraticTorsionPrimeScanLimit = 2000

// quadraticTorsionModPMaxRows bounds the F_p conditions 2d·deg Q̄ of one principality test mod p.
// A prime whose order scan would exceed it is SKIPPED (scan budget, not a bound on the order):
// skipping a prime only loses information. The F_p elimination is cubic in the rows, and the
// reduced orders of a torsion class are at most its order (Cor 6.5), so 256 rows still reach
// order 128 for a linear pole.
const quadraticTorsionModPMaxRows = 256

// quadraticTorsionMaxOrderAttempts bounds the primes that reach the order computation (good
// reduction and a degree-one prime found), so a class whose reduced orders keep exceeding the row
// budget does not scan every prime up to the limit. A scan budget like the two above.
const quadraticTorsionMaxOrderAttempts = 12

// QuadraticTorsionReduction is the order of [D_z − ι(D_z)] reduced at one degree-one prime of K_z.
type QuadraticTorsionReduction struct {
	// Prime is the residue characteristic p, Root the simple root of P mod p naming the prime.
	Prime, Root int64
	// ClassNumber is h = #Cl⁰ of the reduced curve over F_p, which the order divides.
	ClassNumber int64
	// Order is the order of the reduced class in Cl⁰(F_p(x, y)).
	Order int64
}

// quadraticTorsionOrderBound is the outcome of the reduction scan for one orbit.
type quadraticTorsionOrderBound struct {
	Reductions []QuadraticTorsionReduction
	// NonTorsion: two reductions have orders no single torsion order reduces to (Cor 6.5), so the
	// class is non-torsion. Reductions holds the two.
	NonTorsion bool
	// Pinned: if the class is torsion, its order is exactly Order (two or more reductions, or
	// genus 0).
	Pinned bool
	Order  int64
}

// searchOrders lists the orders l to try, increasing. Pinned: Order alone, since every smaller l is
// excluded by Cor 6.5 and the class is torsion iff Order·(D_z − ι(D_z)) is principal. One reduction
// (p, ord_p): the orders ord_p·p^a under the CLAUDE.md §7 cap of the file comment. No reduction: 1, 2,
// ... under the same cap. The first l found principal is the order of the class in every case,
// because the true order lies in the list and every principal l is a multiple of it.
func (b quadraticTorsionOrderBound) searchOrders(dTotal int) []int {
	if b.Pinned {
		return []int{int(b.Order)}
	}
	underCap := func(l int64) bool {
		return l <= quadraticTorsionMaxOrder && 2*l*int64(dTotal) <= quadraticTorsionMaxRows
	}
	var out []int
	if len(b.Reductions) == 1 {
		r := b.Reductions[0]
		for l := r.Order; l > 0 && underCap(l); l *= r.Prime {
			out = append(out, int(l))
		}
		return out
	}
	for l := int64(1); underCap(l); l++ {
		out = append(out, int(l))
	}
	return out
}

// describe renders the reductions for a certificate or a decline reason.
func (b quadraticTorsionOrderBound) describe() string {
	if b.Pinned && len(b.Reductions) == 0 {
		return "genus 0: every degree-0 class is principal"
	}
	var parts []string
	for _, r := range b.Reductions {
		parts = append(parts, fmt.Sprintf("order %d mod %d (h = %d)", r.Order, r.Prime, r.ClassNumber))
	}
	return strings.Join(parts, ", ")
}

// goodReductionCommonOrder returns the only order a torsion class can have, given its reduced orders
// at DISTINCT primes (see the file comment): N = lcm of the orders when N/ord_i is a power of p_i for
// every i. ok=false: no order reduces to all of them, so the class is non-torsion. With a single
// reduction every ord_p·p^a qualifies, and the caller must not treat the result as pinned.
func goodReductionCommonOrder(reds []QuadraticTorsionReduction) (int64, bool) {
	if len(reds) == 0 {
		return 0, false
	}
	n := big.NewInt(1)
	for _, r := range reds {
		if r.Order <= 0 || r.Prime < 2 {
			return 0, false
		}
		o := big.NewInt(r.Order)
		g := new(big.Int).GCD(nil, nil, n, o)
		n.Mul(n, o).Quo(n, g)
	}
	for _, r := range reds {
		q := new(big.Int).Quo(n, big.NewInt(r.Order))
		p := big.NewInt(r.Prime)
		rem := new(big.Int)
		for q.Cmp(big.NewInt(1)) != 0 {
			var quo big.Int
			quo.QuoRem(q, p, rem)
			if rem.Sign() != 0 {
				return 0, false
			}
			q = &quo
		}
	}
	if !n.IsInt64() {
		return 0, false
	}
	return n.Int64(), true
}

// quadraticTorsionClassOrderBound reduces the class [D_z − ι(D_z)] of the orbit of ctx at degree-one
// primes of K_z = Q[z]/(P) and combines the orders by Cor 6.5. M is the radicand of y² = M(x) and
// degM its degree. A bound with no reductions and Pinned false means no usable prime was found.
func quadraticTorsionClassOrderBound(ctx *kDivisorSumOrderContext, M *polynomial.PolyMV, degM int) quadraticTorsionOrderBound {
	var out quadraticTorsionOrderBound
	if ctx == nil || M == nil || degM < 1 {
		return out
	}
	genus := (degM - 1) / 2
	if genus == 0 {
		out.Pinned, out.Order = true, 1
		return out
	}
	pMonic, ok := monicRatCoeffsOfPolyOverField(ctx.P)
	if !ok {
		return out
	}
	xVar := ctx.ext.BaseVar
	attempts := 0
	for p := int64(3); p <= quadraticTorsionPrimeScanLimit && len(out.Reductions) < quadraticTorsionBoundPrimes &&
		attempts < quadraticTorsionMaxOrderAttempts; p = nextPrimeInt64(p + 1) {
		red, reached, ok := quadraticTorsionReduceAt(ctx, pMonic, M, xVar, genus, p)
		if reached {
			attempts++
		}
		if !ok {
			continue
		}
		for _, prev := range out.Reductions {
			if _, compatible := goodReductionCommonOrder([]QuadraticTorsionReduction{prev, red}); !compatible {
				out.Reductions = []QuadraticTorsionReduction{prev, red}
				out.NonTorsion = true
				return out
			}
		}
		out.Reductions = append(out.Reductions, red)
	}
	if len(out.Reductions) >= 2 {
		if n, ok := goodReductionCommonOrder(out.Reductions); ok {
			out.Pinned, out.Order = true, n
		} else {
			out.NonTorsion = true // unreachable: pairwise compatibility implies a common order
		}
	}
	return out
}

// monicRatCoeffsOfPolyOverField returns the coefficients (low to high) of P/lc(P) when P has
// rational constant coefficients.
func monicRatCoeffsOfPolyOverField(P *polynomial.PolyOverField) ([]*big.Rat, bool) {
	if P == nil || P.Degree() < 1 {
		return nil, false
	}
	coeffs := make([]*big.Rat, P.Degree()+1)
	for i := range coeffs {
		coeffs[i] = new(big.Rat)
	}
	if P.Const != nil && !P.Const.IsZero() {
		c, ok := ratFromConstRationalFunc(P.Const)
		if !ok {
			return nil, false
		}
		coeffs[0] = c
	}
	for t := P.Head; t != nil; t = t.Next {
		if t.Coeff == nil || t.Coeff.IsZero() {
			continue
		}
		c, ok := ratFromConstRationalFunc(t.Coeff)
		if !ok || t.Exp < 0 || t.Exp >= len(coeffs) {
			return nil, false
		}
		coeffs[t.Exp] = new(big.Rat).Add(coeffs[t.Exp], c)
	}
	lc := coeffs[len(coeffs)-1]
	if lc.Sign() == 0 {
		return nil, false
	}
	for i := range coeffs {
		coeffs[i] = new(big.Rat).Quo(coeffs[i], lc)
	}
	return coeffs, true
}

// fpBranchBlock is a branch block reduced at a degree-one prime: y ≡ r (mod q) in F_p[x].
type fpBranchBlock struct {
	q, r []int64
}

// quadraticTorsionReduceAt reduces the class at the degree-one prime (p, ρ̄) of K_z and computes its
// order. ok=false: p is unusable (see the file comment); the caller skips it. reached reports that
// the order computation was attempted (the caller's attempt budget).
func quadraticTorsionReduceAt(ctx *kDivisorSumOrderContext, pMonic []*big.Rat, M *polynomial.PolyMV, xVar string, genus int, p int64) (red QuadraticTorsionReduction, reached, ok bool) {
	var none QuadraticTorsionReduction
	pBar, ok := reduceRatCoeffsModP(pMonic, p)
	if !ok || len(pBar) != len(pMonic) {
		return none, false, false // P/lc(P) is not p-integral
	}
	root, ok := simpleRootModP(pBar, p)
	if !ok {
		return none, false, false // no degree-one prime of K_z above p
	}
	// Good reduction: M p-integral, of the same degree and squarefree mod p, p odd
	// (hyperellipticJacobianOrderModP checks the same conditions again before counting).
	pg := new(big.Int).Exp(big.NewInt(p), big.NewInt(int64(genus)), nil)
	if pg.Cmp(big.NewInt(1<<22)) > 0 {
		return none, false, false // hyperellipticJacobianOrderModP's own guardrail would decline
	}
	m, degM, ok := integerCoeffsModP(M, xVar, p)
	if !ok || degM < 1 || len(m) != degM+1 || m[degM] == 0 || !modpIsSquarefree(m, p) {
		return none, false, false
	}
	assign := map[string]int64{ctx.k.zVar: root}
	reduceKx := func(a kxPoly) ([]int64, bool) {
		out := make([]int64, len(a))
		for i, c := range a {
			if c == nil || c.IsZero() {
				continue
			}
			v, ok := evalRationalFuncAtIntsModP(c, assign, p)
			if !ok {
				return nil, false
			}
			out[i] = v
		}
		return modpTrim(out), true
	}
	var blocks []fpBranchBlock
	Q := []int64{1}
	for _, blk := range ctx.blocks {
		q, ok := reduceKx(blk.q)
		if !ok || len(q)-1 != blk.qDeg {
			return none, false, false // q is not 𝔭-integral or loses its degree
		}
		r, ok := reduceKx(blk.r)
		if !ok {
			return none, false, false
		}
		// r̄² ≡ M̄ (mod q̄): the reduced branch lies on the reduced curve.
		_, chk, ok := modpDivMod(modpSub(modpMul(r, r, p), m, p), q, p)
		if !ok || len(chk) != 0 {
			return none, false, false
		}
		blocks = append(blocks, fpBranchBlock{q: q, r: r})
		Q = modpMul(Q, q, p)
	}
	if len(blocks) == 0 || len(Q)-1 != ctx.dTotal || !modpIsSquarefree(Q, p) || len(modpGCD(Q, m, p)) != 1 {
		return none, false, false // places collide, ramify, or reduce onto ι-images
	}
	hBig, ok := hyperellipticJacobianOrderModP(M, xVar, genus, p)
	if !ok || hBig == nil || !hBig.IsInt64() || hBig.Sign() <= 0 {
		return none, false, false
	}
	h := hBig.Int64()
	order, ok := fpAntiInvariantClassOrder(m, blocks, ctx.dTotal, h, p)
	if !ok {
		return none, true, false
	}
	return QuadraticTorsionReduction{Prime: p, Root: root, ClassNumber: h, Order: order}, true, true
}

// simpleRootModP returns the least simple root of the polynomial (low to high coefficients) in F_p.
func simpleRootModP(coeffs []int64, p int64) (int64, bool) {
	der := make([]int64, 0, len(coeffs))
	for i := 1; i < len(coeffs); i++ {
		der = append(der, modFp(coeffs[i]*int64(i), p))
	}
	for r := int64(0); r < p; r++ {
		if modpEvalAt(coeffs, r, p) == 0 && modpEvalAt(der, r, p) != 0 {
			return r, true
		}
	}
	return 0, false
}

func modpEvalAt(coeffs []int64, r, p int64) int64 {
	var acc int64
	for i := len(coeffs) - 1; i >= 0; i-- {
		acc = modFp(acc*r+coeffs[i], p)
	}
	return acc
}

// modpGCD returns a gcd of a and b in F_p[x] (not normalized; length 1 means a unit).
func modpGCD(a, b []int64, p int64) []int64 {
	a, b = modpTrim(append([]int64(nil), a...)), modpTrim(append([]int64(nil), b...))
	for len(b) > 0 {
		_, r, ok := modpDivMod(a, b, p)
		if !ok {
			return nil
		}
		a, b = b, r
	}
	return a
}

// modpInvMod returns a⁻¹ mod m in F_p[x], or ok=false when gcd(a, m) is not a unit.
func modpInvMod(a, m []int64, p int64) ([]int64, bool) {
	r0, r1 := modpTrim(append([]int64(nil), m...)), modpTrim(append([]int64(nil), a...))
	var s0, s1 []int64 = nil, []int64{1}
	for len(r1) > 0 {
		quo, rem, ok := modpDivMod(r0, r1, p)
		if !ok {
			return nil, false
		}
		r0, r1 = r1, rem
		s0, s1 = s1, modpSub(s0, modpMul(quo, s1, p), p)
	}
	if len(r0) != 1 {
		return nil, false
	}
	inv, ok := modpInv(r0[0], p)
	if !ok {
		return nil, false
	}
	_, out, ok := modpDivMod(modpMul(s0, []int64{inv}, p), m, p)
	return out, ok
}

func modpMulMod(a, b, m []int64, p int64) []int64 {
	_, r, _ := modpDivMod(modpMul(a, b, p), m, p)
	return r
}

// fpAntiInvariantClassOrder returns the order of [D̄ − ι(D̄)] in Cl⁰(F_p(x, y)): the least divisor d
// of h with d·(D̄ − ι(D̄)) principal. ok=false: a test exceeded the row budget or failed, or no
// divisor of h was principal (impossible when h is the class number); the caller skips the prime.
func fpAntiInvariantClassOrder(m []int64, blocks []fpBranchBlock, dTotal int, h, p int64) (int64, bool) {
	for _, d := range divisorsInt64(h) {
		if 2*d*int64(dTotal) > quadraticTorsionModPMaxRows {
			return 0, false
		}
		principal, ok := fpAntiInvariantPrincipal(m, blocks, dTotal, int(d), p)
		if !ok {
			return 0, false
		}
		if principal {
			return d, true
		}
	}
	return 0, false
}

// divisorsInt64 returns the positive divisors of n >= 1, increasing.
func divisorsInt64(n int64) []int64 {
	divs := []int64{1}
	for q, e := range factorInt64(n) {
		cur := len(divs)
		pow := int64(1)
		for i := int64(0); i < e; i++ {
			pow *= q
			for j := 0; j < cur; j++ {
				divs = append(divs, divs[j]*pow)
			}
		}
	}
	sort.Slice(divs, func(i, j int) bool { return divs[i] < divs[j] })
	return divs
}

// fpAntiInvariantPrincipal decides whether l·(D̄ − ι(D̄)) is principal on y² = m(x) over F_p: the
// nullspace of the conditions A + B·Y_q ≡ 0 (mod q̄^{2l}) on the span {xʲ, xʲ·y : 2j + i·deg m <=
// 2l·dTotal} is non-zero (see the file comment). ok=false: a Hensel lift failed or the nullspace had
// dimension > 1, which contradicts the model; the caller skips the prime.
func fpAntiInvariantPrincipal(m []int64, blocks []fpBranchBlock, dTotal, l int, p int64) (principal, ok bool) {
	degM := len(m) - 1
	bound := 2 * l * dTotal
	nA := bound/2 + 1
	nB := 0
	if bound >= degM {
		nB = (bound-degM)/2 + 1
	}
	cols := nA + nB
	var rows [][]int64
	for _, blk := range blocks {
		n := 2 * l
		qn := []int64{1}
		for i := 0; i < n; i++ {
			qn = modpMul(qn, blk.q, p)
		}
		Y, okY := fpHenselSqrt(blk.r, blk.q, qn, m, n, p)
		if !okY {
			return false, false
		}
		width := len(qn) - 1
		block := make([][]int64, width)
		for i := range block {
			block[i] = make([]int64, cols)
		}
		put := func(col int, v []int64) {
			for i, c := range v {
				block[i][col] = c
			}
		}
		xj := []int64{1}
		for j := 0; j < nA; j++ {
			_, r, _ := modpDivMod(xj, qn, p)
			put(j, r)
			xj = modpMul(r, []int64{0, 1}, p)
		}
		xjY := Y
		for j := 0; j < nB; j++ {
			_, r, _ := modpDivMod(xjY, qn, p)
			put(nA+j, r)
			xjY = modpMul(r, []int64{0, 1}, p)
		}
		rows = append(rows, block...)
	}
	null := cols - modpMatrixRank(rows, cols, p)
	switch {
	case null == 0:
		return false, true
	case null == 1:
		return true, true
	default:
		return false, false // L of a degree-0 divisor has dimension <= 1
	}
}

// fpHenselSqrt lifts r with r² ≡ m (mod q) to Y with Y² ≡ m (mod q^n) = qn, one power of q per step:
// Y ← Y − s·(Y² − m) with s = (2r)⁻¹ mod q (if Y² ≡ m mod q^k then the new error is
// (Y² − m)(1 − 2Ys) + s²(Y² − m)², divisible by q^{k+1}). The result is checked exactly.
func fpHenselSqrt(r, q, qn, m []int64, n int, p int64) ([]int64, bool) {
	s, ok := modpInvMod(modpMul(r, []int64{2}, p), q, p)
	if !ok {
		return nil, false
	}
	Y := append([]int64(nil), r...)
	for k := 1; k < n; k++ {
		e := modpSub(modpMulMod(Y, Y, qn, p), m, p)
		Y = modpSub(Y, modpMulMod(s, e, qn, p), p)
		_, Y, _ = modpDivMod(Y, qn, p)
	}
	_, chk, ok := modpDivMod(modpSub(modpMul(Y, Y, p), m, p), qn, p)
	if !ok || len(chk) != 0 {
		return nil, false
	}
	return Y, true
}

// modpMatrixRank returns the rank of the matrix (rows of length cols) over F_p.
func modpMatrixRank(rows [][]int64, cols int, p int64) int {
	a := make([][]int64, len(rows))
	for i, r := range rows {
		a[i] = make([]int64, cols)
		for j := 0; j < cols && j < len(r); j++ {
			a[i][j] = modFp(r[j], p)
		}
	}
	rank := 0
	for c := 0; c < cols && rank < len(a); c++ {
		piv := -1
		for i := rank; i < len(a); i++ {
			if a[i][c] != 0 {
				piv = i
				break
			}
		}
		if piv < 0 {
			continue
		}
		a[rank], a[piv] = a[piv], a[rank]
		inv, _ := modpInv(a[rank][c], p)
		for j := c; j < cols; j++ {
			a[rank][j] = a[rank][j] * inv % p
		}
		for i := 0; i < len(a); i++ {
			if i == rank || a[i][c] == 0 {
				continue
			}
			f := a[i][c]
			for j := c; j < cols; j++ {
				a[i][j] = modFp(a[i][j]-f*a[rank][j], p)
			}
		}
		rank++
	}
	return rank
}
