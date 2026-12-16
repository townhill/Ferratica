// algebraic/k_divisor_sum_order.go
//
// Order-l divisor-sum K-residue log-term construction (Ferratica-8nqp): the MINIMAL form
// of the torsion-case log part, ONE RootSum per residue orbit over that orbit's own field
// K = Q[z]/(P),
//
//	Σ_{P(z)=0} (z/l)·log u(z),   u(z) ∈ K(x,y),   div(u(z)) = l·D_z − (poles at infinity),
//
// where D_z is the divisor of ALL places at which the integrand has residue z.
//
// WHY A NEW CONSTRUCTION. kDivisorSumLogTermL1 (k_divisor_sum.go) realizes the full residue-z
// divisor, nonlinear primes of K[x] included, but only at ORDER 1, i.e. when D_z is itself
// principal. kOrderLadderLogTerm / kLadderSearch (k_ladder.go) handle orders l >= 2, but only at a
// single K-RATIONAL place. On the genus-1 curve y^3 = a + b x^3 with ad = 2bc,
//
//	∫ dx/((c + d x^3)(a + b x^3)^(2/3)) = Σ_{w^3=K} (w/(6dK))·log(x·y − w),  K = −b c^2/d^2,
//
// D_w consists of THREE places over the roots of c + d x^3 — over Q(w) a linear prime and a
// QUADRATIC prime of Q(w)[x] — and l = 2, so the case falls between the two. Before this file it
// was emitted over the common residue field K_c (two RootSums over a degree-6 field), or declined
// when K_c was too large.
//
// THE CONSTRUCTION. Per K-irreducible pole prime q the residue-z place is the branch
// y ≡ r_q(x) (mod q) (kResidueBranchBlocks, Trager Ch.5 Prop 5.3 p.277 / Thm 5.2 p.275: the place
// is a zero of the ideal (A − z·D', F) and its residue is A/D' there). At an UNRAMIFIED branch,
// F_y(x, r_q) is a unit modulo q and:
//
//   - the branch lifts uniquely to Y_q ∈ K[x]/(q^l) with F(x, Y_q) ≡ 0 (mod q^l) and Y_q ≡ r_q
//     (mod q), by Newton iteration Y ← Y − F(x,Y)/F_y(x,Y) with precision doubling mod q^(2^i)
//     (von zur Gathen–Gerhard, Modern Computer Algebra §9.4: quadratic convergence Lemma 9.21,
//     the algorithm Algorithm 9.22 / Theorem 9.23, uniqueness Theorem 9.27; the ring is K[x] and
//     the prime is the irreducible q);
//   - x − x0 is a uniformizing parameter at an unramified place over a root x0 of D (Trager
//     p.277, "at any place above the root x0 of D, x − x0 is a local uniformizing parameter"), so
//     the completion of K(x,y) at the place is
//     the q-adic completion of K[x] and ord_P(u) = ord_q(u(x, Y_q)). Hence u vanishes to order
//     >= l at the place iff u(x, Y_q(x)) ≡ 0 (mod q^l): l·deg(q) K-linear conditions.
//
// The conditions of all blocks are imposed on the SAME Riemann-Roch candidate span the order-1
// divisor sum and the ladder use (basis elements times x-powers with pole order at infinity
// <= B), and the nullspace is solved over K. For l = 1 the Hensel lift is the identity and the
// conditions are exactly those of kDivisorSumLogTermL1 (the unit test asserts this).
//
// PRINCIPALITY AND THE FIELD OF THE GENERATOR. Trager Ch.6 Thm 6.3 is linear algebra over the
// ideal's own constant field, so if some multiple of the divisor is principal at all, a generator
// with coefficients in K exists and the K-nullspace finds it. A generator found over K is a
// CANDIDATE, accepted only by the exact derivative gate (verifyLogPartDerivative /
// certifyLogPartDerivative): standalone when the orbit is the sole nonzero-residue orbit, or in
// candidate mode where the caller verifies the assembled multi-orbit sum. By Trager p.273 any
// verified log part is THE log part, so the reduced form equals the K_c one; it is not an
// approximation of it.
//
// THE POLES OF THE GENERATORS CARRY RESIDUES TOO (Ferratica-nxwwc). div(u(z)) = l·D_z −
// (poles at infinity), and the residue of a logarithmic differential at a place is the ORDER of its
// argument there (Trager Ch.5 §5.1, printed p.272), so the assembled sum S = Σ (z/l)·log u(z)
// reproduces every residue at the FINITE places and also has residues of its own at the places
// over x = ∞ — those of the generators' poles, which need not be the integrand's. On the genus-1
// curve y^3 = x^3 + 2 the generator of a simple pole at x = −1 is the tangent line
// y − w^k·(x + 2), which has poles at two of the three places over infinity, and S then differs
// from ∫ dx/((x+1)·y) by a differential whose whole logarithmic part sits at infinity. A verified
// MISMATCH of the assembled sum is therefore not the end of the reduced form: the remainder f − dS
// has no residue at any finite place, and kCompleteOrbitCandidateAtInfinity builds the
// infinity-divisor block of THAT (cubicInfinityResidueLogTermCandidate) and accepts S plus the
// block only when the exact derivative gate reproduces f. Before this the mismatch went straight to
// the residue-lattice pipeline, whose exact verification of the degree-6 terms it builds did not
// terminate on these integrands (that arithmetic is Ferratica-32hws).
//
// SCOPE AND DECLINES (all honest not-found, never a verdict):
//
//   - a RAMIFIED branch (F_y ≡ 0 mod q) declines — that is Ferratica-nkjc's territory;
//   - a block whose residue branch has y-degree > 1 declines (kResidueBranchBlocks);
//   - only the EXACT finite divisor l·D_z is searched (see kFiniteDivisorIsExactOrderL): the
//     "relative" rung of the ladder, which buys an extra pole at infinity with a residual zero
//     that must cancel in the trace, is not built for l >= 2 here;
//   - CLAUDE.md §7 guardrail: the order is capped by kDivisorSumMaxOrder and by a structural work
//     budget (kWorkBudget). The correct version needs no cap beyond the torsion bound of Trager
//     Thm 6.4 / Cor 6.5; callers that have run the residue-lattice reduction scan can pass its
//     per-prime orders as the cap instead. Exhausting the cap is a coverage limit, not a proof of
//     non-torsion.
package algebraic

import (
	"math/big"
	"sort"

	"ferratica/polynomial"
)

// kDivisorSumMaxOrder is the largest order l the order-l divisor sum tries when the caller has no
// sharper bound (CLAUDE.md §7 guardrail, see the file comment). Over Q a torsion point of an
// elliptic curve has order at most 12 (Mazur), and the same bound is the ladder's budget
// (kLadderBudget); over a number field the true bound is larger, which is why exhaustion is a
// decline and never a verdict.
const kDivisorSumMaxOrder = 12

// kDivisorSumMaxConditionRows bounds the number of K-linear conditions l·dTotal of one order-l
// attempt (CLAUDE.md §7 guardrail). The cost of the row construction and of the K-elimination
// grows with it and the coefficient bits of the conditions with l, so a degree budget alone does
// not bound the work (cf. kLadderRungCapForAllowance). MEASURED on y^3 = 1 + x^3 (dTotal = 3, K a
// cubic field), one failed order costs 13 ms at l = 2, 0.15 s at l = 6 (18 rows), 0.3 s at l = 8
// and 1.2 s at l = 12 (36 rows); the failed scan l = 2..6 therefore costs ~0.4 s, which is what a
// non-elementary integrand pays on its way to the residue-lattice route, against ~4 s for the scan
// to l = 12. 18 rows reaches l = 6 for a divisor of total degree 3, which covers the torsion
// orders 2, 3, 4, 6 of the j = 0 curves y^3 = M(x). The correct version has no such cap: the
// order is bounded by the torsion bound of Trager Thm 6.4 / Cor 6.5, which a caller that has run
// the residue-lattice reduction scan can supply. Exhaustion is a coverage limit, never a verdict.
const kDivisorSumMaxConditionRows = 18

// kOrderCand is one function of the Riemann-Roch candidate span: b_bi · x^j with its normalized
// valuation at infinity (valuationAtInfinitePlace, the same one kDivisorSumLogTermL1 filters on).
type kOrderCand struct {
	fn  *AlgebraicFunction
	bi  int // index into the non-zero integral-basis elements
	j   int // power of x
	val int // normalized valuation at the first place over infinity
}

// kDivisorSumOrderContext holds everything of an order-l search that does not depend on l: the
// residue branch blocks of the orbit and the candidate span. Build it once per orbit and run
// search for l = 1, 2, ...
type kDivisorSumOrderContext struct {
	P      *polynomial.PolyOverField
	k      *kArith
	basis  *IntegralBasis
	ext    *AlgebraicExtension
	blocks []kResidueBranchBlock
	dTotal int

	basisElems []*AlgebraicFunction
	cands      []kOrderCand // generated once, up to candBmax
	candBmax   int
	normVals   basisNormValuations // v_∞(Norm(b)) per basis element, for every pole bound
}

// newKDivisorSumOrderContext computes the residue branch blocks of the orbit P over the whole
// pole support. ok=false is "out of scope" (see kResidueBranchBlocks).
func newKDivisorSumOrderContext(
	P *polynomial.PolyOverField,
	A *AlgebraicFunction,
	DPrime *polynomial.PolyOverField,
	den *polynomial.PolyOverField,
	basis *IntegralBasis,
) (*kDivisorSumOrderContext, bool) {
	if P == nil || P.Degree() < 1 || P.Var == "" || basis == nil || basis.Extension == nil ||
		basis.Extension.MinimalPoly == nil || len(basis.Elements) == 0 {
		return nil, false
	}
	if !polyOverFieldCoeffsInQOfVar(P, P.Var) {
		return nil, false
	}
	k := &kArith{P: P, zVar: P.Var}
	blocks, ok := kResidueBranchBlocks(P, A, DPrime, den, basis, k)
	if !ok {
		return nil, false
	}
	dTotal := 0
	for _, b := range blocks {
		dTotal += b.qDeg
	}
	if dTotal <= 0 {
		return nil, false
	}
	var elems []*AlgebraicFunction
	for _, b := range basis.Elements {
		if b == nil || b.Rep == nil || b.Rep.IsZero() {
			continue
		}
		elems = append(elems, b)
	}
	if len(elems) == 0 {
		return nil, false
	}
	return &kDivisorSumOrderContext{
		P: P, k: k, basis: basis, ext: basis.Extension,
		blocks: blocks, dTotal: dTotal, basisElems: elems,
	}, true
}

// maxDegXFor is the x-power cap of the candidate span at pole bound B, as in
// kDivisorSumLogTermL1Candidates.
func (c *kDivisorSumOrderContext) maxDegXFor(B int) int {
	return B + 2*Genus(c.basis) + c.ext.MinimalPoly.Degree() + 1
}

// ensureCands generates the candidate span for every pole bound up to Bmax once. The span at a
// smaller bound B is the sub-list with val >= −B and j <= maxDegXFor(B), in the same order the
// order-1 divisor sum builds it (basis-major, x-power-minor).
func (c *kDivisorSumOrderContext) ensureCands(Bmax int) {
	if Bmax <= c.candBmax {
		return
	}
	c.cands = c.cands[:0]
	infPl := InfinitePlace(c.ext)
	maxDegX := c.maxDegXFor(Bmax)
	if c.normVals == nil {
		// One norm per basis element, kept across pole bounds (Ferratica-vr98d): a norm per
		// candidate b·x^j, recomputed for every bound, dominated the order scan once the exactness
		// norms were fast.
		c.normVals = basisNormValuations{}
	}
	for bi, b := range c.basisElems {
		for j := 0; j <= maxDegX; j++ {
			var xPow *polynomial.RationalFunc
			if j == 0 {
				xPow = polynomial.NewRationalOne()
			} else {
				xp := polynomial.NewPolyVar(c.ext.BaseVar)
				for i := 1; i < j; i++ {
					xp = xp.Mul(polynomial.NewPolyVar(c.ext.BaseVar))
				}
				xPow = polynomial.NewRationalFunc(xp, polynomial.NewPolyConst(big.NewRat(1, 1)))
			}
			cand := b.Scale(xPow)
			val, verr := c.normVals.candidateValuation(b, j, infPl, c.basis)
			if verr != nil || val < -Bmax {
				continue
			}
			c.cands = append(c.cands, kOrderCand{fn: cand, bi: bi, j: j, val: val})
		}
	}
	c.candBmax = Bmax
}

// selectCands returns the indices (into c.cands) of the candidates admitted at pole bound B.
func (c *kDivisorSumOrderContext) selectCands(B int) []int {
	maxDegX := c.maxDegXFor(B)
	var sel []int
	for i, cd := range c.cands {
		if cd.val < -B || cd.j > maxDegX {
			continue
		}
		sel = append(sel, i)
	}
	return sel
}

// kxPowFull returns a^e exactly (no reduction), e >= 0.
func (k *kArith) kxPowFull(a kxPoly, e int) kxPoly {
	out := kxPoly{polynomial.NewRationalOne()}
	for i := 0; i < e; i++ {
		out = k.kxMul(out, a)
		if out == nil {
			return nil
		}
	}
	return out
}

// kyEvalModQ evaluates a polynomial in y over L = K[x]/(q) at y = at (an element of L), by
// Horner's rule with every product reduced modulo q.
func (k *kArith) kyEvalModQ(poly kyPoly, at, q kxPoly) (kxPoly, bool) {
	val := kxPoly{}
	for d := k.kyDeg(poly); d >= 0; d-- {
		prod := k.kxMul(val, at)
		if prod == nil {
			return nil, false
		}
		prod, ok := k.kxMod(prod, q)
		if !ok {
			return nil, false
		}
		val = k.kxAdd(prod, poly[d])
		if val == nil {
			return nil, false
		}
	}
	return val, true
}

// kyDerivative is d/dy of a polynomial in y over L.
func (k *kArith) kyDerivative(poly kyPoly) kyPoly {
	if len(poly) <= 1 {
		return kyPoly{}
	}
	out := make(kyPoly, len(poly)-1)
	for i := 1; i < len(poly); i++ {
		out[i-1] = k.kxScale(poly[i], polynomial.NewRationalConst(big.NewRat(int64(i), 1)))
		if out[i-1] == nil {
			return nil
		}
	}
	return out
}

// kHenselLiftBranch lifts the branch y ≡ r (mod q) of the curve F(x, y) = 0 to Y ∈ K[x]/(q^l)
// with F(x, Y) ≡ 0 (mod q^l) and Y ≡ r (mod q), by Newton iteration with precision doubling
// (Modern Computer Algebra §9.4, Algorithm 9.22; uniqueness: Theorem 9.27). It returns Y reduced
// modulo q^l and the modulus q^l.
//
// ok=false when the branch is not UNRAMIFIED (F_y(x, r) is not a unit modulo q, so Newton's
// iteration has no inverse to apply), when any exact step fails, or when the final self-check
// F(x, Y) ≡ 0 (mod q^l) / Y ≡ r (mod q) does not hold. For l = 1 no lifting is done and the
// result is r itself, exactly the branch the order-1 divisor sum uses.
func (k *kArith) kHenselLiftBranch(F *polynomial.PolyOverField, xVar string, q, r kxPoly, l int) (kxPoly, kxPoly, bool) {
	if l < 1 || F == nil {
		return nil, nil, false
	}
	ql := k.kxPowFull(q, l)
	if ql == nil {
		return nil, nil, false
	}
	Y, ok := k.kxMod(r, q)
	if !ok {
		return nil, nil, false
	}
	if l == 1 {
		return Y, ql, true
	}
	m := 1
	var inv kxPoly
	for m < l {
		m2 := 2 * m
		if m2 > l {
			m2 = l
		}
		qm2 := k.kxPowFull(q, m2)
		if qm2 == nil {
			return nil, nil, false
		}
		Fy, ok := k.pofYToKyModQ(F, xVar, qm2)
		if !ok {
			return nil, nil, false
		}
		Fp := k.kyDerivative(Fy)
		if Fp == nil {
			return nil, nil, false
		}
		fv, ok := k.kyEvalModQ(Fy, Y, qm2)
		if !ok {
			return nil, nil, false
		}
		dv, ok := k.kyEvalModQ(Fp, Y, qm2)
		if !ok {
			return nil, nil, false
		}
		// The inverse of F_y(Y) is carried from one precision to the next by Newton's iteration
		// (Modern Computer Algebra §9.1, Algorithm 9.3): Y only changes by O(q^m), so the inverse
		// modulo q^m is still valid and one step reaches q^m2. Only the base case modulo q runs the
		// Euclidean algorithm, whose coefficients swell badly over Q(params)
		// (Ferratica-6mf13: it was the whole of an order-5 search).
		if inv == nil {
			base, ok := k.kxMod(dv, q)
			if !ok {
				return nil, nil, false
			}
			if inv, ok = k.kxInvMod(base, q); !ok {
				return nil, nil, false // F_y not a unit mod q: ramified branch, out of scope
			}
		}
		if inv, ok = k.kxNewtonInverseStep(dv, inv, qm2); !ok {
			return nil, nil, false
		}
		corr := k.kxMul(fv, inv)
		if corr == nil {
			return nil, nil, false
		}
		corr, ok = k.kxMod(corr, qm2)
		if !ok {
			return nil, nil, false
		}
		negCorr := k.kxScale(corr, polynomial.NewRationalConst(big.NewRat(-1, 1)))
		if negCorr == nil {
			return nil, nil, false
		}
		Y, ok = k.kxMod(k.kxAdd(Y, negCorr), qm2)
		if !ok {
			return nil, nil, false
		}
		m = m2
	}
	// Self-check of the exact lift (cheap relative to everything else, and it makes a wrong
	// condition matrix impossible to build silently).
	Fy, ok := k.pofYToKyModQ(F, xVar, ql)
	if !ok {
		return nil, nil, false
	}
	fv, ok := k.kyEvalModQ(Fy, Y, ql)
	if !ok || k.kxDeg(fv) >= 0 {
		return nil, nil, false
	}
	yq, ok := k.kxMod(Y, q)
	if !ok {
		return nil, nil, false
	}
	rq, ok := k.kxMod(r, q)
	if !ok {
		return nil, nil, false
	}
	diff := k.kxAdd(yq, k.kxScale(rq, polynomial.NewRationalConst(big.NewRat(-1, 1))))
	if diff == nil || k.kxDeg(diff) >= 0 {
		return nil, nil, false
	}
	return Y, ql, true
}

// kxNewtonInverseStep lifts an inverse of a one Newton step: given g with a·g ≡ 1 (mod q^m) it
// returns g·(2 − a·g) mod qm2, which inverts a modulo q^(2m) and so modulo qm2 for m2 ≤ 2m.
func (k *kArith) kxNewtonInverseStep(a, g, qm2 kxPoly) (kxPoly, bool) {
	ag := k.kxMul(a, g)
	if ag == nil {
		return nil, false
	}
	agMod, ok := k.kxMod(ag, qm2)
	if !ok {
		return nil, false
	}
	neg := k.kxScale(agMod, polynomial.NewRationalConst(big.NewRat(-1, 1)))
	if neg == nil {
		return nil, false
	}
	factor := k.kxAdd(kxPoly{polynomial.NewRationalConst(big.NewRat(2, 1))}, neg)
	if factor == nil {
		return nil, false
	}
	product := k.kxMul(g, factor)
	if product == nil {
		return nil, false
	}
	return k.kxMod(product, qm2)
}

// kOrderBlock is one block prepared for order l: the modulus q^l and the powers Y^i mod q^l of
// the Hensel-lifted branch.
type kOrderBlock struct {
	q    kxPoly
	ql   kxPoly
	qDeg int
	Y    kxPoly
	ypow []kxPoly // ypow[i] = Y^i mod q^l, extended on demand
}

func (k *kArith) orderBlockYPow(b *kOrderBlock, i int) (kxPoly, bool) {
	for len(b.ypow) <= i {
		prev := b.ypow[len(b.ypow)-1]
		next := k.kxMul(prev, b.Y)
		if next == nil {
			return nil, false
		}
		red, ok := k.kxMod(next, b.ql)
		if !ok {
			return nil, false
		}
		b.ypow = append(b.ypow, red)
	}
	return b.ypow[i], true
}

// buildOrderBlocks Hensel-lifts every block to precision q^l.
func (c *kDivisorSumOrderContext) buildOrderBlocks(l int) ([]kOrderBlock, bool) {
	out := make([]kOrderBlock, 0, len(c.blocks))
	for _, blk := range c.blocks {
		Y, ql, ok := c.k.kHenselLiftBranch(c.ext.MinimalPoly, c.ext.BaseVar, blk.q, blk.r, l)
		if !ok {
			return nil, false
		}
		yred, ok := c.k.kxMod(Y, ql)
		if !ok {
			return nil, false
		}
		out = append(out, kOrderBlock{
			q: blk.q, ql: ql, qDeg: blk.qDeg, Y: yred,
			ypow: []kxPoly{{polynomial.NewRationalOne()}},
		})
	}
	return out, true
}

// conditionRows builds the full K-linear condition matrix of order l over EVERY candidate of the
// span: rows[blockOffset + e][candidate] is the coefficient of x^e in u(x, Y_q) mod q^l, for the
// block's e = 0 .. l·deg(q)−1. The value of b·x^j at the branch is x^j · (b at the branch), so
// each basis element is evaluated once per block and the x-powers are obtained by shifting. For
// l = 1 this is the matrix kDivisorSumLogTermL1Candidates builds candidate by candidate.
func (c *kDivisorSumOrderContext) conditionRows(l int) ([][]*polynomial.RationalFunc, bool) {
	blocks, ok := c.buildOrderBlocks(l)
	if !ok {
		return nil, false
	}
	k := c.k
	xVar := c.ext.BaseVar
	nRows := 0
	for _, b := range blocks {
		nRows += l * b.qDeg
	}
	rows := make([][]*polynomial.RationalFunc, nRows)
	for e := range rows {
		rows[e] = make([]*polynomial.RationalFunc, len(c.cands))
	}
	xMono := kxPoly{polynomial.NewRationalZero(), polynomial.NewRationalOne()}

	// vals[block][bi][j] = x^j · b_bi(x, Y_q) mod q^l, built lazily by bi.
	type key struct{ blk, bi int }
	cache := map[key][]kxPoly{}
	maxJ := 0
	for _, cd := range c.cands {
		if cd.j > maxJ {
			maxJ = cd.j
		}
	}
	valsFor := func(bk, bi int) ([]kxPoly, bool) {
		if v, hit := cache[key{bk, bi}]; hit {
			return v, true
		}
		blk := &blocks[bk]
		rep := c.basisElems[bi].Rep
		// b at the branch: Σ_i b_i(x) · Y^i, every b_i reduced mod q^l.
		acc := kxPoly{}
		add := func(exp int, coeff *polynomial.RationalFunc) bool {
			if coeff == nil || coeff.IsZero() {
				return true
			}
			ci, ok := k.rfToKxModQ(coeff, xVar, blk.ql)
			if !ok {
				return false
			}
			yp, ok := k.orderBlockYPow(blk, exp)
			if !ok {
				return false
			}
			prod := k.kxMul(ci, yp)
			if prod == nil {
				return false
			}
			prod, ok = k.kxMod(prod, blk.ql)
			if !ok {
				return false
			}
			acc = k.kxAdd(acc, prod)
			return acc != nil
		}
		if !add(0, rep.Const) {
			return nil, false
		}
		for t := rep.Head; t != nil; t = t.Next {
			if !add(t.Exp, t.Coeff) {
				return nil, false
			}
		}
		cur, ok := k.kxMod(acc, blk.ql)
		if !ok {
			return nil, false
		}
		vals := make([]kxPoly, maxJ+1)
		for j := 0; j <= maxJ; j++ {
			vals[j] = cur
			if j < maxJ {
				nxt := k.kxMul(cur, xMono)
				if nxt == nil {
					return nil, false
				}
				cur, ok = k.kxMod(nxt, blk.ql)
				if !ok {
					return nil, false
				}
			}
		}
		cache[key{bk, bi}] = vals
		return vals, true
	}

	for ci, cd := range c.cands {
		rowIdx := 0
		for bk := range blocks {
			vals, ok := valsFor(bk, cd.bi)
			if !ok {
				return nil, false
			}
			v := vals[cd.j]
			for e := 0; e < l*blocks[bk].qDeg; e++ {
				rows[rowIdx+e][ci] = k.kxAt(v, e)
			}
			rowIdx += l * blocks[bk].qDeg
		}
	}
	return rows, true
}

// kFiniteDivisorIsExactOrderL reports whether the FINITE divisor of u is exactly l·D_z, given
// that u already vanishes to order >= l along every block.
//
// The degree over K of the finite zero divisor of an integral function is deg_x Norm(u): Trager
// p.277, "the norm of h is a polynomial in X whose degree is the sum of the order of the finite
// zeros of h", weighted by residue degree (a place P over the prime p of K[x] contributes
// d_p·f_{P/p}·v_P(u) = [κ(P):K]·v_P(u)). The blocks alone contribute l·Σ deg(q) = l·dTotal, so
// deg_x Norm(u) = l·dTotal holds iff there is no other finite zero and the orders are exactly l.
// That is NECESSARY and, with the nullspace, SUFFICIENT for div_fin(u) = l·D_z — the analogue of
// kCandidateFiniteDivisorIsExact for a divisor of degree l·dTotal instead of a single place.
//
// Inconclusive cases return exact=true, judged=false (no objection): this is a filter on a search,
// and refusing to judge must not remove a candidate the verifier would have accepted. judged=true
// means the norm degree was computed, so exact is then a proof; the generator of that pole bound
// is unique up to a constant (two functions with the same divisor have a constant quotient, and
// the constant does not change the dlog).
//
// SCOPE LIMIT. Uniqueness is per pole divisor at infinity. The search fixes the pole divisor by the
// per-place bound B of the candidate span, so it finds the generator whose poles are spread
// evenly over the places at infinity. A generator with a different (uneven) pole divisor differs
// from it by a unit of the integral closure, a function whose divisor is supported at infinity
// (on y^3 = 1 + x^3, y − x is one), and is not searched: when only such a generator makes the
// residues at infinity cancel the search declines and the caller keeps its other routes.
func kFiniteDivisorIsExactOrderL(
	u *polynomial.PolyOverField,
	ext *AlgebraicExtension,
	l, dTotal int,
	k *kArith,
) (exact bool, judged bool) {
	if u == nil || ext == nil || l < 1 || dTotal < 1 || k == nil {
		return true, false
	}
	// The norm in K[x] by evaluation and interpolation (k_norm.go, Ferratica-vr98d): the
	// PRS over Q(z)(x) took 50 s for one degree-4 element over a sextic K.
	normPoly, ok := k.normForJudging(u, ext)
	if !ok {
		return true, false // cannot judge (finite poles, or no norm)
	}
	return k.kxDeg(normPoly) == l*dTotal, true
}

// makeOrderTerm turns a generator u of order l into the emitted term Σ_{P(z)=0} (z/l)·log u(z).
//
//   - degree(P) = 1 (a K = Q orbit, i.e. a rational residue): the rational form
//     Coeff = z0/l, Argument = u(z0), ResidueScale = l (so Q-basis consumers rebuild D_c from
//     s·Coeff, see LogTerm.ResidueScale);
//   - otherwise the bare-z RootSum form of the order ladder: the coefficient polynomial's roots
//     are scaled to α/l (CoeffPoly(l·z)) and the argument is rewritten in that variable
//     (substituteZScale), so every consumer of ladder terms handles the result unchanged. For
//     l = 1 this is exactly the term kDivisorSumLogTermL1 emits.
func (c *kDivisorSumOrderContext) makeOrderTerm(combo *polynomial.PolyOverField, l int) (LogTerm, bool) {
	zVar := c.k.zVar
	if c.P.Degree() == 1 {
		z0, ok := rationalRootOfLinear(c.P)
		if !ok || z0.Sign() == 0 {
			return LogTerm{}, false
		}
		z0RF := polynomial.NewRationalConst(z0)
		arg, err := substitutePolyOverFieldRF(combo, zVar, z0RF)
		if err != nil || arg == nil || arg.IsZero() {
			return LogTerm{}, false
		}
		term := LogTerm{
			Coeff:    z0RF.Div(polynomial.NewRationalConst(big.NewRat(int64(l), 1))),
			Argument: NewAlgebraicFunction(arg, c.ext),
		}
		if l > 1 {
			term.ResidueScale = l
		}
		return term, true
	}
	coeffPoly, argPoly := c.P, combo
	if l > 1 {
		scaled, err := substituteZScale(c.P, zVar, int64(l))
		if err != nil || scaled == nil {
			return LogTerm{}, false
		}
		argScaled, err := substituteZScale(combo, zVar, int64(l))
		if err != nil || argScaled == nil {
			return LogTerm{}, false
		}
		coeffPoly, argPoly = scaled, argScaled
	}
	return LogTerm{CoeffPoly: coeffPoly, AlgArgument: argPoly}, true
}

// kStreamNullspace is an incremental Gauss-Jordan elimination over K that consumes the columns of
// a condition matrix one at a time, in a caller-chosen order, and reports each FREE column's
// nullspace vector the moment the column is seen.
//
// It keeps the transformation T (nRows x nRows) with T·M_prefix in reduced row echelon form, so a
// new column c is reduced by w = T·c; if some not-yet-pivoted row has w[r] != 0 the column is a
// pivot (T is updated to keep the form), otherwise it is free and its nullspace vector is
// e_c − Σ_pivots w[row]·e_pivotcol. This is exactly the basis kNullspaceBasis returns for the
// prefix of columns (a free column's vector only involves earlier pivots, and later pivots never
// touch earlier columns), so one pass yields the nullspace of EVERY prefix and a search can stop
// as soon as the answer is known — the per-pole-bound re-elimination it replaces redid the whole
// prefix for every B.
type kStreamNullspace struct {
	k        *kArith
	nRows    int
	T        [][]*polynomial.RationalFunc // nil entry = 0
	pivotRow []int                        // pivot row of the i-th pivot column
	pivotCol []int                        // the i-th pivot column's index in the stream
	rowUsed  []bool
	nCols    int
	nullity  int
}

func newKStreamNullspace(k *kArith, nRows int) *kStreamNullspace {
	T := make([][]*polynomial.RationalFunc, nRows)
	for i := range T {
		T[i] = make([]*polynomial.RationalFunc, nRows)
		T[i][i] = polynomial.NewRationalOne()
	}
	return &kStreamNullspace{k: k, nRows: nRows, T: T, rowUsed: make([]bool, nRows)}
}

// addColumn consumes the next column (entries may be nil = 0). When the column is free it returns
// its nullspace vector as a sparse map from stream column index to K coefficient; ok=false is an
// arithmetic failure (an honest not-found).
func (s *kStreamNullspace) addColumn(col []*polynomial.RationalFunc) (vec map[int]*polynomial.RationalFunc, free, ok bool) {
	k := s.k
	idx := s.nCols
	s.nCols++
	w := make([]*polynomial.RationalFunc, s.nRows)
	for r := 0; r < s.nRows; r++ {
		var acc *polynomial.RationalFunc
		for c := 0; c < s.nRows; c++ {
			t := s.T[r][c]
			if t == nil || c >= len(col) || col[c] == nil || col[c].IsZero() {
				continue
			}
			prod := k.mul(t, col[c])
			if prod == nil {
				return nil, false, false
			}
			if acc == nil {
				acc = prod
			} else if acc = k.add(acc, prod); acc == nil {
				return nil, false, false
			}
		}
		if acc != nil && acc.IsZero() {
			acc = nil
		}
		w[r] = acc
	}
	pivot := -1
	for r := 0; r < s.nRows; r++ {
		if !s.rowUsed[r] && w[r] != nil {
			pivot = r
			break
		}
	}
	if pivot < 0 {
		vec = map[int]*polynomial.RationalFunc{idx: polynomial.NewRationalOne()}
		for i, pr := range s.pivotRow {
			if w[pr] != nil {
				vec[s.pivotCol[i]] = k.red(w[pr].Neg())
			}
		}
		s.nullity++
		return vec, true, true
	}
	inv, err := k.inv(w[pivot])
	if err != nil {
		return nil, false, false
	}
	for c := 0; c < s.nRows; c++ {
		if s.T[pivot][c] == nil {
			continue
		}
		v := k.mul(s.T[pivot][c], inv)
		if v == nil {
			return nil, false, false
		}
		if v.IsZero() {
			v = nil
		}
		s.T[pivot][c] = v
	}
	for r := 0; r < s.nRows; r++ {
		if r == pivot || w[r] == nil {
			continue
		}
		for c := 0; c < s.nRows; c++ {
			if s.T[pivot][c] == nil {
				continue
			}
			prod := k.mul(w[r], s.T[pivot][c])
			if prod == nil {
				return nil, false, false
			}
			var cur *polynomial.RationalFunc
			if s.T[r][c] == nil {
				cur = prod.Neg()
			} else {
				cur = k.sub(s.T[r][c], prod)
			}
			if cur == nil {
				return nil, false, false
			}
			if cur.IsZero() {
				cur = nil
			}
			s.T[r][c] = cur
		}
	}
	s.rowUsed[pivot] = true
	s.pivotRow = append(s.pivotRow, pivot)
	s.pivotCol = append(s.pivotCol, idx)
	return nil, false, true
}

// kOrderSearchOptions selects how search treats its candidates.
type kOrderSearchOptions struct {
	// h and D, with fields, are the exact derivative gate's target; required when RequireVerify.
	h      *AlgebraicFunction
	D      *polynomial.DiffOperator
	fields []*polynomial.DifferentialField
	// RequireVerify accepts a term only after verifyLogPartDerivative reproduces h (standalone
	// mode); otherwise structurally valid candidates are returned for the caller's gate.
	RequireVerify bool
	// ExactDivisor keeps only candidates whose finite divisor is exactly l·D_z (the filter above)
	// and skips nullspaces wider than kOrderWideNullspace. false reproduces the unfiltered
	// order-1 behaviour of kDivisorSumLogTermL1Candidates (the l = 1 equivalence test).
	ExactDivisor bool
	MaxCands     int
}

// kOrderWideNullspace: a nullspace wider than this means the pole bound is above the torsion rung
// and every basis vector carries spurious extra zeros (as in kDivisorSumLogTermL1Candidates).
const kOrderWideNullspace = 4

// combine forms the K-linear combination of the span realizing the nullspace vector vec
// (candidate index -> K coefficient).
func (c *kDivisorSumOrderContext) combine(vec map[int]*polynomial.RationalFunc) *polynomial.PolyOverField {
	var combo *polynomial.PolyOverField
	// Deterministic order: by candidate index.
	idxs := make([]int, 0, len(vec))
	for ci := range vec {
		idxs = append(idxs, ci)
	}
	sort.Ints(idxs)
	for _, ci := range idxs {
		cf := vec[ci]
		if cf == nil || cf.IsZero() {
			continue
		}
		piece := c.cands[ci].fn.Scale(cf).Rep
		if combo == nil {
			combo = piece
		} else {
			combo = combo.Add(piece)
		}
	}
	if combo == nil || combo.IsZero() {
		return nil
	}
	return combo
}

// search runs the order-l construction: for pole bounds B = 1 .. l·dTotal+1 it intersects the
// candidate span with the l·dTotal K-linear conditions and returns the candidates the options
// admit. found=false is an honest not-found. exactSeen reports that a generator whose finite
// divisor was PROVED to be exactly l·D_z existed at this order (and, if found=false, failed the
// exact gate): by uniqueness up to constants every later order that has a generator at all is a
// multiple of this one and repeats the same function, so a caller scanning l = 1, 2, ... stops.
func (c *kDivisorSumOrderContext) search(l int, opt kOrderSearchOptions, work *kWorkBudget) (terms []LogTerm, found, exactSeen bool) {
	// The row cap bounds the new filtered search; the unfiltered mode only exists to reproduce the
	// order-1 divisor sum, which has no such cap.
	if l < 1 || (opt.ExactDivisor && l*c.dTotal > kDivisorSumMaxConditionRows) {
		return nil, false, false
	}
	if opt.MaxCands < 1 {
		opt.MaxCands = 1
	}
	Bmax := l*c.dTotal + 1
	if !work.charge(l * c.dTotal) { // lift + condition rows: cost grows with l·dTotal
		return nil, false, false
	}
	c.ensureCands(Bmax)
	rowsAll, ok := c.conditionRows(l)
	if !ok {
		return nil, false, false
	}
	if !opt.ExactDivisor {
		t, f := c.searchUnfiltered(l, rowsAll, opt, work)
		return t, f, false
	}

	// Stream the columns in order of pole order, so that the nullspace at pole bound B is the
	// span of the vectors of the free columns seen up to weight B (see kStreamNullspace).
	order := make([]int, len(c.cands))
	for i := range order {
		order[i] = i
	}
	weight := func(ci int) int { return -c.cands[ci].val }
	sort.SliceStable(order, func(a, b int) bool { return weight(order[a]) < weight(order[b]) })
	stream := newKStreamNullspace(c.k, len(rowsAll))
	next := 0
	for B := 1; B <= Bmax; B++ {
		if !work.charge(1) {
			return nil, false, false
		}
		var fresh []map[int]*polynomial.RationalFunc
		for next < len(order) && weight(order[next]) <= B {
			col := make([]*polynomial.RationalFunc, len(rowsAll))
			for r := range rowsAll {
				col[r] = rowsAll[r][order[next]]
			}
			vec, free, ok := stream.addColumn(col)
			if !ok {
				return nil, false, false
			}
			if free {
				// Re-key from stream positions to candidate indices.
				keyed := make(map[int]*polynomial.RationalFunc, len(vec))
				for sp, cf := range vec {
					keyed[order[sp]] = cf
				}
				fresh = append(fresh, keyed)
			}
			next++
		}
		if stream.nullity > kOrderWideNullspace {
			// Above the torsion rung: every vector carries spurious extra zeros.
			break
		}
		for _, vec := range fresh {
			combo := c.combine(vec)
			if combo == nil {
				continue
			}
			exact, judged := kFiniteDivisorIsExactOrderL(combo, c.ext, l, c.dTotal, c.k)
			if !exact {
				continue
			}
			term, ok := c.makeOrderTerm(combo, l)
			if !ok {
				continue
			}
			if !opt.RequireVerify {
				// A proved-exact generator is unique up to a constant: more candidates at a wider
				// pole bound would only repeat it.
				terms = append(terms, term)
				if judged || len(terms) >= opt.MaxCands {
					return terms, true, judged
				}
				continue
			}
			if !work.charge(kWorkVerifyCost) {
				return nil, false, judged
			}
			verified, _, verr := verifyLogPartDerivative(opt.h, []LogTerm{term}, c.basis, opt.D, opt.fields...)
			if verr == nil && verified {
				return []LogTerm{term}, true, judged
			}
			if judged {
				// The unique generator of div = l·D_z − poles failed the exact gate.
				return nil, false, true
			}
		}
	}
	if len(terms) > 0 {
		return terms, true, false
	}
	return nil, false, false
}

// searchUnfiltered is the order-1 divisor sum's search loop (kDivisorSumLogTermL1Candidates)
// transplanted onto the order-l conditions: per pole bound B it re-solves the nullspace of the
// admitted columns and returns every structurally valid vector. With l = 1 it is that function
// verbatim (the equivalence test checks this); it is kept so the claim stays checkable.
func (c *kDivisorSumOrderContext) searchUnfiltered(l int, rowsAll [][]*polynomial.RationalFunc, opt kOrderSearchOptions, work *kWorkBudget) ([]LogTerm, bool) {
	Bmax := l*c.dTotal + 1
	var collected []LogTerm
	for B := 1; B <= Bmax; B++ {
		if !work.charge(1) {
			return nil, false
		}
		sel := c.selectCands(B)
		if len(sel) == 0 {
			continue
		}
		rows := make([][]*polynomial.RationalFunc, len(rowsAll))
		for r := range rowsAll {
			rows[r] = make([]*polynomial.RationalFunc, len(sel))
			for ci, idx := range sel {
				rows[r][ci] = rowsAll[r][idx]
			}
		}
		null, nerr := kNullspaceBasis(rows, len(sel), c.k)
		if nerr != nil || len(null) == 0 {
			continue
		}
		if opt.RequireVerify && len(null) > kOrderWideNullspace {
			continue
		}
		for _, vec := range null {
			keyed := make(map[int]*polynomial.RationalFunc, len(vec))
			for i, cf := range vec {
				keyed[sel[i]] = cf
			}
			combo := c.combine(keyed)
			if combo == nil {
				continue
			}
			term, ok := c.makeOrderTerm(combo, l)
			if !ok {
				continue
			}
			if !opt.RequireVerify {
				collected = append(collected, term)
				if len(collected) >= opt.MaxCands {
					return collected, true
				}
				continue
			}
			if !work.charge(kWorkVerifyCost) {
				return nil, false
			}
			verified, _, verr := verifyLogPartDerivative(opt.h, []LogTerm{term}, c.basis, opt.D, opt.fields...)
			if verr == nil && verified {
				return []LogTerm{term}, true
			}
		}
	}
	if len(collected) > 0 {
		return collected, true
	}
	return nil, false
}

// kDivisorSumLogTermOrderLCandidates is the order-l generalization of
// kDivisorSumLogTermL1Candidates: it searches for u with div(u) = l·D_z − (poles at infinity) over
// the FULL residue-z divisor D_z of the orbit P (all branch blocks, nonlinear primes included) and
// returns the terms Σ_{P(z)=0} (z/l)·log u(z). In standalone mode (requireVerify) a term is
// returned only after exact trace verification against h; in candidate mode the structurally
// valid terms are returned for the caller's assembled-sum verification.
//
// exactDivisor=false reproduces kDivisorSumLogTermL1Candidates at l = 1 verbatim (same blocks,
// same span, same conditions, no divisor filter); exactDivisor=true additionally requires the
// finite divisor to be exactly l·D_z.
func kDivisorSumLogTermOrderLCandidates(
	P *polynomial.PolyOverField,
	A *AlgebraicFunction,
	DPrime *polynomial.PolyOverField,
	den *polynomial.PolyOverField,
	h *AlgebraicFunction,
	basis *IntegralBasis,
	D *polynomial.DiffOperator,
	work *kWorkBudget,
	requireVerify bool,
	l int,
	maxCands int,
	exactDivisor bool,
	fields ...*polynomial.DifferentialField,
) ([]LogTerm, bool) {
	if requireVerify && h == nil {
		return nil, false
	}
	ctx, ok := newKDivisorSumOrderContext(P, A, DPrime, den, basis)
	if !ok {
		return nil, false
	}
	terms, found, _ := ctx.search(l, kOrderSearchOptions{
		h: h, D: D, fields: fields, RequireVerify: requireVerify,
		ExactDivisor: exactDivisor, MaxCands: maxCands,
	}, work)
	return terms, found
}

// orderCap is the largest order tried for an orbit: kDivisorSumMaxOrder, further
// limited so that l·dTotal stays within kDivisorSumMaxConditionRows (CLAUDE.md §7 guardrails).
func (c *kDivisorSumOrderContext) orderCap() int {
	capL := kDivisorSumMaxOrder
	if byRows := kDivisorSumMaxConditionRows / c.dTotal; byRows < capL {
		capL = byRows
	}
	return capL
}

// kDivisorSumOrderLogTerm finds, for the orbit P, the smallest order l in [minL, maxL] (maxL <= 0
// means the cap of orderCap) for which an exact order-l generator exists, and returns the term
// Σ (z/l)·log u together with l. The generator of the smallest order is the one that matters: a
// generator of order m·l is the m-th power of it and gives the same dlog sum.
//
// requireVerify=true is the standalone mode (the orbit is the sole nonzero-residue orbit and h is
// the whole log part): the term is returned only after exact verification. requireVerify=false
// returns the candidate for the caller's assembled-sum verification.
func kDivisorSumOrderLogTerm(
	P *polynomial.PolyOverField,
	A *AlgebraicFunction,
	DPrime *polynomial.PolyOverField,
	den *polynomial.PolyOverField,
	h *AlgebraicFunction,
	basis *IntegralBasis,
	D *polynomial.DiffOperator,
	work *kWorkBudget,
	requireVerify bool,
	minL, maxL int,
	fields ...*polynomial.DifferentialField,
) (*LogTerm, int, bool) {
	if requireVerify && h == nil {
		return nil, 0, false
	}
	ctx, ok := newKDivisorSumOrderContext(P, A, DPrime, den, basis)
	if !ok {
		mrlDebugf("order-l divisor sum: no branch blocks for the orbit %s (out of scope)", P.String())
		return nil, 0, false
	}
	if minL < 1 {
		minL = 1
	}
	if maxL <= 0 || maxL > ctx.orderCap() {
		maxL = ctx.orderCap()
	}
	for l := minL; l <= maxL; l++ {
		terms, found, exactSeen := ctx.search(l, kOrderSearchOptions{
			h: h, D: D, fields: fields, RequireVerify: requireVerify,
			ExactDivisor: true, MaxCands: 1,
		}, work)
		mrlDebugf("order-l divisor sum: orbit %s, %d block(s), dTotal=%d, l=%d -> found=%v exactGenerator=%v", P.String(), len(ctx.blocks), ctx.dTotal, l, found, exactSeen)
		if found && len(terms) > 0 {
			return &terms[0], l, true
		}
		if exactSeen {
			// l·D_z is principal at this order but the generator's dlog sum is not the integrand
			// (a nonzero holomorphic / second-kind remainder, or residues at the wrong places):
			// every larger order with a generator repeats it, so there is nothing more to find.
			break
		}
		if work != nil && work.remaining <= 0 {
			break // structural budget exhausted: honest not-found
		}
	}
	return nil, 0, false
}

// kReducedOrbitLogPart builds the minimal log part of an integrand whose nonzero residues fall in
// SEVERAL orbits: one term per orbit, each over the orbit's own field, assembled and then verified
// as a SUM by the exact derivative gate. (Ferratica-8nqp; wired into mixedOrbitLatticeRescue.)
//
// Each orbit's term Σ (z/l_j)·log u_j needs div(u_j) = l_j·D_z, which the per-orbit search finds
// whenever D_z is torsion by itself. The orbits of a residue LATTICE (Schultz §2-4) can couple —
// only a combination of the divisors may be torsion — and then some orbit has no generator of any
// order; that is a decline (ok=false), not a verdict, and the caller keeps the lattice pipeline.
// The nonzero orbits are processed in the order of factors; the zero residue carries no log.
//
// A VERIFIED MISMATCH IS COMPLETED AT INFINITY (Ferratica-nxwwc). The generators have poles
// at the places over x = ∞ and a dlog has a residue wherever its argument has a zero or a pole
// (Trager Ch.5 §5.1, printed p.272), so the assembled sum can be exactly right at every finite
// place and still differ from f at infinity. When the exact gate reports a MISMATCH — not merely
// "could not decide" — the sum plus the infinity-divisor block of its remainder is tried before
// declining (kCompleteOrbitCandidateAtInfinity), so the returned list may carry ONE extra term at
// the end: a RootSum over z^3 − 1 whose argument is the line L + z^2·y. It is accepted only by the
// same exact gate; a remainder with a holomorphic part, a pole of order >= 2 at infinity, or a curve
// other than y^3 = cubic declines exactly as before.
//
// proof is the exact-derivative capability of the returned list (non-nil iff ok): of the per-orbit
// sum alone, or of the sum together with the infinity block.
func kReducedOrbitLogPart(
	f *AlgebraicFunction,
	factors []*polynomial.PolyOverField,
	A *AlgebraicFunction,
	DPrime, den *polynomial.PolyOverField,
	basis *IntegralBasis,
	D *polynomial.DiffOperator,
	field *polynomial.DifferentialField,
) ([]LogTerm, *verifiedLogPart, bool) {
	if f == nil || basis == nil || basis.Extension == nil {
		return nil, nil, false
	}
	var orbits []*polynomial.PolyOverField
	for _, g := range factors {
		if g == nil || g.Degree() < 1 {
			continue
		}
		if g.Degree() == 1 && (g.Const == nil || g.Const.IsZero()) {
			continue // the zero residue
		}
		if containsAssociate(orbits, g) {
			continue
		}
		orbits = append(orbits, g)
	}
	if len(orbits) == 0 {
		return nil, nil, false
	}
	work := newKWorkBudget(kStructuralWorkAllowance(basis) * len(orbits))
	terms := make([]LogTerm, 0, len(orbits))
	for _, g := range orbits {
		term, l, ok := kDivisorSumOrderLogTerm(g, A, DPrime, den, f, basis, D, work, false, 1, 0, field)
		if !ok || term == nil {
			mrlDebugf("reduced per-orbit log part: no exact generator for the orbit %s", g.String())
			return nil, nil, false
		}
		mrlDebugf("reduced per-orbit log part: orbit %s has an exact generator at order l=%d", g.String(), l)
		terms = append(terms, *term)
	}
	proof, verified, mismatch, verr := certifyLogPartDerivative(f, terms, basis, D, field)
	if verr == nil && verified && proof != nil {
		return terms, proof, true
	}
	mrlDebugf("reduced per-orbit log part: the assembled sum does not verify (verified=%v mismatch=%v err=%v)", verified, mismatch, verr)
	// Only an EXACT mismatch is completed: an undecided gate says nothing about the remainder.
	if verr != nil || !mismatch {
		return nil, nil, false
	}
	if all, cproof, ok := kCompleteOrbitCandidateAtInfinity(f, terms, orbits[0].Var, basis, D, field); ok {
		mrlDebugf("reduced per-orbit log part: completed by the infinity-divisor block of the remainder (%d terms)", len(all))
		return all, cproof, true
	}
	return nil, nil, false
}

// kCompleteOrbitCandidateAtInfinity completes a per-orbit candidate that is a verified mismatch by
// the infinity-divisor block of its remainder and returns candidate + block together with the
// exact-proof capability of the SUM (Ferratica-nxwwc). (nil, nil, false) is a decline, never
// a verdict: the caller carries on to the residue-lattice pipeline.
//
// WHY THE REMAINDER LIVES AT INFINITY. cand reproduces every residue at the finite places: each
// generator is searched with finite divisor l·D_z (kFiniteDivisorIsExactOrderL), and the residue of
// a logarithmic differential at a place is the order of its argument there (Trager Ch.5 §5.1,
// printed p.272, Trager/images/Chapter 5/page_271.png). The same fact is why cand is wrong
// ELSEWHERE: a generator is not a unit at infinity, so dS has residues at the places over x = ∞,
// those of the generators' poles, and they are not f's. The remainder
//
//	delta = f − dS
//
// therefore has no residue at any finite place; f has at most simple poles there (it is the
// Hermite remainder) and so does a dlog, so delta is regular at every finite place and its whole
// logarithmic part is at infinity. Its three residues there sum to zero by the residue theorem
// (Stichtenoth Cor 4.3.3, p.171, over Q̄) because delta has none at the finite places, which is
// exactly the balance condition cubicInfinityResidueLogTermCandidate checks for itself and declines
// on, so nothing here asserts it. The same function declines a pole of order >= 2 at infinity. Were
// a finite residue of cand wrong after all, delta would keep a finite pole and the gate below
// would reject the sum.
//
// THE CONSTRUCTION IS TRAGER'S ONE DIVISOR PER BASIS ELEMENT. Trager Ch.5 §5.3 (printed p.278)
// attaches to each basis element b_i the divisor D_i = ∏ P_j^{c_ij} over the places P_j where the
// integrand has residue r_j — ALL places, the ones over infinity included — and (p.276) takes the
// minimum principal multiple of it as the scaling of the candidate coefficient. cand + block is that
// log part with the generator of l·D_i written as a product of two factors: the finite generator
// u(z) of this file, which cuts out the finite part of the divisor and has poles at infinity, and
// the infinity generator, the lines L + z^2·y of the block, which the block combines so that all
// of its residues are at infinity. The first factor is searched and the second is written down in
// closed form, instead of one function with poles at every place being searched for.
//
// ACCEPTANCE IS THE EXACT GATE ONLY. cand + block is a CANDIDATE and is returned only after
// certifyLogPartDerivative reproduces f. A remainder with a nonzero first-kind (holomorphic) part
// has no logarithmic part at all, the block cannot cancel it, and the gate rejects the sum — that is
// the negative control of the unit test, whose integral is not elementary. A decline says nothing
// about elementarity; only a certificate does.
//
// SCOPE: y^3 = cubic (cubicInfinityModelRadicand), the only model the infinity construction exists
// for, and f must be bound to basis.Extension (AlgebraicFunction.Add panics on a pointer mismatch).
func kCompleteOrbitCandidateAtInfinity(
	f *AlgebraicFunction,
	cand []LogTerm,
	zVar string,
	basis *IntegralBasis,
	D *polynomial.DiffOperator,
	field *polynomial.DifferentialField,
) ([]LogTerm, *verifiedLogPart, bool) {
	if f == nil || f.Rep == nil || basis == nil || basis.Extension == nil || D == nil ||
		zVar == "" || len(cand) == 0 {
		return nil, nil, false
	}
	// Add panics on an extension pointer mismatch, and this is the only place in the reduced form
	// that adds a function built from the BASIS to f: a decline rather than a repair.
	if f.Extension != basis.Extension {
		return nil, nil, false
	}
	// The cheap structural precondition of the infinity construction, checked before any derivative
	// is computed so that integrands it cannot serve pay nothing.
	if _, okModel := cubicInfinityModelRadicand(basis); !okModel {
		return nil, nil, false
	}

	dS := NewAlgebraicFunction(polynomial.NewPolyOverFieldZero(), basis.Extension)
	for ti, term := range cand {
		d, ok, derr := logTermDerivativeVia(term, basis, D, field)
		if derr != nil || !ok || d == nil || d.Rep == nil || d.Extension != basis.Extension {
			mrlDebugf("infinity completion: candidate term %d/%d not differentiable (ok=%v err=%v)", ti+1, len(cand), ok, derr)
			return nil, nil, false
		}
		dS = dS.Add(d)
	}
	delta := f.Add(dS.Scale(polynomial.NewRationalConst(big.NewRat(-1, 1))))
	if delta == nil || delta.Rep == nil {
		return nil, nil, false
	}

	infTerm, okInf := cubicInfinityResidueLogTermCandidate(delta, basis, zVar)
	if !okInf || infTerm == nil {
		mrlDebugf("infinity completion: the remainder has no infinity-divisor block (no residue at infinity, a higher-order pole there, or an unbalanced set of residues)")
		return nil, nil, false
	}
	all := make([]LogTerm, 0, len(cand)+1)
	all = append(all, cand...)
	all = append(all, *infTerm)
	proof, verified, _, verr := certifyLogPartDerivative(f, all, basis, D, field)
	if verr != nil || !verified || proof == nil {
		mrlDebugf("infinity completion: candidate + infinity block does not verify (verified=%v err=%v)", verified, verr)
		return nil, nil, false
	}
	return all, proof, true
}
