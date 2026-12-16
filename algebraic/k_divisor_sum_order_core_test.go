package algebraic

import (
	"errors"
	"math/big"
	"strings"
	"testing"

	"ferratica/polynomial"
)

// Core-level tests for the order-l divisor sum (Ferratica-8nqp, k_divisor_sum_order.go).
// The end-to-end tests, which go through polynomial.IntegrateString, are in
// k_divisor_sum_order_test.go.
//
// The family is the one of multi_place_generators.go: y / ((c + d x^3)(a + b x^3)) on
// y^3 = a + b x^3 with ad = 2bc, whose residue orbit P = z^3 - 2/(27 a b c^3) has its places over
// c + d x^3, a linear and a QUADRATIC prime of K[x] when the root of c + d x^3 lies in K. The
// residue divisor is 2-torsion, so the generator sits at order l = 2.

// orderFixture is the c557 family member plus the residue orbit of degree >= 2 (the cubic orbit).
func orderFixture(t *testing.T, a, b, c, d int64) (*lbk5Fixture, *polynomial.PolyOverField) {
	t.Helper()
	fx := c557Family(t, a, b, c, d)
	factors, err := factorResiduePolynomial(fx.Rz, fx.field)
	if err != nil {
		t.Fatalf("factor R(z): %v", err)
	}
	var orbit *polynomial.PolyOverField
	for _, f := range factors {
		if f.Degree() >= 2 {
			orbit = f
		}
	}
	if orbit == nil {
		t.Fatalf("R(z) = %s has no orbit of degree >= 2", fx.Rz.String())
	}
	return fx, orbit
}

func orderContext(t *testing.T, fx *lbk5Fixture, P *polynomial.PolyOverField) *kDivisorSumOrderContext {
	t.Helper()
	ctx, ok := newKDivisorSumOrderContext(P, fx.A, fx.DPrime, fx.den, fx.basis)
	if !ok {
		t.Fatalf("no residue branch blocks for the orbit %s", P.String())
	}
	return ctx
}

// TestKDivisorSumOrder_HenselLiftSatisfiesTheCurve: Y_q mod q^l satisfies F(x, Y_q) ≡ 0 (mod q^l)
// and Y_q ≡ r_q (mod q), checked here independently of the lift's own self-check by cubing Y_q with
// plain kxMul and comparing with M(x) = a + b x^3 built from the integers; and the lifts are
// COHERENT: Y_{l+1} ≡ Y_l (mod q^l), which is the uniqueness half of Modern Computer Algebra
// Theorem 9.27. The family has a linear and a quadratic block, so both a degree-1 and a degree-2
// modulus q are covered.
func TestKDivisorSumOrder_HenselLiftSatisfiesTheCurve(t *testing.T) {
	for _, m := range [][4]int64{{1, 1, 1, 2}, {1, 8, 1, 16}} {
		m := m
		t.Run(c557Name(m), func(t *testing.T) {
			fx, P := orderFixture(t, m[0], m[1], m[2], m[3])
			ctx := orderContext(t, fx, P)
			k := ctx.k
			// M(x) = a + b x^3 as a kxPoly.
			M := kxPoly{
				polynomial.NewRationalConst(big.NewRat(m[0], 1)), polynomial.NewRationalZero(),
				polynomial.NewRationalZero(), polynomial.NewRationalConst(big.NewRat(m[1], 1)),
			}
			degs := map[int]bool{}
			for bi, blk := range ctx.blocks {
				degs[blk.qDeg] = true
				var prev kxPoly
				for l := 1; l <= 6; l++ {
					Y, ql, ok := k.kHenselLiftBranch(ctx.ext.MinimalPoly, ctx.ext.BaseVar, blk.q, blk.r, l)
					if !ok {
						t.Fatalf("block %d (deg q = %d): lift to l=%d declined", bi, blk.qDeg, l)
					}
					// Y^3 - M ≡ 0 mod q^l.
					cube := k.kxMul(Y, k.kxMul(Y, Y))
					diff := k.kxAdd(cube, k.kxScale(M, polynomial.NewRationalConst(big.NewRat(-1, 1))))
					red, ok := k.kxMod(diff, ql)
					if !ok || k.kxDeg(red) >= 0 {
						t.Fatalf("block %d: Y^3 - M is not 0 mod q^%d (remainder degree %d)", bi, l, k.kxDeg(red))
					}
					// Y ≡ r mod q.
					d0, _ := k.kxMod(k.kxAdd(Y, k.kxScale(blk.r, polynomial.NewRationalConst(big.NewRat(-1, 1)))), blk.q)
					if k.kxDeg(d0) >= 0 {
						t.Fatalf("block %d: Y_%d is not r mod q", bi, l)
					}
					// Coherence with the previous lift: Y_l ≡ Y_{l-1} mod q^{l-1}.
					if prev != nil {
						qPrev := k.kxPowFull(blk.q, l-1)
						dd, _ := k.kxMod(k.kxAdd(Y, k.kxScale(prev, polynomial.NewRationalConst(big.NewRat(-1, 1)))), qPrev)
						if k.kxDeg(dd) >= 0 {
							t.Fatalf("block %d: Y_%d is not congruent to Y_%d mod q^%d (the lift is not unique)", bi, l, l-1, l-1)
						}
					}
					prev = Y
				}
			}
			if !degs[1] || !degs[2] {
				t.Fatalf("the fixture should have a linear and a quadratic block, got degrees %v", degs)
			}
		})
	}
}

// TestKDivisorSumOrder_HenselLiftDeclinesARamifiedBranch: on y^3 = x the branch above q = x is
// y ≡ 0, where F_y = 3 y^2 ≡ 0 (mod x): there is no inverse to apply Newton's iteration with. The
// lift to l = 1 is the identity and needs none; for l >= 2 it must decline (Ferratica-nkjc's
// territory), and a SIMPLE branch of the same curve must not.
func TestKDivisorSumOrder_HenselLiftDeclinesARamifiedBranch(t *testing.T) {
	x := polynomial.NewPolyVar("x")
	ext := lbk5Extension(x, 3) // y^3 = x
	k := &kArith{P: polynomial.NewPolyOverFieldMonomial("z", polynomial.NewRationalOne(), 1).
		Add(polynomial.NewPolyOverFieldConst(polynomial.NewRationalConst(big.NewRat(-1, 1)))), zVar: "z"}
	one := polynomial.NewRationalOne()
	zero := polynomial.NewRationalZero()
	qx := kxPoly{zero, one} // x
	r0 := kxPoly{}          // y ≡ 0
	if _, _, ok := k.kHenselLiftBranch(ext.MinimalPoly, "x", qx, r0, 1); !ok {
		t.Fatalf("l = 1 needs no lifting and must return the branch itself")
	}
	if _, _, ok := k.kHenselLiftBranch(ext.MinimalPoly, "x", qx, r0, 2); ok {
		t.Fatalf("a ramified branch (F_y ≡ 0 mod q) must decline at l = 2")
	}
	// y^3 = x - 1 above x = 1 (q = x - 1): the branch y ≡ 0 is ramified too, but above x = 0 the
	// point (0, -1) is simple, and the lift must reproduce y = (x - 1)^(1/3) = -1 + x/3 + ... .
	xm1 := x.Sub(polynomial.NewPolyConst(big.NewRat(1, 1)))
	ext2 := lbk5Extension(xm1, 3)
	rm1 := kxPoly{polynomial.NewRationalConst(big.NewRat(-1, 1))}
	Y, ql, ok := k.kHenselLiftBranch(ext2.MinimalPoly, "x", qx, rm1, 3)
	if !ok {
		t.Fatalf("a simple branch must lift")
	}
	// Expected: the cube root of x - 1 through x^2: -1 + x/3 + x^2/9 (since (-1+u)^3 = -1+3u-3u^2+u^3
	// with u = x/3 + x^2/9 + c x^3.. matches x - 1 to O(x^3)).
	want := kxPoly{
		polynomial.NewRationalConst(big.NewRat(-1, 1)),
		polynomial.NewRationalConst(big.NewRat(1, 3)),
		polynomial.NewRationalConst(big.NewRat(1, 9)),
	}
	diff := k.kxAdd(Y, k.kxScale(want, polynomial.NewRationalConst(big.NewRat(-1, 1))))
	red, _ := k.kxMod(diff, ql)
	if k.kxDeg(red) >= 0 {
		t.Fatalf("Y = %v differs from -1 + x/3 + x^2/9 modulo x^3", Y)
	}
}

// l1Rows recomputes, candidate by candidate and block by block, the K-linear vanishing conditions
// of the ORDER-1 divisor sum exactly as kDivisorSumLogTermL1Candidates does (Horner evaluation of
// u(x, y) at y = r_q in K[x]/(q), reading off the coefficients of x^e, e < deg q).
func l1Rows(t *testing.T, ctx *kDivisorSumOrderContext) [][]*polynomial.RationalFunc {
	t.Helper()
	k := ctx.k
	dTotal := ctx.dTotal
	rows := make([][]*polynomial.RationalFunc, dTotal)
	for e := range rows {
		rows[e] = make([]*polynomial.RationalFunc, len(ctx.cands))
	}
	for i, cd := range ctx.cands {
		rowIdx := 0
		for _, blk := range ctx.blocks {
			uq, ok := k.pofYToKyModQ(cd.fn.Rep, ctx.ext.BaseVar, blk.q)
			if !ok {
				t.Fatalf("pofYToKyModQ failed")
			}
			val := kxPoly{}
			for d := k.kyDeg(uq); d >= 0; d-- {
				prod := k.kxMul(val, blk.r)
				prod, _ = k.kxMod(prod, blk.q)
				val = k.kxAdd(prod, uq[d])
			}
			for e := 0; e < blk.qDeg; e++ {
				rows[rowIdx+e][i] = k.kxAt(val, e)
			}
			rowIdx += blk.qDeg
		}
	}
	return rows
}

// TestKDivisorSumOrder_OrderOneIsTheOrderOneDivisorSum: at l = 1 the Hensel lift is the identity
// and the conditions are EXACTLY those of kDivisorSumLogTermL1Candidates, so the whole search
// (unfiltered mode) returns the same candidates in the same order. Checked on two fixtures: the
// condition matrices entry by entry, and the candidate lists of both functions term by term.
func TestKDivisorSumOrder_OrderOneIsTheOrderOneDivisorSum(t *testing.T) {
	type fixture struct {
		name string
		fx   *lbk5Fixture
		P    *polynomial.PolyOverField
	}
	var fixtures []fixture
	{
		fx, P := orderFixture(t, 1, 1, 1, 2)
		fixtures = append(fixtures, fixture{"c557 (1,1,1,2)", fx, P})
	}
	{
		fx := lbk5Cubic(t, 2, false)
		factors, err := factorResiduePolynomial(fx.Rz, fx.field)
		if err != nil {
			t.Fatal(err)
		}
		for _, f := range factors {
			if f.Degree() >= 2 {
				fixtures = append(fixtures, fixture{"(1+x^3)^(1/3)/(1+2x^3)^2", fx, f})
			}
		}
	}
	for _, fxt := range fixtures {
		fxt := fxt
		t.Run(fxt.name, func(t *testing.T) {
			ctx := orderContext(t, fxt.fx, fxt.P)
			k := ctx.k

			// (1) the condition matrices agree entry by entry.
			ctx.ensureCands(ctx.dTotal + 1)
			mine, ok := ctx.conditionRows(1)
			if !ok {
				t.Fatalf("conditionRows(1) failed")
			}
			theirs := l1Rows(t, ctx)
			if len(mine) != len(theirs) {
				t.Fatalf("row count %d vs %d", len(mine), len(theirs))
			}
			nonzero := 0
			for r := range mine {
				for c := range mine[r] {
					if !k.isZero(k.sub(k.red(mine[r][c]), k.red(theirs[r][c]))) {
						t.Fatalf("condition [%d][%d] differs: %v vs %v", r, c, mine[r][c], theirs[r][c])
					}
					if !k.isZero(mine[r][c]) {
						nonzero++
					}
				}
			}
			if nonzero == 0 {
				t.Fatalf("the condition matrix is identically zero: the comparison is vacuous")
			}

			// (2) the candidate lists agree term by term (candidate mode, unfiltered).
			theirTerms, _ := kDivisorSumLogTermL1Candidates(fxt.P, fxt.fx.A, fxt.fx.DPrime, fxt.fx.den, fxt.fx.h,
				fxt.fx.basis, fxt.fx.D, newKWorkBudget(100000), false, 1000, fxt.fx.field)
			myTerms, _ := kDivisorSumLogTermOrderLCandidates(fxt.P, fxt.fx.A, fxt.fx.DPrime, fxt.fx.den, fxt.fx.h,
				fxt.fx.basis, fxt.fx.D, newKWorkBudget(100000), false, 1, 1000, false, fxt.fx.field)
			if len(theirTerms) == 0 {
				t.Fatalf("the order-1 divisor sum produced no candidates: the comparison is vacuous")
			}
			if len(theirTerms) != len(myTerms) {
				t.Fatalf("%d order-1 candidates vs %d order-l(l=1) candidates", len(theirTerms), len(myTerms))
			}
			for i := range theirTerms {
				a, b := c557TermString(theirTerms[i]), c557TermString(myTerms[i])
				if a != b {
					t.Fatalf("candidate %d differs:\n  L1:      %s\n  order-l: %s", i, a, b)
				}
			}
			t.Logf("%d candidates identical", len(theirTerms))
		})
	}
}

// TestKDivisorSumOrder_FindsTheOrderTwoGeneratorOverANonlinearPrime: for ad = 2bc the generator of
// the residue divisor is u = x·y − w with div(u) = 2·D_w − 2·(places at infinity): nothing at
// order 1, the generator at order 2, over the FULL divisor (a linear block AND a quadratic one),
// and in standalone mode it passes the exact derivative gate, returning ONE term over the
// degree-3 orbit whose argument is linear in y.
func TestKDivisorSumOrder_FindsTheOrderTwoGeneratorOverANonlinearPrime(t *testing.T) {
	for _, m := range [][4]int64{{1, 1, 1, 2}, {1, 8, 1, 16}, {1, 1, 2, 4}} {
		m := m
		t.Run(c557Name(m), func(t *testing.T) {
			fx, P := orderFixture(t, m[0], m[1], m[2], m[3])
			ctx := orderContext(t, fx, P)
			sawQuadratic := false
			for _, b := range ctx.blocks {
				if b.qDeg >= 2 {
					sawQuadratic = true
				}
			}
			if !sawQuadratic || ctx.dTotal != 3 {
				t.Fatalf("expected a nonlinear block and dTotal = 3, got dTotal=%d", ctx.dTotal)
			}
			if _, found, _ := ctx.search(1, kOrderSearchOptions{ExactDivisor: true, MaxCands: 1}, newKWorkBudget(100000)); found {
				t.Fatalf("an exact order-1 generator exists, but the residue divisor is not principal")
			}
			term, l, ok := kDivisorSumOrderLogTerm(P, fx.A, fx.DPrime, fx.den, fx.h, fx.basis, fx.D,
				newKWorkBudget(kStructuralWorkAllowance(fx.basis)), true, 1, 0, fx.field)
			if !ok || term == nil {
				t.Fatalf("no verified generator found")
			}
			if l != 2 {
				t.Fatalf("generator order l = %d, want 2", l)
			}
			if term.CoeffPoly == nil || term.CoeffPoly.Degree() != 3 {
				t.Fatalf("want ONE RootSum over a degree-3 polynomial, got %s", c557TermString(*term))
			}
			arg := term.AlgArgument.String()
			if !strings.Contains(arg, "x*y") || strings.Contains(arg, "y^2") {
				t.Fatalf("argument %q is not x*y + const*z", arg)
			}
			t.Logf("l = %d: %s", l, c557TermString(*term))
			// The exact gate agrees independently of the search's own call.
			verified, mismatch, err := verifyLogPartDerivative(fx.h, []LogTerm{*term}, fx.basis, fx.D, fx.field)
			if err != nil || !verified || mismatch {
				t.Fatalf("exact derivative gate: verified=%v mismatch=%v err=%v", verified, mismatch, err)
			}
		})
	}
}

// TestKDivisorSumOrder_HigherOrderGenerator: a divisor whose torsion order is above 2 must be found
// too (the order is NOT hard-wired to the l = 2 of the ad = 2bc family). 1/((1+x)(1-x^3)^(1/3)) on
// y^3 = 1 - x^3 is y^2/((1+x)(1-x^3)); its orbit 2z^3 - 1 sits over the rational prime x + 1 and the
// generator found is the l = 6 one, which the exact derivative gate accepts. The single-place
// ladder is capped at order 2 on this basis by kLadderRungCapForAllowance, so this is also the
// order-l machinery reaching further than the ladder.
func TestKDivisorSumOrder_HigherOrderGenerator(t *testing.T) {
	x := polynomial.NewPolyVar("x")
	one := polynomial.NewPolyConst(big.NewRat(1, 1))
	M := one.Sub(x.Mul(x).Mul(x))
	den := x.Add(one).Mul(M)
	fx := lbk5Curve(t, M, 3, one, 2, den)
	if !fx.infinityIsZero {
		t.Fatalf("residues at infinity are not provably zero for this fixture")
	}
	factors, err := factorResiduePolynomial(fx.Rz, fx.field)
	if err != nil {
		t.Fatal(err)
	}
	var orbit *polynomial.PolyOverField
	for _, f := range factors {
		if f.Degree() >= 2 {
			orbit = f
		}
	}
	if orbit == nil {
		t.Fatalf("R(z) = %s has no orbit of degree >= 2", fx.Rz.String())
	}
	term, l, ok := kDivisorSumOrderLogTerm(orbit, fx.A, fx.DPrime, fx.den, fx.h, fx.basis, fx.D,
		newKWorkBudget(kStructuralWorkAllowance(fx.basis)), true, 1, 0, fx.field)
	if !ok || term == nil {
		t.Fatalf("no verified generator for the orbit %s", orbit.String())
	}
	if l < 3 {
		t.Fatalf("expected a generator of order above the ladder's cap of 2, got l = %d", l)
	}
	t.Logf("orbit %s: l = %d, %s", orbit.String(), l, c557TermString(*term))
	verified, mismatch, err := verifyLogPartDerivative(fx.h, []LogTerm{*term}, fx.basis, fx.D, fx.field)
	if err != nil || !verified || mismatch {
		t.Fatalf("exact derivative gate: verified=%v mismatch=%v err=%v", verified, mismatch, err)
	}
}

// TestKDivisorSumOrder_AWrongButStructurallyValidCandidateFailsTheGate: for
// (1+x^3)^(1/3)/(1+2x^3)^2 the residue divisor IS 2-torsion, so an exact order-2 generator exists
// structurally, but the integral is NOT elementary (its holomorphic remainder is nonzero,
// holomorphic_remainder_certificate.go). The generator's dlog sum is not the integrand, so the
// standalone search must return nothing, and must stop at that order instead of scanning the
// multiples (the same function again) up to the cap.
func TestKDivisorSumOrder_AWrongButStructurallyValidCandidateFailsTheGate(t *testing.T) {
	fx := lbk5Cubic(t, 2, false)
	factors, err := factorResiduePolynomial(fx.Rz, fx.field)
	if err != nil {
		t.Fatal(err)
	}
	var orbit *polynomial.PolyOverField
	for _, f := range factors {
		if f.Degree() >= 2 {
			orbit = f
		}
	}
	if orbit == nil {
		t.Fatalf("no orbit of degree >= 2 in R(z) = %s", fx.Rz.String())
	}
	ctx := orderContext(t, fx, orbit)

	// Structurally: an exact generator exists at l = 2 (candidate mode, no gate).
	terms, found, exactSeen := ctx.search(2, kOrderSearchOptions{ExactDivisor: true, MaxCands: 1}, newKWorkBudget(100000))
	if !found || len(terms) == 0 || !exactSeen {
		t.Fatalf("expected a structurally exact order-2 generator (the divisor is 2-torsion): found=%v exact=%v", found, exactSeen)
	}
	// ... but it is not the integral: standalone mode must not return it.
	term, l, ok := kDivisorSumOrderLogTerm(orbit, fx.A, fx.DPrime, fx.den, fx.h, fx.basis, fx.D,
		newKWorkBudget(kStructuralWorkAllowance(fx.basis)), true, 1, 0, fx.field)
	if ok || term != nil {
		t.Fatalf("a wrong-but-valid generator was returned as the log part (l=%d): %s", l, c557TermString(*term))
	}
	// The candidate itself fails the exact gate (mismatch, not merely unable).
	verified, mismatch, verr := verifyLogPartDerivative(fx.h, terms, fx.basis, fx.D, fx.field)
	if verr != nil || verified || !mismatch {
		t.Fatalf("the candidate should be a verified mismatch: verified=%v mismatch=%v err=%v", verified, mismatch, verr)
	}
}

// TestKDivisorSumOrder_NonTorsionFindsNothing: for ad != 2bc the residue divisor is not torsion
// (the place reduction certifies non-torsion for (1+x^3)^(1/3)/(1+3x^3)^2, c557 control), so no
// order has an exact generator and nothing is returned within the cap.
func TestKDivisorSumOrder_NonTorsionFindsNothing(t *testing.T) {
	fx := lbk5Cubic(t, 3, false)
	factors, err := factorResiduePolynomial(fx.Rz, fx.field)
	if err != nil {
		t.Fatal(err)
	}
	for _, f := range factors {
		if f.Degree() < 2 {
			continue
		}
		term, l, ok := kDivisorSumOrderLogTerm(f, fx.A, fx.DPrime, fx.den, fx.h, fx.basis, fx.D,
			newKWorkBudget(kStructuralWorkAllowance(fx.basis)), true, 1, 0, fx.field)
		if ok || term != nil {
			t.Fatalf("a non-torsion residue divisor produced a generator at l = %d", l)
		}
		ctx := orderContext(t, fx, f)
		for l := 1; l <= ctx.orderCap(); l++ {
			if _, found, _ := ctx.search(l, kOrderSearchOptions{ExactDivisor: true, MaxCands: 1}, newKWorkBudget(100000)); found {
				t.Fatalf("an exact generator exists at l = %d for a non-torsion divisor", l)
			}
		}
	}
}

// TestKDivisorSumOrder_ReducedMixedOrbitLogPart: when R(z) has several orbits the rescue builds one
// term per orbit, a rational root (an orbit over K = Q) included, and verifies the SUM. For
// a = 2, b = c = d = 1 (the mixed rational + quadratic member of y7kl) R = z^m (3z-1)^k
// (9z^2+3z+1)^k: both orbits have their exact generator at order 2, the rational term carries
// Coeff = 1/6 with ResidueScale 2, and the assembled sum differentiates to h exactly.
func TestKDivisorSumOrder_ReducedMixedOrbitLogPart(t *testing.T) {
	fx := c557Family(t, 2, 1, 1, 1)
	factors, err := factorResiduePolynomial(fx.Rz, fx.field)
	if err != nil {
		t.Fatal(err)
	}
	if nonzeroResidueOrbitCount(factors) != 2 {
		t.Fatalf("fixture should have two nonzero residue orbits, got %d (R = %s)", nonzeroResidueOrbitCount(factors), fx.Rz.String())
	}
	terms, proof, ok := kReducedOrbitLogPart(fx.h, factors, fx.A, fx.DPrime, fx.den, fx.basis, fx.D, fx.field)
	if !ok || proof == nil || len(terms) != 2 {
		t.Fatalf("reduced per-orbit log part: ok=%v terms=%d", ok, len(terms))
	}
	var rational, algebraic *LogTerm
	for i := range terms {
		if terms[i].CoeffPoly == nil {
			rational = &terms[i]
		} else {
			algebraic = &terms[i]
		}
	}
	if rational == nil || algebraic == nil {
		t.Fatalf("expected one rational and one RootSum term, got %v", terms)
	}
	if rational.ResidueScale != 2 || rational.Coeff == nil || rational.Coeff.String() != "1/6" {
		t.Fatalf("rational term: Coeff=%v ResidueScale=%d, want 1/6 and 2", rational.Coeff, rational.ResidueScale)
	}
	if algebraic.CoeffPoly.Degree() != 2 {
		t.Fatalf("RootSum term must be over the quadratic orbit, got %s", c557TermString(*algebraic))
	}
	// Independent of the capability returned by the function: the exact gate again.
	verified, mismatch, verr := verifyLogPartDerivative(fx.h, terms, fx.basis, fx.D, fx.field)
	if verr != nil || !verified || mismatch {
		t.Fatalf("assembled sum: verified=%v mismatch=%v err=%v", verified, mismatch, verr)
	}
	// Dropping one orbit's term must NOT verify: the sum really is what makes the identity hold.
	for i := range terms {
		partial := []LogTerm{terms[1-i]}
		if v, _, _ := verifyLogPartDerivative(fx.h, partial, fx.basis, fx.D, fx.field); v {
			t.Fatalf("a single orbit's term verified on its own")
		}
	}
}

// TestKDivisorSumOrder_NonElementaryVerdictsAreUnchanged: the order-l rescue runs on the way to the
// residue-lattice route and must not change what that route proves.
//
//   - (1+x^3)^(1/3)/(1+2x^3)^2: exact order-2 generator exists, its dlog sum is not the integrand
//     (holomorphic remainder y/(6(1+x^3))): the core still certifies it non-elementary through the
//     holomorphic-remainder certificate (status certified_non_elementary_holomorphic_remainder),
//     exactly as in TestHolomorphicRemainder_EndToEnd.
//   - (1+9x^3)^(1/3)/(1+x^3)^2: a rational root and a quadratic orbit with NON-torsion divisors: the
//     core still returns the certified mixed residue-lattice non-elementary error.
func TestKDivisorSumOrder_NonElementaryVerdictsAreUnchanged(t *testing.T) {
	t.Run("holomorphic remainder", func(t *testing.T) {
		tr := &holoTraceCollector{}
		out, err := polynomial.IntegrateString("(1+x^3)^(1/3)/(1+2*x^3)^2", "x", tr)
		if err != nil {
			t.Fatalf("IntegrateString: %v", err)
		}
		if verdict := tr.find("Certified verdict|certified_non_elementary_holomorphic_remainder"); verdict == "" {
			t.Fatalf("the core no longer certifies via the holomorphic remainder; answer %.200s; trace: %v", out, tr.steps)
		}
		if strings.Contains(out, "log(") {
			t.Fatalf("a non-elementary integral was printed as an elementary primitive: %s", out)
		}
	})
	t.Run("non-torsion mixed orbits", func(t *testing.T) {
		x := polynomial.NewPolyVar("x")
		one := polynomial.NewPolyConst(big.NewRat(1, 1))
		x3 := x.Mul(x).Mul(x)
		M := x3.Mul(polynomial.NewPolyConst(big.NewRat(9, 1))).Add(one) // 1 + 9x^3
		d := x3.Add(one)                                                // 1 + x^3
		fx := lbk5Curve(t, M, 3, one, 1, d.Mul(d))
		_, err := IntegrateLogPart(fx.h, fx.basis, fx.D, fx.field, nil)
		var nonElem *NonElementaryLogPartError
		if !errors.As(err, &nonElem) || nonElem.Status != "certified_non_elementary_mixed_residue_lattice" {
			t.Fatalf("want the certified mixed residue-lattice non-elementary error, got %v", err)
		}
	})
}

// The infinity completion of the reduced per-orbit form (Ferratica-nxwwc,
// kCompleteOrbitCandidateAtInfinity).
//
// The family is (a·x + b)/((x + 1)·y) on the genus-1 curve y^3 = x^3 + 2. The residues sit at the
// three places over x = −1, y = w^k, and the per-orbit generator of each orbit is the tangent line
// y − w^k·(x + 2), whose divisor 2·Q_k − (two of the three places over infinity) has POLES at
// infinity; the assembled sum is therefore the right log part at every finite place and a verified
// mismatch at infinity. The fixtures below are the integrand 1/((x+1)·y) = y^2/((x+1)(x^3+2)) and
// the same integrand plus the holomorphic differential 1/y^2 = y/(x^3+2), whose integral is not
// elementary.

// tangentInfinityFixture builds the fixture; holomorphic adds y/(x^3+2) = 1/y^2 to the integrand.
func tangentInfinityFixture(t *testing.T, holomorphic bool) *lbk5Fixture {
	t.Helper()
	x := polynomial.NewPolyVar("x")
	one := polynomial.NewPolyConst(big.NewRat(1, 1))
	M := x.Mul(x).Mul(x).Add(polynomial.NewPolyConst(big.NewRat(2, 1))) // x^3 + 2
	den := x.Add(one).Mul(M)                                            // (x + 1)(x^3 + 2)
	if !holomorphic {
		return lbk5Curve(t, M, 3, one, 2, den)
	}
	ext := lbk5Extension(M, 3)
	y2 := polynomial.NewPolyOverFieldMonomial("y", polynomial.NewRationalFunc(one, den), 2)
	y1 := polynomial.NewPolyOverFieldMonomial("y", polynomial.NewRationalFunc(one, M), 1)
	return lbk5FromIntegrand(t, NewAlgebraicFunction(y2.Add(y1), ext), ext)
}

// tangentInfinityOrbits are the nonzero residue orbits, selected exactly as kReducedOrbitLogPart
// selects them.
func tangentInfinityOrbits(t *testing.T, fx *lbk5Fixture) []*polynomial.PolyOverField {
	t.Helper()
	factors, err := factorResiduePolynomial(fx.Rz, fx.field)
	if err != nil {
		t.Fatalf("factor R(z): %v", err)
	}
	var orbits []*polynomial.PolyOverField
	for _, g := range factors {
		if g == nil || g.Degree() < 1 || (g.Degree() == 1 && (g.Const == nil || g.Const.IsZero())) ||
			containsAssociate(orbits, g) {
			continue
		}
		orbits = append(orbits, g)
	}
	return orbits
}

// tangentInfinityCandidate is the per-orbit sum of kReducedOrbitLogPart BEFORE any completion: one
// order-l term per orbit, found in candidate mode.
func tangentInfinityCandidate(t *testing.T, fx *lbk5Fixture, orbits []*polynomial.PolyOverField) []LogTerm {
	t.Helper()
	work := newKWorkBudget(kStructuralWorkAllowance(fx.basis) * len(orbits))
	var cand []LogTerm
	for _, g := range orbits {
		term, _, ok := kDivisorSumOrderLogTerm(g, fx.A, fx.DPrime, fx.den, fx.h, fx.basis, fx.D, work, false, 1, 0, fx.field)
		if !ok || term == nil {
			t.Fatalf("no exact generator for the orbit %s", g.String())
		}
		cand = append(cand, *term)
	}
	return cand
}

// tangentInfinityRemainder is delta = h − d(candidate), computed independently of the code under
// test with the verifier's own term derivative.
func tangentInfinityRemainder(t *testing.T, fx *lbk5Fixture, cand []LogTerm) *AlgebraicFunction {
	t.Helper()
	dS := NewAlgebraicFunction(polynomial.NewPolyOverFieldZero(), fx.basis.Extension)
	for i, term := range cand {
		d, ok, err := logTermDerivativeVia(term, fx.basis, fx.D, fx.field)
		if err != nil || !ok || d == nil {
			t.Fatalf("candidate term %d is not differentiable (ok=%v err=%v)", i, ok, err)
		}
		dS = dS.Add(d)
	}
	return fx.h.Add(dS.Scale(polynomial.NewRationalConst(big.NewRat(-1, 1))))
}

// TestKDivisorSumOrder_ReducedLogPartCompletedAtInfinity: for 1/((x+1)·y) on y^3 = x^3 + 2 the two
// per-orbit terms (the rational root z = 1 and the quadratic orbit z^2 + z + 1, the nonzero factors
// of R(z) = c·z^9·(z^3 − 1)) are a verified MISMATCH, and kReducedOrbitLogPart now completes them
// by the infinity-divisor block of the remainder instead of declining: three terms, the last a
// RootSum over z^3 − 1, the whole list accepted by the exact gate, which also proves the block is
// needed.
func TestKDivisorSumOrder_ReducedLogPartCompletedAtInfinity(t *testing.T) {
	fx := tangentInfinityFixture(t, false)
	orbits := tangentInfinityOrbits(t, fx)
	if len(orbits) != 2 {
		t.Fatalf("fixture should have two nonzero residue orbits, got %d (R = %s)", len(orbits), fx.Rz.String())
	}
	cand := tangentInfinityCandidate(t, fx, orbits)
	// The state the completion repairs: the per-orbit sum alone is an EXACT mismatch, not an
	// undecided gate.
	if v, mm, err := verifyLogPartDerivative(fx.h, cand, fx.basis, fx.D, fx.field); err != nil || v || !mm {
		t.Fatalf("the per-orbit sum alone should be a verified mismatch: verified=%v mismatch=%v err=%v", v, mm, err)
	}

	factors, err := factorResiduePolynomial(fx.Rz, fx.field)
	if err != nil {
		t.Fatal(err)
	}
	terms, proof, ok := kReducedOrbitLogPart(fx.h, factors, fx.A, fx.DPrime, fx.den, fx.basis, fx.D, fx.field)
	if !ok || proof == nil || len(terms) != 3 {
		t.Fatalf("reduced per-orbit log part: ok=%v proof=%v terms=%d, want ok with 3 terms", ok, proof != nil, len(terms))
	}
	z := fx.Rz.Var
	unity := polynomial.NewPolyOverFieldMonomial(z, polynomial.NewRationalOne(), 3).
		Sub(polynomial.NewPolyOverFieldConst(polynomial.NewRationalOne()))
	last := terms[2]
	if last.CoeffPoly == nil || !polyOverFieldExactlyEqual(last.CoeffPoly, unity) || last.AlgArgument == nil {
		t.Fatalf("the last term must be the infinity block over %s, got %s", unity.String(), c557TermString(last))
	}
	var rational, quadratic int
	for _, tm := range terms[:2] {
		switch {
		case tm.CoeffPoly == nil && tm.Coeff != nil:
			rational++
		case tm.CoeffPoly != nil && tm.CoeffPoly.Degree() == 2:
			quadratic++
		}
	}
	if rational != 1 || quadratic != 1 {
		t.Fatalf("the first two terms should be the rational orbit and the quadratic orbit, got %s | %s",
			c557TermString(terms[0]), c557TermString(terms[1]))
	}
	// The returned list is exactly what the capability covers.
	if !proof.covers(fx.h, terms) {
		t.Fatalf("the proof does not cover the returned list")
	}
	// Independent of the capability: the exact gate again, on the returned list ...
	if v, mm, verr := verifyLogPartDerivative(fx.h, terms, fx.basis, fx.D, fx.field); verr != nil || !v || mm {
		t.Fatalf("completed log part: verified=%v mismatch=%v err=%v", v, mm, verr)
	}
	// ... and without the infinity block, which is what supplies the residues at infinity.
	if v, mm, _ := verifyLogPartDerivative(fx.h, terms[:2], fx.basis, fx.D, fx.field); v || !mm {
		t.Fatalf("the per-orbit terms alone verified (verified=%v mismatch=%v): the block would be superfluous", v, mm)
	}

	// The completion function itself returns the same shape from the candidate.
	all, cproof, cok := kCompleteOrbitCandidateAtInfinity(fx.h, cand, z, fx.basis, fx.D, fx.field)
	if !cok || cproof == nil || len(all) != len(cand)+1 {
		t.Fatalf("kCompleteOrbitCandidateAtInfinity: ok=%v terms=%d, want %d", cok, len(all), len(cand)+1)
	}
}

// TestKDivisorSumOrder_InfinityCompletionIsAcceptedByTheExactGateOnly is the negative control.
// 1/((x+1)·y) + 1/y^2 differs from the fixture above by the holomorphic differential dx/y^2, which
// has no residue anywhere: R(z), the orbits and the per-orbit candidate are the same, the remainder
// still has an infinity-divisor block, and the integral is NOT elementary. Nothing may be returned,
// and the reason must be the exact gate rejecting candidate + block, not a failure to build the
// block — otherwise the test would pin nothing about acceptance.
func TestKDivisorSumOrder_InfinityCompletionIsAcceptedByTheExactGateOnly(t *testing.T) {
	fx := tangentInfinityFixture(t, true)
	plain := tangentInfinityFixture(t, false)
	if fx.Rz.String() != plain.Rz.String() {
		t.Fatalf("a holomorphic differential must not change R(z): %s vs %s", fx.Rz.String(), plain.Rz.String())
	}
	orbits := tangentInfinityOrbits(t, fx)
	if len(orbits) != 2 {
		t.Fatalf("control should have the same two orbits, got %d (R = %s)", len(orbits), fx.Rz.String())
	}
	cand := tangentInfinityCandidate(t, fx, orbits)
	z := fx.Rz.Var

	// (1) the per-orbit candidate is an exact mismatch against the control integrand;
	if v, mm, err := verifyLogPartDerivative(fx.h, cand, fx.basis, fx.D, fx.field); err != nil || v || !mm {
		t.Fatalf("control: the per-orbit sum should be a verified mismatch: verified=%v mismatch=%v err=%v", v, mm, err)
	}
	// (2) the infinity block of its remainder EXISTS (the residues at infinity balance and the pole
	//     there is simple), so a decline below is not for want of a block;
	delta := tangentInfinityRemainder(t, fx, cand)
	infTerm, okBlock := cubicInfinityResidueLogTermCandidate(delta, fx.basis, z)
	if !okBlock || infTerm == nil {
		t.Fatalf("control: the remainder has no infinity block, so the control does not exercise the gate")
	}
	// (3) candidate + block is an exact mismatch (the holomorphic part is untouched) ...
	sum := append(append([]LogTerm(nil), cand...), *infTerm)
	if v, mm, err := verifyLogPartDerivative(fx.h, sum, fx.basis, fx.D, fx.field); err != nil || v || !mm {
		t.Fatalf("control: candidate + block must be a verified mismatch: verified=%v mismatch=%v err=%v", v, mm, err)
	}
	// (4) ... so the completion declines, and so does the reduced form as a whole.
	if all, proof, ok := kCompleteOrbitCandidateAtInfinity(fx.h, cand, z, fx.basis, fx.D, fx.field); ok || proof != nil || all != nil {
		t.Fatalf("the completion accepted a sum the exact gate rejects (%d terms)", len(all))
	}
	factors, err := factorResiduePolynomial(fx.Rz, fx.field)
	if err != nil {
		t.Fatal(err)
	}
	if terms, proof, ok := kReducedOrbitLogPart(fx.h, factors, fx.A, fx.DPrime, fx.den, fx.basis, fx.D, fx.field); ok || proof != nil || len(terms) != 0 {
		t.Fatalf("kReducedOrbitLogPart returned a log part for a non-elementary integrand: %d terms", len(terms))
	}
}

// TestKDivisorSumOrder_InfinityCompletionDeclinesOutsideItsScope: the completion exists for
// y^3 = cubic only, needs a nonempty candidate, a z variable and the extension the function is
// bound to, and declines (never panics) otherwise.
func TestKDivisorSumOrder_InfinityCompletionDeclinesOutsideItsScope(t *testing.T) {
	fx := tangentInfinityFixture(t, false)
	orbits := tangentInfinityOrbits(t, fx)
	cand := tangentInfinityCandidate(t, fx, orbits)
	z := fx.Rz.Var

	if _, _, ok := kCompleteOrbitCandidateAtInfinity(fx.h, cand, z, fx.basis, fx.D, fx.field); !ok {
		t.Fatalf("the in-scope call must succeed, or the declines below prove nothing")
	}
	if _, _, ok := kCompleteOrbitCandidateAtInfinity(fx.h, nil, z, fx.basis, fx.D, fx.field); ok {
		t.Errorf("an empty candidate must decline")
	}
	if _, _, ok := kCompleteOrbitCandidateAtInfinity(fx.h, cand, "", fx.basis, fx.D, fx.field); ok {
		t.Errorf("an empty z variable must decline")
	}
	if _, _, ok := kCompleteOrbitCandidateAtInfinity(nil, cand, z, fx.basis, fx.D, fx.field); ok {
		t.Errorf("a nil integrand must decline")
	}
	if _, _, ok := kCompleteOrbitCandidateAtInfinity(fx.h, cand, z, nil, fx.D, fx.field); ok {
		t.Errorf("a nil basis must decline")
	}
	if _, _, ok := kCompleteOrbitCandidateAtInfinity(fx.h, cand, z, fx.basis, nil, fx.field); ok {
		t.Errorf("a nil derivation must decline")
	}
	// An integrand bound to ANOTHER extension object (the same curve, freshly built) would make
	// AlgebraicFunction.Add panic: it must be a decline.
	other := tangentInfinityFixture(t, false)
	if other.h.Extension == fx.basis.Extension {
		t.Fatalf("the fixtures must build distinct extension objects")
	}
	if _, _, ok := kCompleteOrbitCandidateAtInfinity(other.h, cand, z, fx.basis, fx.D, fx.field); ok {
		t.Errorf("an integrand on a different extension object must decline")
	}

	// Not y^3 = cubic: the Fermat-type fixtures of this file are cubics too, so use y^3 = x^4 + 1
	// (a quartic radicand), where cubicInfinityModelRadicand reports no model.
	x := polynomial.NewPolyVar("x")
	one := polynomial.NewPolyConst(big.NewRat(1, 1))
	M4 := x.Mul(x).Mul(x).Mul(x).Add(one)
	q := lbk5Curve(t, M4, 3, one, 2, x.Add(one).Mul(M4))
	if _, ok := cubicInfinityModelRadicand(q.basis); ok {
		t.Fatalf("y^3 = x^4 + 1 must not have an infinity model")
	}
	if _, _, ok := kCompleteOrbitCandidateAtInfinity(q.h, cand[:1], z, q.basis, q.D, q.field); ok {
		t.Errorf("a curve without the cubic infinity model must decline")
	}
}
