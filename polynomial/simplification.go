package polynomial

import (
	"errors"
	"fmt"
	"math/big"
)

// Simplify returns a canonical form of the rational function by dividing
// the numerator and denominator by their greatest common divisor (GCD).
// It ensures the denominator is primitive and has a positive leading coefficient.
func (r *RationalFunc) Simplify() *RationalFunc {
	s, _ := r.simplifyDecided()
	return s
}

// simplifyDecided is Simplify together with whether the result is known to be in lowest terms: the gcd was
// decided (polyMVGCDDecided) and divided out.
func (r *RationalFunc) simplifyDecided() (s *RationalFunc, decided bool) {
	if r.IsZero() {
		return NewRationalZero(), true
	}
	if r.reduced || r.Den.IsOne() {
		return r, true
	}

	// 1. Compute Multivariate GCD of P and Q
	g, decided := polyMVGCDDecided(r.Num, r.Den)
	if g == nil || g.IsZero() {
		g = polyOne
	}

	// NOTE (bead y1od): a Simplify-level exact-division fallback for the cross-variable GCD gap
	// (reduce -a*b^3/b^2 when the GCD returns 1) was implemented and gated on 2026-07-05 and
	// REMOVED: unconditional, it slowed the full algebraic suite past its 1800s budget, and even
	// narrowed to cross-main-variable pairs it re-tripped the same co-evolved regression sites as
	// the GCD ordering fix itself (wrong parametric perfect-root recovery, display-form pins,
	// trig-tower timeouts). The per-iteration size budget in polyMVPrimitiveGCD alone bounds the
	// swell consequence: (c+d*x)^7/(a+b*x)^7 integrates in ~108s instead of hanging. Restore real
	// cross-variable cancellation as part of the y1od root-cause work.

	// 2. Divide Num and Den by G
	// We expect exact division here.
	newNum, err := PolyMVExactDiv(r.Num, g)
	if err != nil {
		// Defensive fallback: if GCD computation produced a non-divisor (can happen
		// in deep algebraic towers / large expressions), skip cancellation rather
		// than panicking.
		newNum = r.Num
		newDen := r.Den
		if sign := newDen.Sign(); sign < 0 {
			newNum = newNum.Neg()
			newDen = newDen.Neg()
		}
		return &RationalFunc{Num: newNum, Den: newDen}, false
	}
	newDen, err := PolyMVExactDiv(r.Den, g)
	if err != nil {
		// Same defensive fallback as above.
		newNum = r.Num
		newDen := r.Den
		if sign := newDen.Sign(); sign < 0 {
			newNum = newNum.Neg()
			newDen = newDen.Neg()
		}
		return &RationalFunc{Num: newNum, Den: newDen}, false
	}

	// 3. Normalize Sign
	// Ensure the leading coefficient of the denominator is positive to keep representation canonical.
	// We check the constant part of the leading coefficient recursively.
	if sign := newDen.Sign(); sign < 0 {
		newNum = newNum.Neg()
		newDen = newDen.Neg()
	}

	return &RationalFunc{Num: newNum, Den: newDen}, decided
}

// --- Multivariate Polynomial GCD Infrastructure ---

// maxGCDRecursionDepth is a safety limit to prevent infinite recursion in GCD computation.
const maxGCDRecursionDepth = 50

// maxGCDTotalWork bounds one top-level GCD across all recursive levels. Work is
// charged in polynomial terms and dense coefficient operations, so the decision is
// invariant under scheduler contention. Two million permits the ordinary sparse PRS
// families while stopping the coefficient-swell cases well before their former
// five-second wall deadline became load-dependent.
const maxGCDTotalWork = 2_000_000

// maxGCDTermSize is the maximum combined term count before we bail out.
// Algebraic expressions with many nested terms can explode during GCD.
const maxGCDTermSize = 500

// maxBoundedDenseTerms caps the entry count of a dense polynomial produced or consumed
// under a budget context. A SINGLE operation on a multi-million-entry dense map (notably
// densePolyClone at the head of an add) can dominate the whole computation, so a pathological
// integrand — e.g. ∫(4−5·sec²x)^(3/2)dx, whose algebraic core / verifier swells the
// coefficient field without bound — hangs without a structural cap. Bailing before any op
// touches a map larger than this keeps every individual dense operation bounded. Chosen
// far above the term counts of genuine
// antiderivative intermediates (the exact-core polyMV→dense conversion already caps a
// single PolyMV at 20000 terms) and far below the multi-million-entry swell.
const maxBoundedDenseTerms = 300000

// maxGCDCoefficientBits bounds exact-rational coefficient height inside the bounded
// primitive remainder sequence. A map with few terms can still be pathological when
// pseudo-division repeatedly multiplies huge coefficients. Returning the unit GCD at
// this guard is conservative: RationalFunc.Simplify merely forgoes cancellation.
const maxGCDCoefficientBits = 262144

var errPolyMVGCDBudgetExceeded = errors.New("polynomial: GCD budget exceeded")

// polyMVGCDContext owns the resource budget for one primitive remainder sequence.
// It is deliberately request-local: content GCDs and primitive-part reductions share
// their parent's context, while unrelated arithmetic and concurrent GCD calls cannot
// observe or mutate it.
type polyMVGCDContext struct {
	work int
	// gaveUp records that some step returned 1 as a BAILOUT (budget, term size, depth or
	// iteration cap) rather than as a computed gcd. PolyMVGCD then tries Brown's modular
	// algorithm, whose result is certified by exact division, before accepting 1.
	gaveUp bool
}

// giveUp marks the context and returns the conservative gcd 1.
func (ctx *polyMVGCDContext) giveUp() *PolyMV {
	if ctx != nil {
		ctx.gaveUp = true
	}
	return polyOne
}

func newPolyMVGCDContext() *polyMVGCDContext {
	return &polyMVGCDContext{}
}

func (ctx *polyMVGCDContext) exhausted() bool {
	return ctx != nil && ctx.work >= maxGCDTotalWork
}

func (ctx *polyMVGCDContext) charge(work int) bool {
	if ctx == nil {
		return true
	}
	if work < 1 {
		work = 1
	}
	if ctx.work >= maxGCDTotalWork || work > maxGCDTotalWork-ctx.work {
		ctx.work = maxGCDTotalWork
		return false
	}
	ctx.work += work
	return true
}

// countPolyMVTerms counts the total number of terms in a PolyMV (recursively).
func countPolyMVTerms(p *PolyMV) int {
	if p == nil || p.IsZero() {
		return 0
	}
	if p.IsConstant() {
		return 1
	}
	count := 0
	if p.Const != nil {
		count++
	}
	for t := p.Head; t != nil; t = t.Next {
		count++
		count += countPolyMVTerms(t.Coeff)
	}
	return count
}

// RationalFuncTermCounts returns the number of rational leaves, that is the monomials of the
// expanded form, in r's numerator and in its denominator. algebraic/k_ladder.go charges its
// elimination budget by these counts.
func RationalFuncTermCounts(r *RationalFunc) (num, den int) {
	if r == nil {
		return 0, 0
	}
	return polyMVLeafCount(r.Num), polyMVLeafCount(r.Den)
}

// polyMVLeafCount counts the rational leaves of p's recursive representation: one for a constant,
// otherwise the sum over the terms' coefficients.
func polyMVLeafCount(p *PolyMV) int {
	if p == nil {
		return 0
	}
	if p.Head == nil {
		if p.Const != nil {
			return 1
		}
		return 0
	}
	n := 0
	for t := p.Head; t != nil; t = t.Next {
		n += polyMVLeafCount(t.Coeff)
	}
	return n
}

// PolyMVGCD computes the Greatest Common Divisor of two multivariate polynomials.
// It treats the polynomials as elements of R[x] recursively.
// This is the top-level entry point that creates an operation-local budget.
func PolyMVGCD(a, b *PolyMV) *PolyMV {
	g, _ := polyMVGCDDecided(a, b)
	return g
}

// polyMVGCDDecided is PolyMVGCD together with whether its result is KNOWN to be the gcd
// (Ferratica-uosaz). g is exactly what PolyMVGCD returns. decided=false means the
// budgeted PRS gave up and Brown's fallback did not answer either: g is then a common divisor
// of a and b (normally 1), NOT known to be the greatest. A caller that draws a conclusion from
// g being small -- "coprime", "squarefree", "not a square" -- must decline on decided=false;
// PolyMVGCD's own callers only forgo a cancellation.
func polyMVGCDDecided(a, b *PolyMV) (g *PolyMV, decided bool) {
	costProfilePolyPair("PolyMVGCD", a, b)
	ctx := newPolyMVGCDContext()
	g = polyMVGCDWithContext(ctx, a, b, 0)
	if !ctx.gaveUp {
		return g, true
	}
	// gcd(r*b, b) = b up to a unit, for a nonzero rational r, whatever the size. The coefficients of one polynomial often
	// have such denominators after a Hermite reduction; with gcd 1 their common denominator is the product of all of them
	// instead of one (Ferratica-c2z0v: an answer of 781,461 characters).
	if polyMVAreAssociates(a, b) {
		return b, true
	}
	// The PRS path bailed out somewhere, so g is only a conservative divisor (usually 1).
	// Returning it silently is what let parametric fractions stay unreduced and compound:
	// ∫1/((d+e·x)(a+b·x+c·x²)⁵)dx over Q(a,b,c,d,e) grew its Hermite cofactors to ~15,000-term
	// coefficients (true size ~250) and then allocated 5 TB clearing their denominators
	// (Ferratica-47d15). Brown's Algorithm M is built for exactly these coefficients
	// (CAS New Math Sources/GCD2.2/Brown1971.pdf, Sec 4.3) and certifies its answer by the exact
	// product identity of Step (13); on its own guardrail it declines and the previous
	// conservative result stands.
	if bg, ok := polyMVGCDBrownFallback(a, b); ok {
		return bg, true
	}
	// A common divisor of a nonzero constant is a constant, i.e. a unit of Q[vars], so when one
	// operand is a nonzero constant every nonzero constant g IS a gcd, whatever was skipped on
	// the way (a computed content gcd or the bailout 1: the term-size bailout fires on gcd(P, 1)
	// for a large P before the unit base case is reached).
	unitOperand := (a != nil && a.IsConstant() && !a.IsZero()) || (b != nil && b.IsConstant() && !b.IsZero())
	if unitOperand && g != nil && g.IsConstant() && !g.IsZero() {
		return g, true
	}
	return g, false
}

// polyMVAreAssociates reports whether a = r*b for a nonzero rational r. It is exact, and linear in the number of terms.
func polyMVAreAssociates(a, b *PolyMV) bool {
	if a == nil || b == nil || countPolyMVTerms(a) != countPolyMVTerms(b) {
		return false
	}
	_, ok := densePolyScalarRatio(polyMVToDense(a), polyMVToDense(b))
	return ok
}

// polyMVGCDWithContext computes a recursive GCD under one top-level budget.
func polyMVGCDWithContext(ctx *polyMVGCDContext, a, b *PolyMV, depth int) *PolyMV {
	if a == nil && b == nil {
		return polyOne
	}
	if a == nil {
		return b
	}
	if b == nil {
		return a
	}

	// Safety: prevent infinite recursion
	if depth > maxGCDRecursionDepth {
		// Return 1 as GCD to avoid hang - may give non-simplified result
		return ctx.giveUp()
	}

	if !ctx.charge(1) {
		return ctx.giveUp()
	}

	// Term-size bailout: if inputs are too complex, skip expensive GCD
	if countPolyMVTerms(a)+countPolyMVTerms(b) > maxGCDTermSize {
		return ctx.giveUp()
	}

	// Base Cases
	if a.IsZero() {
		return b
	}
	if b.IsZero() {
		return a
	}
	// Optimization: GCD(x, 1) = 1
	if a.IsOne() {
		return a
	}
	if b.IsOne() {
		return b
	}
	if a.IsConstant() && b.IsConstant() {
		// For rational numbers, GCD is usually taken as 1 in fields,
		// or we can compute standard rational GCD to simplify fractions like 2/4.
		return NewPolyConst(gcdRat(a.Const, b.Const))
	}
	// Variable Ordering Handling. FIXED (bead Ferratica-y1od); the CLAIM RETAINED FROM THE
	// PREVIOUS COMMENT that the direction was merely "conservative" is false. An undershoot here
	// leaves non-primitive input for polyMVPrimitiveGCDWithContext, whose zero-pseudo-remainder
	// terminal then publishes an operand that divides ONE side only -- gcd(c^3*u, -3*c^2*b^2*u)
	// returned c^3*u, a NON-DIVISOR of the second operand. See polymv_gcd_contract_test.go.
	//
	// A CONSTANT has no main variable, so the absent-variable argument below does not apply to it.
	// A common divisor of a constant is itself a constant, so it divides every coefficient of the
	// other operand and hence its content: gcd(k, B) = gcd(k, cont(B)). These branches reproduce
	// the previous behaviour exactly -- Var "" sorts below every real variable, so the old ordering
	// comparisons already routed constants this way, and the constant cases were never the defect.
	// They are written out explicitly because the real-variable branches below are now INVERTED
	// relative to the old code, and a bare swap would send a constant recursing on its own content,
	// making no progress to the depth cap and collapsing the content of parametric polynomials.
	// That is what sank the 2026-07-19 landing attempt.
	if a.IsConstant() {
		return polyMVGCDWithContext(ctx, a, b.contentWithGCDContext(ctx), depth+1)
	}
	if b.IsConstant() {
		return polyMVGCDWithContext(ctx, a.contentWithGCDContext(ctx), b, depth+1)
	}
	// Unequal main variables. PolyMV canonicalises the main variable to the LEXICOGRAPHICALLY
	// SMALLEST variable present, so a.Var > b.Var implies every variable of a is >= a.Var > b.Var,
	// and therefore b.Var DOES NOT OCCUR IN a. Any common divisor divides a, so it cannot involve
	// b.Var either, and hence it divides cont_{b.Var}(b):
	//
	//	gcd(a, b) = gcd(a, cont(b))   when a.Var > b.Var
	//	gcd(a, b) = gcd(cont(a), b)   when b.Var > a.Var
	//
	// i.e. reduce the operand whose main variable is ABSENT from the other -- Brown 1971 sec 2.4's
	// content/primitive-part decomposition in the recursive representation (Kredel 2008 sec 3.4;
	// Monagan & Paluck ISSAC 2025 Def 2.2). Each step deletes the reduced operand's main variable
	// from the union of the two variable sets, so the recursion strictly decreases and terminates.
	//
	// The previous code reduced the OTHER operand, which discards that operand's dependence on the
	// SHARED variables while keeping the untouched one whole. Measured: gcd(-c1*c^3, c^4*b1)
	// returned 1 instead of c^3, because cont_c(-c1*c^3) = -c1 was taken while c^4*b1 was kept.
	// Bead Ferratica-y1od.
	if a.Var > b.Var {
		return polyMVGCDWithContext(ctx, a, b.contentWithGCDContext(ctx), depth+1)
	}
	if b.Var > a.Var {
		return polyMVGCDWithContext(ctx, a.contentWithGCDContext(ctx), b, depth+1)
	}

	// Same main variable, but one operand mentions a variable the other does not: the same
	// content rule, taken with respect to those variables (gcd_absent_variables.go,
	// Ferratica-r2v09). It replaces the remainder sequence below by gcds on fewer
	// variables.
	if g, ok := polyMVGCDByAbsentVariables(ctx, a, b, depth); ok {
		return g
	}

	// Same Main Variable
	// GCD(A, B) = GCD(cont(A), cont(B)) * GCD(pp(A), pp(B))
	cA := a.contentWithGCDContext(ctx)
	cB := b.contentWithGCDContext(ctx)
	c := polyMVGCDWithContext(ctx, cA, cB, depth+1)

	ppA, errA := polyMVExactDivWithGCDContext(ctx, a, cA)
	if errA != nil || ppA == nil {
		ppA = a
	}
	ppB, errB := polyMVExactDivWithGCDContext(ctx, b, cB)
	if errB != nil || ppB == nil {
		ppB = b
	}

	g := polyMVPrimitiveGCDWithContext(ctx, ppA, ppB)
	if g == nil {
		g = polyOne
	}
	if c == nil {
		return g
	}

	result, ok := polyMVMulWithGCDContext(ctx, c, g)
	if !ok {
		return ctx.giveUp()
	}
	return result
}

// maxGCDIterations is a safety limit to prevent infinite loops in GCD computation.
const maxGCDIterations = 1000

// polyMVPrimitiveGCD computes the GCD of two primitive polynomials in the same variable.
// It uses the Euclidean algorithm with pseudo-remainders (Primitive Euclidean Algorithm).
// Reference: Modern Computer Algebra, Algorithm 6.61 and Theorem 6.62
// (pdf/done/Modern Computer Algebra.md, lines 5521-5568).
func polyMVPrimitiveGCD(a, b *PolyMV) *PolyMV {
	return polyMVPrimitiveGCDWithContext(newPolyMVGCDContext(), a, b)
}

func polyMVPrimitiveGCDWithContext(ctx *polyMVGCDContext, a, b *PolyMV) *PolyMV {
	if a == nil && b == nil {
		return polyOne
	}
	if a == nil {
		if b == nil || b.IsZero() {
			return polyOne
		}
		return b
	}
	if b == nil {
		return a
	}

	iter := 0
	for !b.IsZero() {
		// New Check: If variables don't match, we've reduced to a constant relative to 'a'.
		// Since 'a' is primitive (content=1), GCD(a, constant) = 1.
		if a.Var != b.Var {
			return polyOne
		}
		iter++
		// Charge the work budget by ACTUAL operand size, and re-check the term-size bound on
		// every iteration: the entry check in polyMVGCDWithContext only bounds the ORIGINAL
		// operands, but pseudo-remainders grow between iterations (coefficients swell like
		// lc^deg), and a single PseudoRem/Mul on swollen operands can dominate the whole
		// budget. Observed once the cross-variable ordering fix made these GCDs actually run
		// instead of punting to 1 (TestAlgebraicSqrtQuadraticCorrectness spun >90min here).
		// Bailing to 1 is this loop's existing conservative convention: never a wrong GCD,
		// only a less-simplified result.
		opSize := countPolyMVTerms(a) + countPolyMVTerms(b)
		if iter > maxGCDIterations || opSize > maxGCDTermSize || !ctx.charge(opSize) {
			// Safety: return 1 as GCD rather than looping forever
			// This may give a non-fully-simplified result, but avoids hangs
			return ctx.giveUp()
		}
		_, r, err := a.pseudoRemWithGCDContext(ctx, b)
		if errors.Is(err, errPolyMVGCDBudgetExceeded) {
			return ctx.giveUp()
		}
		if err != nil || r.IsZero() {
			return b
		}
		// Make r primitive to avoid coefficient explosion
		a = b
		b = r.primitivePartWithGCDContext(ctx)
	}
	return a
}

// Content returns the GCD of all coefficients of p.
func (p *PolyMV) Content() *PolyMV {
	return p.contentWithGCDContext(newPolyMVGCDContext())
}

func (p *PolyMV) contentWithGCDContext(ctx *polyMVGCDContext) *PolyMV {
	if p.IsZero() {
		return NewPolyZero()
	}
	if p.IsConstant() {
		return p
	}

	// Iterative GCD of all coefficients under the parent remainder sequence's budget.
	g := p.Head.Coeff
	for t := p.Head.Next; t != nil; t = t.Next {
		if !ctx.charge(countPolyMVTerms(t.Coeff)) {
			return ctx.giveUp()
		}
		g = polyMVGCDWithContext(ctx, g, t.Coeff, 0)
		if g.IsOne() {
			return g
		}
	}
	return g
}

// PrimitivePart returns p / Content(p).
func (p *PolyMV) PrimitivePart() *PolyMV {
	return p.primitivePartWithGCDContext(newPolyMVGCDContext())
}

func (p *PolyMV) primitivePartWithGCDContext(ctx *polyMVGCDContext) *PolyMV {
	if p == nil {
		return nil
	}
	if p.IsZero() {
		return NewPolyZero()
	}
	c := p.contentWithGCDContext(ctx)
	if c.IsOne() {
		return p
	}
	res, err := polyMVExactDivWithGCDContext(ctx, p, c)
	if err != nil || res == nil {
		return p
	}
	return res
}

// PseudoRem computes the pseudo-remainder of A divided by B.
// prem(A, B) = rem(lc(B)^(deg(A)-deg(B)+1) * A, B)
func (p *PolyMV) PseudoRem(b *PolyMV) (*PolyMV, *PolyMV, error) {
	return p.pseudoRemWithGCDContext(nil, b)
}

func (p *PolyMV) pseudoRemWithGCDContext(ctx *polyMVGCDContext, b *PolyMV) (*PolyMV, *PolyMV, error) {
	if b.IsZero() {
		return nil, nil, fmt.Errorf("polynomial: division by zero in PseudoRem")
	}
	if p.IsZero() {
		return NewPolyZero(), NewPolyZero(), nil // Quotient 0, Rem 0
	}

	// If deg(p) < deg(b), rem is p (scaled? technically prem usually returns p multiplied by power of lc)
	// For GCD, simpler reduction step is: R = lc(b)*p - lc(p)*b*x^(deg p - deg b)
	// repeated until deg(R) < deg(b).

	rem := p
	degB := b.Degree()
	lcB := b.LeadingCoeff()

	// We iterate directly; strict pseudo-division multiplies by lcB^(delta+1) at start,
	// but step-by-step multiplication is easier to implement for sparse polys.
	//
	// The old fixed cap (100) could truncate valid high-degree pseudo-division.
	// Use a degree-scaled cap instead. This keeps a safety bound while allowing
	// realistic high-degree reductions to finish.
	maxPseudoRemIter := 256
	if rem.Var == b.Var {
		degA := rem.Degree()
		if degA > degB {
			maxPseudoRemIter = 8*(degA+1) + 8*(degB+1)
			if maxPseudoRemIter < 256 {
				maxPseudoRemIter = 256
			}
		}
	}
	iter := 0
	for !rem.IsZero() && rem.Degree() >= degB {
		iter++
		if ctx != nil && !ctx.charge(countPolyMVTerms(rem)+countPolyMVTerms(b)) {
			return nil, nil, errPolyMVGCDBudgetExceeded
		}
		if iter > maxPseudoRemIter {
			return nil, nil, fmt.Errorf("polynomial: PseudoRem exceeded reduction bound (iter=%d, bound=%d, deg(rem)=%d, deg(b)=%d)",
				iter, maxPseudoRemIter, rem.Degree(), degB)
		}
		// Safety check: if rem variable changed (e.g. x -> y1),
		// it means rem no longer contains b.Var (x), so degree in x is 0.
		if rem.Var != b.Var {
			break
		}

		delta := rem.Degree() - degB
		lcRem := rem.LeadingCoeff()

		// Step: R = lcB * R - lcRem * B * x^delta
		termX := NewPolyMVTerm(b.Var, delta) // x^delta in the divisor variable

		part1, ok := polyMVMulWithGCDContext(ctx, rem, lcB)
		if !ok {
			return nil, nil, errPolyMVGCDBudgetExceeded
		}
		part2, ok := polyMVMulWithGCDContext(ctx, b, lcRem)
		if !ok {
			return nil, nil, errPolyMVGCDBudgetExceeded
		}
		part2, ok = polyMVMulWithGCDContext(ctx, part2, termX)
		if !ok {
			return nil, nil, errPolyMVGCDBudgetExceeded
		}

		rem, ok = polyMVSubWithGCDContext(ctx, part1, part2)
		if !ok {
			return nil, nil, errPolyMVGCDBudgetExceeded
		}
	}
	return nil, rem, nil // We don't track quotient for GCD
}

// PolyMVExactDiv divides a by b, assuming the remainder is zero.
func PolyMVExactDiv(a, b *PolyMV) (*PolyMV, error) {
	return polyMVExactDivWithGCDContext(nil, a, b)
}

func polyMVExactDivWithGCDContext(ctx *polyMVGCDContext, a, b *PolyMV) (*PolyMV, error) {
	if ctx != nil && !ctx.charge(1) {
		return nil, errPolyMVGCDBudgetExceeded
	}
	if b.IsZero() {
		return nil, fmt.Errorf("division by zero")
	}
	if a.IsZero() {
		return NewPolyZero(), nil
	}
	if b.IsConstant() {
		// Divide every coefficient of a by constant b
		// Or essentially multiply a by 1/b
		// Since we are over Q, this is easy.
		invB := NewPolyConst(new(big.Rat).Inv(b.Const))
		result, ok := polyMVMulWithGCDContext(ctx, a, invB)
		if !ok {
			return nil, errPolyMVGCDBudgetExceeded
		}
		return result, nil
	}

	// If b has a different main variable than a, we treat b as constant in a's variable.
	// For example: if a is in x and b is in z, we divide each coefficient of a by b.
	if a.Var != "" && b.Var != "" && a.Var != b.Var {
		// b is constant w.r.t. a.Var, so divide each coefficient of a by b
		// This works regardless of lexicographical ordering since b doesn't contain a.Var
		result := NewPolyZero()
		for t := a.Head; t != nil; t = t.Next {
			newCoeff, err := polyMVExactDivWithGCDContext(ctx, t.Coeff, b)
			if err != nil {
				return nil, err
			}
			term, ok := polyMVMulWithGCDContext(ctx, NewPolyMVTerm(a.Var, t.Exp), newCoeff)
			if !ok {
				return nil, errPolyMVGCDBudgetExceeded
			}
			result, ok = polyMVAddWithGCDContext(ctx, result, term)
			if !ok {
				return nil, errPolyMVGCDBudgetExceeded
			}
		}
		return result, nil
	}

	// Polynomial Division
	// Since division is exact, we can use standard long division logic without fraction issues usually,
	// or we assume we are working in field for coefficients.
	// Actually, PolyMV coefficients are PolyMVs.
	// Standard Long Division:

	q := NewPolyZero()
	r := a
	degB := b.Degree()
	lcB := b.LeadingCoeff()

	// Safety limit to prevent infinite loops
	maxIter := 1000
	iter := 0
	for !r.IsZero() && r.Degree() >= degB {
		iter++
		if ctx != nil && !ctx.charge(countPolyMVTerms(r)+countPolyMVTerms(b)) {
			return nil, errPolyMVGCDBudgetExceeded
		}
		if iter > maxIter {
			return nil, fmt.Errorf("PolyMVExactDiv: iteration limit exceeded")
		}

		delta := r.Degree() - degB

		// coeff = lc(r) / lc(b). Must be exact.
		coeff, err := polyMVExactDivWithGCDContext(ctx, r.LeadingCoeff(), lcB)
		if err != nil {
			return nil, err
		}

		term, ok := polyMVMulWithGCDContext(ctx, NewPolyMVTerm(a.Var, delta), coeff)
		if !ok {
			return nil, errPolyMVGCDBudgetExceeded
		}
		q, ok = polyMVAddWithGCDContext(ctx, q, term)
		if !ok {
			return nil, errPolyMVGCDBudgetExceeded
		}

		product, ok := polyMVMulWithGCDContext(ctx, b, term)
		if !ok {
			return nil, errPolyMVGCDBudgetExceeded
		}
		r, ok = polyMVSubWithGCDContext(ctx, r, product)
		if !ok {
			return nil, errPolyMVGCDBudgetExceeded
		}
	}

	if !r.IsZero() {
		return nil, fmt.Errorf("division was not exact")
	}
	return q, nil
}

// --- Helpers ---

// IsConstant checks if the polynomial is a simple scalar.
func (p *PolyMV) IsConstant() bool {
	return p.Var == ""
}

// Degree returns the degree in the main variable.
func (p *PolyMV) Degree() int {
	if p.Var == "" || p.Head == nil {
		return 0
	}
	return p.Head.Exp
}

// LeadingCoeff returns the coefficient of the highest degree term.
func (p *PolyMV) LeadingCoeff() *PolyMV {
	if p.IsZero() {
		return NewPolyZero()
	}
	if p.IsConstant() {
		return p
	}
	return p.Head.Coeff
}

// NewPolyMVTerm creates a polynomial 1 * var^exp
func NewPolyMVTerm(v string, exp int) *PolyMV {
	if exp == 0 {
		return NewPolyConst(big.NewRat(1, 1))
	}
	return &PolyMV{
		Var:  v,
		Head: newTermMV(NewPolyConst(big.NewRat(1, 1)), exp, nil),
	}
}

// Sign returns +1 if the leading coefficient (recursively) is positive, -1 if negative, 0 if zero.
func (p *PolyMV) Sign() int {
	if p.IsZero() {
		return 0
	}
	if p.IsConstant() {
		return p.Const.Sign()
	}
	return p.Head.Coeff.Sign()
}

// densePolyScalarRatio returns r with a == r*b when such a nonzero rational exists.
// This is exact: it compares key sets and requires a constant coefficient ratio.
func densePolyScalarRatio(a, b densePoly) (*big.Rat, bool) {
	if len(a) != len(b) || len(a) == 0 {
		return nil, false
	}
	var r *big.Rat
	for k, av := range a {
		bv, ok := b[k]
		if !ok || av == nil || bv == nil || bv.Sign() == 0 {
			return nil, false
		}
		q := new(big.Rat).Quo(av, bv)
		if r == nil {
			r = q
			continue
		}
		if r.Cmp(q) != 0 {
			return nil, false
		}
	}
	if r == nil || r.Sign() == 0 {
		return nil, false
	}
	return r, true
}
