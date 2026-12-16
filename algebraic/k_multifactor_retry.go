package algebraic

import (
	"math/big"

	"ferratica/polynomial"
)

// maxOrderOneRetryCandidates caps how many order-one divisor-sum alternatives one orbit offers the
// combination search. The search is a PRODUCT over orbits, so this is a multiplier on its size and
// not a per-orbit detail; the deterministic work budget bounds the total either way, and the cap
// keeps a single orbit with a large order-one space from crowding out the other orbits' candidates
// before that budget is reached.
//
// It is its own constant deliberately. This argument is kDivisorSumLogTermL1Candidates's maxCands,
// a COUNT, and it was briefly filled with kWorkVerifyCost -- a work-budget cost that happens to
// equal 8. That works only by coincidence, and would have silently changed the search width the
// next time the budget constant was retuned.
const maxOrderOneRetryCandidates = 8

// kMultiFactorLogPart keeps the inexpensive first assembly, then retries combinations when an
// orbit's first candidate prevents verification.
//
// WHY A RETRY IS THE ALGORITHM. Trager Ch.6 §6.1 (Trager/images/Chapter 6/page_279.png, printed p.281)
// opens the principality procedure with exactly this shape: "We will first present an algorithm
// for determining whether the given divisor is principal ... If this algorithm succeeds then we
// are done, but if not we need to try multiples of this divisor." The same page also states the
// condition the candidate filters enforce -- "any such function must have orders exactly equal to
// those specified by D and is thus uniquely determined up to a scaling by a constant" -- and
// §5.3 (Trager/images/Chapter 5/page_276.png, printed p.277) is why a first candidate cannot be trusted
// off genus 0: "unless the function field happens to be genus 0, we are not guaranteed that the
// notion of gcd is well defined".
//
// Committing to one candidate per orbit therefore loses a log part whenever a cheaper
// construction answers first with a function whose divisor merely CONTAINS the residue place
// instead of equalling it. The assembled sum is the only acceptance gate either way; what this
// adds is that a first candidate failing it is no longer the end of the search.
func kMultiFactorLogPart(
	A *AlgebraicFunction, DPrime, den *polynomial.PolyOverField,
	h *AlgebraicFunction, basis *IntegralBasis, D *polynomial.DiffOperator,
	factors []*polynomial.PolyOverField, ramParts *residueRamificationParts,
	work *kWorkBudget, fields ...*polynomial.DifferentialField,
) ([]LogTerm, bool) {
	terms, ok, retry := kMultiFactorLogPartFirst(A, DPrime, den, h, basis, D, factors, ramParts, work, fields...)
	if ok {
		return terms, true
	}
	// A higher-degree orbit with no candidate has already exhausted the larger
	// ordinary ladder. Repeating a smaller search cannot add a combination.
	if !retry {
		return nil, false
	}
	if basis == nil || basis.Extension == nil || h == nil || len(factors) < 2 {
		return nil, false
	}
	var choices [][]LogTerm
	for _, P := range factors {
		if P == nil || P.Degree() < 1 {
			continue
		}
		if c, ok := rationalRootOfLinear(P); ok && c.Sign() == 0 {
			continue
		}
		if !polyOverFieldCoeffsInQOfVar(P, P.Var) || !work.charge(1) {
			return nil, false
		}
		orbitA := eq410Numerator(A, ramParts.forFactor(P))
		var candidates []LogTerm
		seen := make(map[string]bool)
		collect := func(t *LogTerm) bool {
			key := t.String()
			if t.CoeffPoly != nil && t.AlgArgument != nil {
				key = t.CoeffPoly.String() + ":" + t.AlgArgument.String()
			}
			if !seen[key] {
				seen[key] = true
				candidates = append(candidates, *t)
			}
			return false // continue searching, including past a relative first candidate
		}
		k := &kArith{P: P, zVar: P.Var}
		places, ok := kResiduePlaces(P, orbitA, DPrime, den, basis, k)
		if ok && len(places) == 1 {
			// Search torsion rungs first. Charge
			// the cap for the span/depth actually visited, not for the omitted B=l+1
			// work. Thus order 3 fits the existing allowance on a plane cubic.
			torsionCap := kLadderRungCapForMode(basis, 12, true)
			_, _, _ = kLadderSearchWithCandidates(P, places[0].rho, places[0].r,
				h, basis, D, k, torsionCap, work, false, true, collect, fields...)
			// Also retain the first relative candidate from the ordinary ladder:
			// it may be compatible with another orbit's later torsion generator.
			if term, found, err := kLadderSearch(P, places[0].rho, places[0].r,
				h, basis, D, k, kLadderRungCapForAllowance(basis, 12), work, false, fields...); err == nil && found {
				collect(term)
			}
		}
		// Order-one spaces can contain several useful candidates (including relative
		// divisors). Keep alternatives; no per-orbit derivative test can decide which
		// unwanted infinity contributions cancel in the assembled sum.
		if terms, ok := kDivisorSumLogTermL1Candidates(P, orbitA, DPrime, den, h,
			basis, D, work, false, maxOrderOneRetryCandidates, fields...); ok {
			for i := range terms {
				// The rational orbit has no internal trace to cancel extra finite
				// zeros. Its order-one fallback must therefore have the exact
				// finite divisor, just as the torsion ladder requires. In particular
				// log(x) cannot replace log(y-1)/3 on a cubic fibre.
				if P.Degree() == 1 && len(places) == 1 &&
					!kCandidateFiniteDivisorIsExact(terms[i].AlgArgument, basis.Extension, places[0].rho, 1, k) {
					continue
				}
				collect(&terms[i])
			}
		}
		if c, ok := rationalRootOfLinear(P); ok {
			if term, found, err := logTermFromResidueDivisor(A, DPrime, den, basis,
				polynomial.NewRationalConst(c), D); err == nil && found {
				collect(&term)
			}
		}
		if len(candidates) == 0 {
			return nil, false
		}
		choices = append(choices, candidates)
	}
	if len(choices) == 0 {
		return nil, false
	}
	terms = make([]LogTerm, len(choices))
	ctx := newLogVerifyContext()
	negativeH := h.Scale(polynomial.NewRationalConst(big.NewRat(-1, 1)))
	var search func(int, *AlgebraicFunction) bool
	search = func(i int, sum *AlgebraicFunction) bool {
		if i == len(choices) {
			if !work.charge(kWorkVerifyCost) {
				return false
			}
			// The same exact identity used by verifyLogPartDerivative, with a shared
			// derivative memo across combinations and no repeated diagnostic scaling probes.
			return algebraicFunctionIsZeroInField(sum.Add(negativeH), fields...)
		}
		for _, candidate := range choices[i] {
			if !work.charge(1) {
				return false
			}
			terms[i] = candidate
			d, ok, err := logTermDerivativeViaCtx(ctx, candidate, basis, D, fields...)
			if err != nil || !ok || d == nil {
				continue
			}
			if search(i+1, sum.Add(d)) {
				return true
			}
		}
		return false
	}
	if search(0, NewAlgebraicFunction(polynomial.NewPolyOverFieldZero(), basis.Extension)) {
		return terms, true
	}
	return nil, false
}
