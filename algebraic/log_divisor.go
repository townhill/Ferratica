package algebraic

import (
	"errors"
	"fmt"
	"math/big"
	"sort"
	"strings"

	"ferratica/polynomial"
)

// reducedOrderEvidenceProvider optionally supplies Schultz §4.2 reduced-order
// data for a divisor before principal-divisor testing.
var reducedOrderEvidenceProvider func(*Divisor, *IntegralBasis) []ReducedDivisorOrder

func setReducedOrderEvidenceProviderForTesting(
	provider func(*Divisor, *IntegralBasis) []ReducedDivisorOrder,
) func() {
	prev := reducedOrderEvidenceProvider
	reducedOrderEvidenceProvider = provider
	return func() { reducedOrderEvidenceProvider = prev }
}

// tragerSupportPolynomial computes B(x) = D(x) / gcd(D, D') (Trager Ch. 5, §5.3).
//
// B contains each irreducible factor of D with multiplicity 1, and is used to build
// divisor "building blocks" that isolate where residues occur above the poles of the integrand.
func tragerSupportPolynomial(denom, denomPrime *polynomial.PolyOverField) (*polynomial.PolyOverField, error) {
	if denom == nil || denom.IsZero() || denom.Degree() <= 0 {
		return denom, nil
	}
	if denomPrime == nil || denomPrime.IsZero() {
		// If D' is unavailable, fall back to squarefree(denom) implicitly by returning denom.
		return denom, nil
	}

	g, err := polynomial.PolyGCD(denom, denomPrime)
	if err != nil || g == nil || g.IsZero() || g.Degree() <= 0 {
		return denom, nil
	}
	q, r, err := polynomial.PolyDivide(denom, g)
	if err != nil {
		return nil, err
	}
	if r != nil && !r.IsZero() {
		// Not an exact division; fall back to denom (this shouldn't happen in characteristic 0).
		return denom, nil
	}
	if q == nil || q.IsZero() {
		return denom, nil
	}
	if monic, _, err := polynomial.PolyMonic(q); err == nil && monic != nil && !monic.IsZero() {
		return monic, nil
	}
	return q, nil
}

// residueDivisorFromIdeal builds the divisor D_c by checking where A - c·D' vanishes
// along the finite primes dividing the denominator. This mirrors Trager's ideal gcd.
func residueDivisorFromIdeal(
	A *AlgebraicFunction,
	DPrime *polynomial.PolyOverField,
	denom *polynomial.PolyOverField,
	basis *IntegralBasis,
	c *polynomial.RationalFunc,
) (*Divisor, error) {
	if A == nil || basis == nil || basis.Extension == nil {
		return nil, fmt.Errorf("residueDivisorFromIdeal: missing inputs")
	}
	if denom == nil || denom.Degree() == 0 {
		return nil, ErrResidueDivisorUnsupported
	}

	ext := basis.Extension
	term := DPrime.Mul(polynomial.NewPolyOverFieldConst(c))
	termRep, err := polyInBaseToAlgebraicRep(term, ext)
	if err != nil {
		return nil, err
	}
	diffRep := A.Rep.Sub(termRep)
	diffFunc := NewAlgebraicFunction(diffRep, ext)

	norm, err := diffFunc.Norm()
	if err != nil {
		return nil, err
	}

	support, err := tragerSupportPolynomial(denom, DPrime)
	if err != nil {
		return nil, err
	}

	sqFactors, err := polynomial.Squarefree(denom)
	if err != nil {
		return nil, fmt.Errorf("residueDivisorFromIdeal: squarefree failed: %w", err)
	}
	// Trager's Chapter 5 building blocks use B(x) with only simple roots; if denom has
	// repeated factors, we only want to consider those poles once.
	if support != nil && !support.IsZero() && support.Degree() > 0 && support.String() != denom.String() {
		sqFactors, err = polynomial.Squarefree(support)
		if err != nil {
			return nil, fmt.Errorf("residueDivisorFromIdeal: squarefree(B) failed: %w", err)
		}
	}

	d := NewDivisor(ext)
	if norm.IsZero() {
		for mult := 1; mult < len(sqFactors); mult++ {
			factor := sqFactors[mult]
			if factor.Degree() <= 0 || factor.IsZero() {
				continue
			}
			if primeKnownToHaveSeveralPlaces(ext, factor) {
				// See the non-zero-norm loop below: BranchIdx 0 would name ONE of several places.
				continue
			}
			place := Place{
				Kind:      PlaceFinite,
				Prime:     factor,
				BranchIdx: 0,
			}
			d.AddPlace(place, mult)
		}
		return d, nil
	}
	for mult := 1; mult < len(sqFactors); mult++ {
		factor := sqFactors[mult]
		if factor.Degree() <= 0 || factor.IsZero() {
			continue
		}
		required := ramificationIndexLowerBoundAtPrime(ext, basis, factor)
		// This route reads only the NORM, which is blind to which place over the prime carries
		// the vanishing: Place{factor, BranchIdx 0} is therefore the prime's single place when it
		// has one (ramified, inert, or one split factor) and a GUESS otherwise. Every exact
		// consumer reads BranchIdx 0 as the FIRST branch (divisorMatchesAtPlaces, the
		// hyperelliptic solver, Hess), and an exact L(-D) now finds that guess's generator
		// instead of failing: for 1/(x-1) on y^2 = x^3 the places over x = 1 are P+ (y = 1) and
		// P- (y = -1) with residue 1 each, the guess is P+ alone, and the generator 1 - y/x of
		// P+ - inf came back as the log term of an integrand whose true divisor is P+ + P- - 2 inf.
		// A prime KNOWN to have several places is skipped (a decline, as the incomplete span used
		// to produce by accident); one whose structure is not known keeps the old behaviour.
		if primeKnownToHaveSeveralPlaces(ext, factor) {
			continue
		}
		place := Place{
			Kind:      PlaceFinite,
			Prime:     factor,
			BranchIdx: 0,
		}
		numVal := polynomialValuation(norm.Num, factor, ext.BaseVar)
		denVal := polynomialValuation(norm.Den, factor, ext.BaseVar)
		valDiff := (numVal - denVal) / ext.MinimalPoly.Degree()
		if valDiff >= required*mult {
			d.AddPlace(place, 1)
		}
	}

	return d, nil
}

// scaleDivisorCoeffs returns n*D literally (coefficient scaling; no class reduction).
func scaleDivisorCoeffs(d *Divisor, n int) *Divisor {
	out := NewDivisor(d.Extension)
	for pl, k := range d.Coeffs {
		out.AddPlace(pl, k*n)
	}
	// Scaling preserves the field of definition: if [D] is in J(Q) then so is n[D], since the
	// Galois action is a group homomorphism. This is one of the few transformations for which
	// carrying the certificate forward is justified (Ferratica-2e36).
	out.Descent = d.Descent
	return out
}

// principalDivisorGeneratorWithOrder finds the smallest l >= 1 with l*[D] = 0 together with
// a generator u of l*D (so a residue log term with coefficient c becomes (c/l)*log(u),
// Trager Ch. 5). The l = 1 case is the existing Riemann-Roch search; for l >= 2 the search
// runs up to a PROVEN torsion bound:
//
//   - genus 0: bound 1 (trivial Jacobian — if l = 1 fails, the divisor is simply not
//     principal-with-rational-generator in our representation; no certified conclusion);
//   - genus 1 over Q: bound 12 by Mazur's theorem (Pic^0(C)(Q) = J(Q) = E(Q), and E(Q)_tors
//     has element order at most 12). Everything in this code path is defined over Q
//     (rational coefficients, Q[x] place primes), so the bound is a theorem, and exhausting
//     it yields a CERTIFIED non-torsion conclusion -> typed NonElementaryLogPartError (plan
//     R1.3; verdict-honesty invariant 4: this is a certificate, not a budget breach);
//   - genus >= 2: no proven char-0 bound here yet (needs the J(F_p) kernel) — return
//     not-found without any verdict.
func principalDivisorGeneratorWithOrder(basis *IntegralBasis, D *Divisor) (*AlgebraicFunction, int, bool, error) {
	gen, ok, decided1, err := principalDivisorGeneratorExact(basis, D)
	if err != nil || ok {
		return gen, 1, ok, err
	}
	if D == nil || D.IsZero() {
		return nil, 0, false, nil
	}
	genus := Genus(basis)
	if genus != 1 {
		return nil, 0, false, nil
	}
	const mazurMaxOrder = 12
	target := normalizeDivisorPrimes(D)
	// CERTIFIED BALANCE (Ferratica-pso4), the same one principalDivisorGeneratorExact
	// applies to D at rung 1, so every rung tests a multiple of ONE class: D - deg(D) O with the
	// certified degree and O = InfinitePlace of certified degree 1. The old balance used
	// divisorWeightedDegree, which counts a place by the degree of its PRIME: for a place of
	// residue degree > 1 the rungs then tested multiples of a divisor of nonzero true degree.
	// Unbalanceable (degree not certified, or no certified degree-1 place): the rungs still run
	// for POSITIVE discoveries, but no rung can be decided, so no verdict is possible.
	balancedOK := true
	if out, shift, ok := certifiedBalance(target, basis); !ok {
		balancedOK = false
	} else if shift != 0 {
		// InfinitePlace picks BranchIdx 0. When infinity SPLITS that is merely the first
		// infinite place, not automatically a Q-rational degree-one divisor, so adding it can
		// move the class off J(Q). Adding it therefore INVALIDATES any descent proof we held
		// about D: the Mazur certificate below must be established for the normalised target
		// actually tested, not for the original input (Ferratica-2e36).
		target = out
		target.Descent = DivisorDescentUnknown
	}
	// The non-torsion CERTIFICATE requires every rung to be PROVEN non-principal (exact
	// Riemann-Roch space computed and empty). A rung that merely failed to find a generator
	// (heuristic span, unsupported condition shape, valuation error) leaves the class
	// undecided: return not-found WITHOUT a verdict in that case (verdict honesty).
	allDecided := decided1 && balancedOK
	for l := 2; l <= mazurMaxOrder; l++ {
		scaled := scaleDivisorCoeffs(target, l)
		gen, ok, decided, err := principalDivisorGeneratorExact(basis, scaled)
		if err != nil {
			// Typed non-elementary evidence from the scaled class propagates; other errors
			// abort the ladder without a verdict.
			var nonElem *NonElementaryLogPartError
			if errors.As(err, &nonElem) {
				continue
			}
			return nil, 0, false, nil
		}
		if ok && gen != nil {
			return gen, l, true, nil
		}
		allDecided = allDecided && decided
	}
	if !allDecided {
		return nil, 0, false, nil
	}
	// MAZUR'S HYPOTHESIS, checked rather than assumed (Ferratica-2e36).
	//
	// Exhausting orders 1..12 certifies non-torsion ONLY for a class in J(Q). Mazur bounds the
	// order of a rational torsion point by 12; over a number field the bound is degree-dependent
	// (Merel/Parent), and orders 16 and 18 already occur over QUADRATIC fields -- e.g. order 16
	// over Q(sqrt(-15)) and order 18 over Q(sqrt(33)). For such a class every rung 1..12 is
	// genuinely non-principal while 16[D] = 0, so the certificate below would assert
	// non-elementarity for an integrand whose logarithmic part IS elementary with coefficient
	// scaled by 1/16. That is a wrong ANSWER, not a missed one.
	//
	// Note the search above is untouched: finding a generator for l*D proves l[D] = 0 over ANY
	// field, so positive discoveries stay valid. Only this negative implication is Q-specific.
	//
	// Note also that a curve defined over Q is NOT sufficient -- an elliptic curve over Q can
	// acquire 16-torsion over a quadratic extension (Bruin-Najman). What must be proved is the
	// field of definition of the CLASS, which is what Descent records.
	if target.Descent != DivisorDescentQ {
		// Verdict honesty, the policy k_ladder.go already follows: inability to establish a
		// theorem's hypothesis yields an undecided decline, never a negative verdict.
		return nil, 0, false, nil
	}
	// MAZUR'S OTHER HYPOTHESIS: an ELLIPTIC CURVE over Q (Ferratica-atoj, blocker B3 of
	// round 4). Genus(basis) above only chose to run the ladder; it is not a certificate, and it
	// read X_1(13) written with a y-linear term (genus 2, J_1(13)(Q) = Z/19) as genus 1, so this
	// certificate declared a class of order 19 non-torsion. Mazur's theorem (Silverman, GTM 106,
	// Thm VIII.7.5, p.242) is about E(Q) for an elliptic curve E/Q: a curve of genus ONE with a
	// rational point O (Silverman III §3). With both, Prop III.3.4 (pp.61-62) identifies Pic^0
	// with E (D -> sigma(D), D ~ 0 iff sigma(D) = O; sigma(D) in E(Q) for a Q-rational D), so the
	// order of [D] is the order of a point of E(Q)_tors and at most 12. Both are therefore
	// CERTIFIED here: the genus by certifiedGenus (exact constant field Q), the rational point by a
	// place of certified degree 1. Either missing is an undecided decline.
	if g, okG := certifiedGenus(basis.Extension); !okG || g != 1 || !certifiedRationalPlaceExists(basis, target) {
		return nil, 0, false, nil
	}
	return nil, 0, false, &NonElementaryLogPartError{
		Reason: fmt.Sprintf(
			"residue divisor class is non-torsion: no order l <= %d annihilates it on this genus-1 curve, and the class is proved to lie in J(Q) where Mazur bounds torsion element orders by %d, so the logarithmic part is not elementary",
			mazurMaxOrder, mazurMaxOrder,
		),
	}
}

// principalDivisorGenerator attempts to find v with divisor (v) = D.
// It searches the Riemann-Roch space L(D) for a generator.
func principalDivisorGenerator(basis *IntegralBasis, D *Divisor) (*AlgebraicFunction, bool, error) {
	gen, ok, _, err := principalDivisorGeneratorExact(basis, D)
	return gen, ok, err
}

// principalDivisorGeneratorExact searches a generator of the caller's divisor D, BALANCED to
// degree 0, and reports whether the principality question was DECIDED.
//
// WHICH DIVISOR (Ferratica-pso4). Every answer refers to D_bal := D - deg(D) O, the
// certified balance of the divisor the caller passed (certifiedBalance: deg D CERTIFIED and
// O = InfinitePlace of CERTIFIED degree 1; D_bal = D when deg D is certified 0). A generator gen
// returned with ok = true satisfies div(gen) = D_bal. When D cannot be balanced -- its degree is
// not certified, or it is certified nonzero and O is not certified of degree 1 -- the search runs
// on D itself: a generator of D proves deg D = 0, hence D_bal = D, and is returned as usual, but
// NO negative answer is decided (decided = false), unless an exact space shows deg D = 0. The old
// balance used divisorWeightedDegree (the degree of a place's PRIME, not of the place): a
// PRINCIPAL input such as R - 3 P2 on y^3 = 1 - x^3 (R the degree-3 place over x - 2,
// div((x - 2)/(y - 1))) became a target of nonzero true degree, and the degree shortcut then
// returned decided = true with no generator -- a false "not principal" about the caller's divisor.
//
// THE CONTRACT.
//   - ok = true, decided = true: div(gen) = D_bal, certified -- an element of an EXACT L(-D_bal)
//     of degree 0, or a candidate verified exactly at every place (exactDivisorPlan.check), or
//     the zero divisor.
//   - ok = true, decided = false: gen is an UNCERTIFIED candidate, accepted by the heuristic
//     divisorMatchesAtPlaces where the exact check cannot decide (or by the conjugate-pair
//     norm-equation construction without an exact confirmation). Nothing may read principality
//     from it; the log-part pipeline re-verifies every term by exact differentiation.
//   - ok = false, decided = true: D_bal is PROVEN not principal (an exact L(-D_bal) is empty).
//   - ok = false, decided = false: nothing is known; the order ladder must not emit a
//     certificate from such a rung.
//   - a NonElementaryLogPartError: reduced-order evidence (Schultz §4.2) proves the class
//     non-torsion -- incompatible reductions, or a candidate order whose multiple is DECIDED
//     nonzero (DecideTorsionFromReducedOrders, whose undecided answers are errors and are ignored
//     here).
func principalDivisorGeneratorExact(basis *IntegralBasis, D *Divisor) (*AlgebraicFunction, bool, bool, error) {
	if basis == nil || D == nil {
		return nil, false, false, fmt.Errorf("principalDivisorGenerator: nil input")
	}
	if D.IsZero() {
		one := NewAlgebraicFunction(polynomial.NewPolyOverFieldConst(polynomial.NewRationalOne()), basis.Extension)
		return one, true, true, nil
	}

	target := normalizeDivisorPrimes(D)
	balanced := false // target is D_bal, of CERTIFIED degree 0
	if out, _, ok := certifiedBalance(target, basis); ok {
		target = out
		balanced = true
	}

	if len(target.ReducedOrders) >= 2 {
		rec, recErr := ReconcileReducedOrders(target.ReducedOrders)
		if recErr == nil && rec != nil && !rec.Compatible {
			return nil, false, false, &NonElementaryLogPartError{
				Reason: "reduced-order incompatibility: " + rec.Reason,
			}
		}
		if recErr == nil && rec != nil && rec.Compatible {
			// NewDivisorClass applies the same certified balance; an unbalanceable target gives an
			// unnormalized class whose zero test is true or UNDECIDED, never a decided false.
			dc := NewDivisorClass(target, basis)
			torsion, candidate, derr := DecideTorsionFromReducedOrders(dc, basis, target.ReducedOrders)
			if derr == nil && !torsion {
				reason := "reduced-order candidate does not annihilate divisor class"
				if candidate != nil {
					reason = fmt.Sprintf("reduced-order candidate %v does not annihilate divisor class", candidate)
				}
				return nil, false, false, &NonElementaryLogPartError{Reason: reason}
			}
		}
	}

	// UNBALANCEABLE WITH A KNOWN NONZERO DEGREE. A principal divisor has degree 0 (Stichtenoth
	// Thm 1.4.11), so no generator of the unbalanced target exists -- and nothing follows about
	// D_bal: decided = false, at the cost of no Riemann-Roch computation. (With the certified
	// balance the target's degree is 0, so the old "degree first" shortcut has nothing left to
	// decide there: balancing with the certified degree is what keeps a principal input from
	// becoming a target of nonzero true degree.)
	if !balanced && certifiedDegreeNonzero(target, basis) {
		return nil, false, false, nil
	}

	searchDiv := target.Neg()
	rrBasis, exact, weightedDeg, haveDeg, err := riemannRochBasisGeneralExactDeg(searchDiv, basis)
	if err != nil {
		return nil, false, false, err
	}
	// The target's degree is known to be 0 when it is balanced, or when an exact route says so.
	degreeZero := balanced || (exact && haveDeg && weightedDeg == 0)

	// EXACT L(-target), with the true (weighted) degree in hand. A principal divisor has degree 0,
	// so a nonzero degree rules a generator out at once; on a balanced target it cannot occur
	// (both degrees are certified), and on an unbalanced one it says nothing about D_bal: either
	// way decided = false. For degree 0 the space has dimension <= 1 and its element IS the
	// generator ((f) - target >= 0 of degree 0 forces (f) = target, by Hess's theorem and a
	// degree count), so it is accepted directly.
	if exact && haveDeg {
		if weightedDeg != 0 {
			if balanced {
				mrlDebugf("principalDivisorGeneratorExact: certified degree 0 but the exact space reports weighted degree %d; undecided", -weightedDeg)
			}
			return nil, false, false, nil
		}
		if len(rrBasis) == 1 && rrBasis[0] != nil && rrBasis[0].Rep != nil && !rrBasis[0].Rep.IsZero() {
			return rrBasis[0], true, true, nil
		}
	}

	// Candidates of a span that is not certified (Ferratica-atoj). A candidate verified
	// EXACTLY at every place is a certified generator; one the exact check REFUTES is skipped.
	// Where the exact check cannot be planned or stays undecided, the first candidate the
	// heuristic divisorMatchesAtPlaces accepts is returned as an UNCERTIFIED candidate
	// (decided = false) -- it only iterates the target's own places and averages valuations
	// through the norm, so it accepts non-generators (1/x for -3R on y^3 + x y + x = 0).
	plan, _ := newExactDivisorPlan(target, basis)
	var heuristic *AlgebraicFunction
	for _, candidate := range expandRRCandidates(rrBasis) {
		if candidate == nil || candidate.Rep == nil || candidate.Rep.IsZero() {
			continue
		}
		if plan != nil {
			eq, dec, _ := plan.check(candidate)
			if dec {
				if eq {
					return candidate, true, true, nil
				}
				continue
			}
		}
		if heuristic != nil {
			continue
		}
		match, err := divisorMatchesAtPlaces(candidate, target, basis)
		if err != nil {
			continue
		}
		if match {
			heuristic = candidate
			if plan == nil {
				break // no candidate can be certified: keep the historic first match
			}
		}
	}
	if heuristic != nil {
		return heuristic, true, false, nil
	}

	// Hyperelliptic conjugate-pair divisors over a shared nonlinear prime (n·P₊ − n·P₋)
	// are outside the exact span's supported condition shapes; the norm-equation
	// construction handles them directly with its own certificate (norm equation, branch
	// separation, infinity balance). It is a CERTIFIED generator here only when the exact
	// generator check confirms it; otherwise it is returned as an uncertified candidate.
	if gen, okP := hyperellipticConjugatePairGenerator(basis, target); okP && gen != nil {
		eq, dec := false, false
		if plan != nil {
			eq, dec, _ = plan.check(gen)
		}
		return gen, true, dec && eq, nil
	}

	// No generator found. This is a PROOF of non-principality of D_bal only when the span was
	// exact AND empty AND the target's degree is known to be 0: exact = true means a certified
	// L(-target) (hyperelliptic solver or Hess, Ferratica-2uww), so an empty exact space
	// says no f has (f) - target >= 0 and target is not principal. An inexact span
	// (exact = false) proves nothing, however empty.
	return nil, false, exact && len(rrBasis) == 0 && degreeZero, nil
}

func expandRRCandidates(basis []*AlgebraicFunction) []*AlgebraicFunction {
	if len(basis) == 0 {
		return basis
	}
	candidates := make([]*AlgebraicFunction, 0, len(basis))
	candidates = append(candidates, basis...)

	if len(basis) > 3 {
		return candidates
	}

	coeffs := []int64{-2, -1, 1, 2}
	for i := 0; i < len(basis); i++ {
		for j := i + 1; j < len(basis); j++ {
			for _, a := range coeffs {
				for _, b := range coeffs {
					if a == 0 && b == 0 {
						continue
					}
					ai := scaleAlg(basis[i], a)
					bj := scaleAlg(basis[j], b)
					candidates = append(candidates, ai.Add(bj))
				}
			}
		}
	}

	return candidates
}

func scaleAlg(f *AlgebraicFunction, coeff int64) *AlgebraicFunction {
	if coeff == 0 || f == nil {
		return nil
	}
	c := polynomial.NewRationalConst(big.NewRat(coeff, 1))
	return f.Scale(c)
}

func divisorMatchesAtPlaces(f *AlgebraicFunction, target *Divisor, basis *IntegralBasis) (bool, error) {
	if f == nil || target == nil || basis == nil {
		return false, fmt.Errorf("divisorMatchesAtPlaces: nil input")
	}

	target = normalizeDivisorPrimes(target)

	// COMPLETENESS-INDEPENDENT NECESSARY CONDITION (Ferratica-bb8w). The per-place
	// checks below can only interrogate places the Puiseux enumeration produced. Since
	// Ferratica-0y53q.7 a Newton-certified collection lists every place over a rational
	// point (irrational leading coefficients and residue degree > 1 included), but a collection
	// the Newton polygon cannot certify still omits places, and a candidate with a zero or pole
	// at an omitted place passes them.
	//
	// The norm does not have that blind spot: v_p(Norm(f)) = Σ_{P|p} f_P·v_P(f) counts EVERY
	// place above p. So if div(f) = target then no prime outside target's finite support may
	// divide the numerator or denominator of Norm(f). Checking that costs one norm and a few
	// exact divisions, and it cannot reject a genuine generator.
	if ok, err := normSupportWithinTarget(f, target, basis.Extension); err == nil && !ok {
		return false, nil
	}
	// The same norm, read for MULTIPLICITY rather than support, closes the hole the per-place
	// loop below cannot see (Ferratica-uufb). See normMultiplicityMatchesTarget.
	if ok, err := normMultiplicityMatchesTarget(f, target, basis.Extension); err == nil && !ok {
		return false, nil
	}

	handledPrimes := make(map[*polynomial.PolyOverField]bool)
	branchExpect := make(map[*polynomial.PolyOverField]map[int]int)
	for pl, expected := range target.Coeffs {
		if pl.IsFinite() && pl.Prime != nil && pl.Prime.Degree() == 1 {
			m := branchExpect[pl.Prime]
			if m == nil {
				m = make(map[int]int)
				branchExpect[pl.Prime] = m
			}
			m[pl.BranchIdx] = expected
		}
	}

	for prime, expect := range branchExpect {
		roots, err := extractRootsOfFactor(prime)
		if err != nil || len(roots) == 0 {
			continue
		}
		places, err := ComputePuiseuxPlacesAbove(basis.Extension, roots[0])
		if err != nil || places == nil || len(places.Places) == 0 {
			continue
		}
		handledPrimes[prime] = true
		for idx := range places.Places {
			pl := Place{
				Kind:      PlaceFinite,
				Prime:     prime,
				BranchIdx: idx,
			}
			val, err := valuationAtPlaceWithPuiseux(f, pl, basis)
			if err != nil {
				return false, err
			}
			expected := 0
			if v, ok := expect[idx]; ok {
				expected = v
			}
			if val != expected {
				return false, nil
			}
		}
	}

	for pl, expected := range target.Coeffs {
		if pl.IsFinite() && pl.Prime != nil && pl.Prime.Degree() == 1 {
			if handledPrimes[pl.Prime] {
				continue
			}
		}
		val, err := valuationAtPlaceWithPuiseux(f, pl, basis)
		if err != nil {
			return false, err
		}
		if val != expected {
			return false, nil
		}
	}

	return true, nil
}

// normSupportWithinTarget reports whether every finite prime under a zero or pole of f lies in
// target's finite support. It is a NECESSARY condition for div(f) = target, and unlike the
// per-place valuation checks it does not depend on the Puiseux place enumeration being complete:
// v_p(Norm(f)) = Σ_{P|p} f_P·v_P(f) sees every place above p, enumerated or not.
//
// A false result is a proof that f is not a generator of target. A true result is not a proof
// that it is -- the per-place checks still do that work -- and an error means the condition could
// not be evaluated, which the caller treats as no evidence either way.
func normSupportWithinTarget(f *AlgebraicFunction, target *Divisor, ext *AlgebraicExtension) (bool, error) {
	if f == nil || target == nil || ext == nil || ext.MinimalPoly == nil {
		return false, fmt.Errorf("normSupportWithinTarget: nil input")
	}
	norm, err := f.Norm()
	if err != nil || norm == nil {
		return false, fmt.Errorf("normSupportWithinTarget: norm failed: %w", err)
	}
	if norm.IsZero() {
		// f is zero on a whole component; the per-place checks own that case.
		return false, fmt.Errorf("normSupportWithinTarget: zero norm")
	}
	baseVar := ext.BaseVar
	num, nerr := polynomial.PolyMVToPolyOverFieldByVar(norm.Num, baseVar)
	den, derr := polynomial.PolyMVToPolyOverFieldByVar(norm.Den, baseVar)
	if nerr != nil || derr != nil || num == nil || den == nil {
		return false, fmt.Errorf("normSupportWithinTarget: norm not univariate in %s", baseVar)
	}

	// Cancel a common factor first: it contributes to neither zeros nor poles, and leaving it
	// in would make the same prime look like an out-of-support zero AND pole.
	if g, gerr := polynomial.PolyGCD(num, den); gerr == nil && g != nil && g.Degree() > 0 {
		if q, r, e := polynomial.PolyDivide(num, g); e == nil && r.IsZero() {
			num = q
		}
		if q, r, e := polynomial.PolyDivide(den, g); e == nil && r.IsZero() {
			den = q
		}
	}

	primes := make([]*polynomial.PolyOverField, 0, len(target.Coeffs))
	seen := make(map[string]bool)
	for pl := range target.Coeffs {
		if !pl.IsFinite() || pl.Prime == nil || pl.Prime.Degree() <= 0 {
			continue
		}
		key := pl.Prime.String()
		if seen[key] {
			continue
		}
		seen[key] = true
		primes = append(primes, pl.Prime)
	}

	for _, part := range []*polynomial.PolyOverField{num, den} {
		if part == nil || part.IsZero() {
			continue
		}
		rest := part
		for _, prime := range primes {
			for rest.Degree() >= prime.Degree() {
				q, r, e := polynomial.PolyDivide(rest, prime)
				if e != nil || !r.IsZero() {
					break
				}
				rest = q
			}
		}
		if rest.Degree() > 0 {
			// A prime outside the support divides this part, so f has a zero or a pole at a
			// place the target does not mention.
			return false, nil
		}
	}
	return true, nil
}

// normMultiplicityMatchesTarget strengthens normSupportWithinTarget from "which primes divide the
// norm" to "to what order", over the degree-one primes where the expected order is unambiguous.
//
// WHY THE PER-PLACE CHECKS NEED THIS. divisorMatchesAtPlaces can only interrogate places the
// Puiseux enumeration produced, and when that enumeration is INCOMPLETE it skips the prime
// entirely -- which reads as "no objection" rather than "cannot verify". The gap is not
// hypothetical: over x = 0 on y^3 = 1-x^3, ComputePuiseuxPlacesAbove returns ONE place while the
// extension has degree 3, because the branches y = w and y = w^2 have irrational leading
// coefficients. So for the divisor P_0 (the single place with residue 1 for dx/(x*y)) the function
// x was accepted as a generator, although
//
//	div(x) = P_0 + P_1 + P_2 - (Q_0 + Q_1 + Q_2),
//
// which is not P_0 - Q_0 at all. The construction then reported a principal divisor of order 1 and
// a log term log(x) whose residues at P_1 and P_2 do not belong to the integrand. Only the exact
// derivative gate downstream caught it, and by then the whole assembly is lost.
//
// WHY THE NORM DOES SEE IT. v_p(Norm(f)) = Sum over P|p of f_P*v_P(f) counts EVERY place above p,
// enumerated or not. Over a degree-one prime the expected value is exact:
//
//   - a place the target names contributes f_P times its order: f_P = 1 for a place with a
//     rational branch, and the certified residue degree for a place of a Newton-certified
//     collection that has none (Ferratica-0y53q.7);
//   - a place the target does not mention must carry v_P(f) = 0 if div(f) = target, so it
//     contributes nothing whatever its residue degree.
//
// so v_p(Norm(f)) must equal the plain sum of the target's orders above p. For x above the prime
// x that is 3 against an expected 1, and the candidate is rejected. Scoped to degree-one primes
// because over a prime of higher degree the residue degrees are not pinned this way and the
// expected value would be a guess.
//
// A false result is a proof that f is not a generator of target; true is not a proof that it is,
// and an error is no evidence either way -- the same contract as normSupportWithinTarget.
func normMultiplicityMatchesTarget(f *AlgebraicFunction, target *Divisor, ext *AlgebraicExtension) (bool, error) {
	if f == nil || target == nil || ext == nil || ext.MinimalPoly == nil {
		return false, fmt.Errorf("normMultiplicityMatchesTarget: nil input")
	}
	expected := make(map[string]int)
	primes := make(map[string]*polynomial.PolyOverField)
	placeSets := make(map[string]*PuiseuxPlaceCollection)
	for pl, n := range target.Coeffs {
		if !pl.IsFinite() || pl.Prime == nil || pl.Prime.Degree() != 1 {
			continue
		}
		key := pl.Prime.String()
		primes[key] = pl.Prime
		// A place of residue degree f contributes f*n to v_p(Norm) (Ferratica-0y53q.7:
		// the certified place sets now name places of residue degree > 1 over a linear prime).
		f := 1
		coll, seen := placeSets[key]
		if !seen {
			if roots, rerr := extractRootsOfFactor(pl.Prime); rerr == nil && len(roots) == 1 {
				coll, _ = ComputePuiseuxPlacesAbove(ext, roots[0])
			}
			placeSets[key] = coll
		}
		if coll != nil && coll.IsComplete() && pl.BranchIdx >= 0 && pl.BranchIdx < len(coll.Places) {
			f = coll.Places[pl.BranchIdx].residueDegreeOrOne()
		}
		expected[key] += f * n
	}
	if len(primes) == 0 {
		return true, nil
	}

	norm, err := f.Norm()
	if err != nil || norm == nil {
		return false, fmt.Errorf("normMultiplicityMatchesTarget: norm failed: %w", err)
	}
	if norm.IsZero() {
		return false, fmt.Errorf("normMultiplicityMatchesTarget: zero norm")
	}
	baseVar := ext.BaseVar
	num, nerr := polynomial.PolyMVToPolyOverFieldByVar(norm.Num, baseVar)
	den, derr := polynomial.PolyMVToPolyOverFieldByVar(norm.Den, baseVar)
	if nerr != nil || derr != nil || num == nil || den == nil {
		return false, fmt.Errorf("normMultiplicityMatchesTarget: norm not univariate in %s", baseVar)
	}
	// Cancel a common factor first, exactly as normSupportWithinTarget does: it contributes to
	// neither zeros nor poles and would otherwise be counted on both sides.
	if g, gerr := polynomial.PolyGCD(num, den); gerr == nil && g != nil && g.Degree() > 0 {
		if q, r, e := polynomial.PolyDivide(num, g); e == nil && r.IsZero() {
			num = q
		}
		if q, r, e := polynomial.PolyDivide(den, g); e == nil && r.IsZero() {
			den = q
		}
	}

	for key, prime := range primes {
		numMult, ok1 := exactFactorMultiplicity(num, prime)
		denMult, ok2 := exactFactorMultiplicity(den, prime)
		if !ok1 || !ok2 {
			return false, fmt.Errorf("normMultiplicityMatchesTarget: multiplicity of %s undetermined", key)
		}
		if numMult-denMult != expected[key] {
			return false, nil
		}
	}
	return true, nil
}

// exactFactorMultiplicity counts how many times prime divides p exactly.
func exactFactorMultiplicity(p, prime *polynomial.PolyOverField) (int, bool) {
	if p == nil || prime == nil || prime.Degree() < 1 {
		return 0, false
	}
	if p.IsZero() {
		return 0, false
	}
	count := 0
	rest := p
	for rest.Degree() >= prime.Degree() {
		q, r, e := polynomial.PolyDivide(rest, prime)
		if e != nil || !r.IsZero() {
			break
		}
		rest = q
		count++
	}
	return count, true
}

func normalizeDivisorPrimes(d *Divisor) *Divisor {
	if d == nil || len(d.Coeffs) == 0 {
		return d
	}
	res := NewDivisor(d.Extension)
	res.Descent = d.Descent // canonicalising the prime representation does not change the class
	if len(d.ReducedOrders) > 0 {
		res.ReducedOrders = append([]ReducedDivisorOrder(nil), d.ReducedOrders...)
	}
	primeCache := make(map[string]*polynomial.PolyOverField)
	for pl, n := range d.Coeffs {
		prime := pl.Prime
		if prime != nil {
			key := prime.String()
			if canon, ok := primeCache[key]; ok {
				prime = canon
			} else {
				primeCache[key] = prime
			}
		}
		res.AddPlace(Place{Kind: pl.Kind, Prime: prime, BranchIdx: pl.BranchIdx}, n)
	}
	return res
}

func valuationAtPlaceWithPuiseux(f *AlgebraicFunction, place Place, basis *IntegralBasis) (int, error) {
	if f == nil || basis == nil || basis.Extension == nil {
		return 0, fmt.Errorf("valuationAtPlaceWithPuiseux: nil input")
	}

	ext := basis.Extension

	if place.IsInfinite() {
		return valuationAtInfinitePlace(f, place, basis)
	}
	if place.Prime == nil {
		return 0, fmt.Errorf("valuationAtPlaceWithPuiseux: missing prime")
	}

	// Prefer Puiseux branches for linear primes so we can distinguish branches.
	if place.Prime.Degree() == 1 {
		roots, err := extractRootsOfFactor(place.Prime)
		if err == nil && len(roots) > 0 {
			places, err := ComputePuiseuxPlacesAbove(basis.Extension, roots[0])
			if err == nil && places != nil && len(places.Places) > 0 {
				branch := place.BranchIdx
				if branch < 0 {
					branch = 0
				}
				if branch < len(places.Places) {
					// On a certified complete set the order is EXACT (a place of residue degree
					// > 1 has no branch and is read off the norm, Ferratica-0y53q.7);
					// otherwise keep the historic per-branch reading.
					if places.IsComplete() && f.Rep != nil && !f.Rep.IsZero() {
						if v, verr := places.exactValuationAt(f, branch); verr == nil {
							return v, nil
						}
					}
					return places.Places[branch].PuiseuxValuation(f)
				}
			}
		}
	}

	// For higher-degree primes, use residue-field branch decomposition in
	// k[x]/(p)[y] to keep branch indices meaningful without explicit algebraic roots.
	if place.Prime.Degree() > 1 {
		branches, err := finitePrimeBranchesFromResidueField(ext, place.Prime)
		if err == nil && len(branches) > 0 {
			branchIdx := place.BranchIdx
			if branchIdx < 0 {
				branchIdx = 0
			}
			if branchIdx < len(branches) {
				val, err := valuationAtCertifiedResidueFieldBranch(ext, f.Rep, branches[branchIdx].Certificate)
				if err == nil {
					return val, nil
				}
			}
		}
	}

	// Fallback to norm-based valuation (branch-agnostic).
	return valuationAtFinitePlace(f, place, basis)
}

func divisorEqual(a, b *Divisor) bool {
	if a == nil || b == nil {
		return false
	}
	if a.Extension != b.Extension {
		return false
	}
	if len(a.Coeffs) != len(b.Coeffs) {
		return false
	}
	for pl, av := range a.Coeffs {
		if bv, ok := b.Coeffs[pl]; !ok || av != bv {
			return false
		}
	}
	return true
}

func divisorWeightedDegree(d *Divisor) int {
	if d == nil {
		return 0
	}
	sum := 0
	for pl, n := range d.Coeffs {
		if pl.IsFinite() && pl.Prime != nil {
			sum += n * pl.Prime.Degree()
			continue
		}
		sum += n
	}
	return sum
}

// logTermFromNormGCD is the projection fallback used when divisor construction is not available.
func logTermFromNormGCD(
	A *AlgebraicFunction,
	DPrime *polynomial.PolyOverField,
	denom *polynomial.PolyOverField,
	basis *IntegralBasis,
	c *polynomial.RationalFunc,
	rScale int,
) (LogTerm, bool, error) {
	if A == nil || basis == nil || basis.Extension == nil {
		return LogTerm{}, false, fmt.Errorf("logTermFromNormGCD: missing inputs")
	}
	if denom == nil || denom.Degree() == 0 {
		return LogTerm{}, false, nil
	}

	term := DPrime.Mul(polynomial.NewPolyOverFieldConst(c))
	termRep, err := polyInBaseToAlgebraicRep(term, basis.Extension)
	if err != nil {
		return LogTerm{}, false, err
	}
	diffRep := A.Rep.Sub(termRep)
	diffFunc := NewAlgebraicFunction(diffRep, basis.Extension)

	norm, err := diffFunc.Norm()
	if err != nil {
		return LogTerm{}, false, err
	}
	normNum, err := polyMVToPolyOverField(norm.Num, basis.Extension.BaseVar)
	if err != nil {
		return LogTerm{}, false, err
	}
	support, _ := tragerSupportPolynomial(denom, DPrime)
	if support == nil || support.IsZero() || support.Degree() <= 0 {
		support = denom
	}
	g, err := polynomial.PolyGCD(normNum, support)
	if err != nil {
		return LogTerm{}, false, err
	}
	if g == nil || g.Degree() == 0 {
		return LogTerm{}, false, nil
	}
	vRep, err := polyInBaseToAlgebraicRep(g, basis.Extension)
	if err != nil {
		return LogTerm{}, false, err
	}
	v := NewAlgebraicFunction(vRep, basis.Extension)
	// g is a polynomial in the BASE variable alone, so v_P(g) = e_P at every place over its
	// roots and div(g) = r*delta(c): the coefficient is c/r, the same z/l rule the divisor
	// route applies with l read off the argument's shape (Ferratica-tk9j). r = 1 for
	// unramified poles, which is Trager's hypothesis and leaves this unchanged.
	coeff := c
	if rScale > 1 {
		coeff = c.Div(polynomial.NewRationalConst(big.NewRat(int64(rScale), 1)))
	}
	scale := 0
	if rScale > 1 {
		scale = rScale // div(g) = r*delta(c): Coeff is c/r, not the residue
	}
	return LogTerm{
		Coeff:        coeff,
		Argument:     v,
		ResidueScale: scale,
	}, true, nil
}

// residueDivisorByRamification assembles delta(c) one ramification class at a time.
//
// Schultz eq (4.10) attaches the factor r to the places of a SINGLE ramification index, so a
// pole denominator whose primes ramify differently admits no single scaled numerator: the
// element whose vanishing selects the residue-c places is r*A - c*D' with r varying by prime.
// Measured over the algebraic suite, 102 of 345 pole denominators are mixed, so this is the
// common case (Ferratica-z5oz).
//
// The divisor itself is additive over the classes -- delta(c) is just the set of places with
// residue c -- so each class contributes the places where ITS numerator vanishes over ITS
// primes, and the results are merged. D' stays the derivative of the FULL denominator, which is
// what eq (4.10) divides by; only the prime support narrows.
//
// A denominator that cannot be split (unfactorable, or no extension to read ramification from)
// falls back to the whole-denominator construction with r = 1, which is Trager's original.
func residueDivisorByRamification(
	A *AlgebraicFunction,
	DPrime *polynomial.PolyOverField,
	denom *polynomial.PolyOverField,
	basis *IntegralBasis,
	c *polynomial.RationalFunc,
	D *polynomial.DiffOperator,
) (*Divisor, error) {
	if A == nil || basis == nil || basis.Extension == nil {
		return nil, fmt.Errorf("residueDivisorByRamification: missing inputs")
	}
	groups := residuePolynomialRamificationGroups(denom, basis.Extension)
	if !ramificationGroupsAreNontrivial(groups) {
		return residueDivisorForClass(A, DPrime, denom, basis, c, D, 1)
	}

	indices := make([]int, 0, len(groups))
	for r := range groups {
		indices = append(indices, r)
	}
	sort.Ints(indices)

	merged := NewDivisor(basis.Extension)
	any := false
	var candidateOnly error // set when some class is only a candidate (uncertified places)
	for _, r := range indices {
		part, err := residueDivisorForClass(
			eq410Numerator(A, r), DPrime, groups[r], basis, c, D, r)
		if errors.Is(err, errResidueDivisorCandidateOnly) && part != nil {
			candidateOnly = err
			err = nil
		}
		if errors.Is(err, ErrResidueDivisorUndecided) {
			// Merging the other classes without this one would return a PARTIAL divisor.
			return nil, err
		}
		if err != nil || part == nil {
			continue
		}
		any = true
		for pl, n := range part.Coeffs {
			// A class contributes ONLY places over its own primes. The candidate collection
			// inside the construction also seeds ramified primes from the discriminant
			// (Schultz Lemma 4.6), and with the class's own scaling those can satisfy the
			// residue condition at a prime belonging to a DIFFERENT class: on y^2 = x^3 with
			// pole denominator x*(x-1), the r = 1 class picked up the place over x -- where
			// the unscaled A - c*D' does vanish -- and delta(1) came out as x*(x-1) instead
			// of x-1, emitting log(x) twice (Ferratica-z5oz).
			if !placeLiesOverPrimeProduct(pl, groups[r]) {
				continue
			}
			merged.AddPlace(pl, n)
		}
	}
	if !any {
		return residueDivisorForClass(A, DPrime, denom, basis, c, D, 1)
	}
	if candidateOnly != nil {
		return merged, candidateOnly
	}
	return merged, nil
}

// placeLiesOverPrimeProduct reports whether a finite place sits over a prime dividing the given
// product. Infinite places belong to no finite class and are excluded.
func placeLiesOverPrimeProduct(pl Place, product *polynomial.PolyOverField) bool {
	if !pl.IsFinite() || pl.Prime == nil || pl.Prime.Degree() <= 0 {
		return false
	}
	if product == nil || product.Degree() <= 0 {
		return false
	}
	_, rem, err := polynomial.PolyDivide(product, pl.Prime)
	return err == nil && rem.IsZero()
}

// residueDivisorForClass is the single-class construction: A must already carry eq (4.10)'s
// factor r for the places over denom, and denom must contain only primes of that one class.
func residueDivisorForClass(
	A *AlgebraicFunction,
	DPrime *polynomial.PolyOverField,
	denom *polynomial.PolyOverField,
	basis *IntegralBasis,
	c *polynomial.RationalFunc,
	D *polynomial.DiffOperator,
	classR int,
) (*Divisor, error) {
	if D != nil {
		div, err := residueDivisorWithPuiseuxClass(A, DPrime, denom, basis, c, D, classR)
		if err == nil && div != nil {
			return div, nil
		}
		if errors.Is(err, errResidueDivisorCandidateOnly) {
			return div, err // a candidate divisor with its taint
		}
		if errors.Is(err, ErrResidueDivisorUndecided) {
			// The exact construction could not see or decide every residue place; the norm-only
			// ideal construction below cannot either, and a partial divisor is not an answer
			// (Ferratica-0y53q.6/.7).
			return nil, err
		}
	}
	return residueDivisorFromIdeal(A, DPrime, denom, basis, c)
}

// logTermFromResidueDivisor attempts to construct a logarithmic term using
// the divisor D_c associated with residue c. This can produce log arguments
// that live in the algebraic extension (rather than only in the base field).
func logTermFromResidueDivisor(
	A *AlgebraicFunction,
	DPrime *polynomial.PolyOverField,
	denom *polynomial.PolyOverField,
	basis *IntegralBasis,
	c *polynomial.RationalFunc,
	D *polynomial.DiffOperator,
) (LogTerm, bool, error) {
	if A == nil || basis == nil || basis.Extension == nil {
		return LogTerm{}, false, fmt.Errorf("logTermFromResidueDivisor: missing inputs")
	}
	if denom == nil || denom.Degree() == 0 {
		return LogTerm{}, false, nil
	}

	// A arrives UNSCALED here: the ramification factor is applied per class inside
	// residueDivisorByRamification, because a mixed pole denominator has no single r
	// (Ferratica-z5oz).
	div, err := residueDivisorByRamification(A, DPrime, denom, basis, c, D)
	candidateOnly := false
	if errors.Is(err, errResidueDivisorCandidateOnly) && div != nil {
		// Built over an uncertified place set: search a generator, conclude nothing.
		candidateOnly = true
		err = nil
		div.Descent = DivisorDescentUnknown
	}
	if errors.Is(err, ErrResidueDivisorUndecided) {
		// A typed decline: no divisor, so no principality question and no verdict; the caller
		// falls through to its other routes (Ferratica-0y53q.6/.7).
		return LogTerm{}, false, nil
	}
	if err != nil {
		return LogTerm{}, false, err
	}
	if div == nil || div.IsZero() {
		return LogTerm{}, false, nil
	}
	if len(div.ReducedOrders) == 0 && reducedOrderEvidenceProvider != nil {
		if evidence := reducedOrderEvidenceProvider(div, basis); len(evidence) > 0 {
			div.ReducedOrders = append([]ReducedDivisorOrder(nil), evidence...)
		}
	}

	gen, order, ok, err := principalDivisorGeneratorWithOrder(basis, div)
	if err != nil {
		if candidateOnly {
			// Evidence about a divisor that may miss or merge places is no evidence about the
			// integrand: decline instead of reporting it.
			return LogTerm{}, false, nil
		}
		return LogTerm{}, false, err
	}
	if !ok || gen == nil || order < 1 {
		return LogTerm{}, false, nil
	}

	coeff := c
	scale := 0
	if order > 1 {
		// l*[D] = (gen): the term contributes (c/l)*log(gen) (Trager Ch. 5).
		orderRF := polynomial.NewRationalConst(big.NewRat(int64(order), 1))
		coeff = c.Div(orderRF)
		scale = order
	}
	return LogTerm{
		Coeff:        coeff,
		Argument:     gen,
		ResidueScale: scale,
	}, true, nil
}

// residueDivisorWithPuiseux constructs the residue divisor D_c place by place. It is the legacy
// entry point: A is taken to carry the right eq (4.10) scaling at EVERY place over the pole
// support (classR = 0), so each place found enters with coefficient 1. Production code reaches
// residueDivisorWithPuiseuxClass through residueDivisorForClass with the class's own r.
func residueDivisorWithPuiseux(
	A *AlgebraicFunction,
	DPrime *polynomial.PolyOverField,
	denom *polynomial.PolyOverField,
	basis *IntegralBasis,
	c *polynomial.RationalFunc,
	D *polynomial.DiffOperator,
) (*Divisor, error) {
	return residueDivisorWithPuiseuxClass(A, DPrime, denom, basis, c, D, 0)
}

// residueDivisorWithPuiseuxClass constructs D_c = sum of the places over the pole support where
// the integrand has residue c (Trager Ch.5 §5.3; Ferratica-0y53q.6/.7).
//
// THE MEMBERSHIP TEST. By Trager Thm 5.2 (printed p.275) the residue of (A0/D) dx at a place P of
// branch index e_P over a simple root of D is the value of e_P A0/D' at P. With the class scaling
// A = r A0 of Schultz eq (4.10) (r = classR) a root c of the residue polynomial belongs to P iff
// (A/D')(P) = c, i.e.
//
//	ord_P(A - c D') >= 1,
//
// which is Prop 5.3 (printed p.277) at a place where x - x0 is a uniformizer. Prop 5.3 assumes no
// branch place lies over a root of D; at a branch place the condition is still order ONE in the
// local uniformizer, NOT order e_P: A is integral, so ord_P(A - c D') >= 0 and it is >= 1 exactly
// when the value at P vanishes. The old test demanded order e_P*mult and so dropped every
// ramified residue place: on y^2 = x^3 + k x, D(2y + log(3x + 2y)) lost the place over x = 0
// (e = 2, residue 1), leaving 1/(2x) unintegrated (review finding A3).
//
// THE COEFFICIENT. The residue at P is e_P (A0/D')(P) = (e_P / r) c, so P enters D_c with
// coefficient e_P / r: 1 when the class index is the place's own index (every place over a prime
// of a simple radical, where all places over the prime share e = n/gcd(n, v)), e_P when the class
// is unscaled (r = 1). A non-integral ratio means the class does not describe the place, and the
// construction declines. classR = 0 is the legacy entry (coefficient 1 everywhere).
//
// THE PLACES. Only POLE-SUPPORT primes can carry a residue (A is integral, so (A/D) dx is regular
// over any other prime). Over each of them EVERY place must be seen and its order decided
// exactly: over a linear prime the Newton-certified complete place set (RequireComplete,
// finite_point_places.go) with exactValuations; over a nonlinear prime the certified residue-field
// factorization of F mod p (sum of multiplicity*degree = n), each simple factor being one
// unramified place (Hensel / Kummer, Stichtenoth Thm 3.3.7 printed p.86) whose order is >= 1 iff
// the factor divides A - c D' mod p, and a multiple factor allowed only when it is the single
// totally ramified place of a simple radical y^n = g with gcd(n, v_p(g)) = 1 (n v_P(y) = e v_p(g)
// forces e = n), whose order is v_p(Norm(A - c D')). Anything else returns
// ErrResidueDivisorUndecided: a partial D_c must never be returned as THE divisor (A3/A4).
//
// CANDIDATE MODE. When the only defect is an uncertified place set -- a linear prime whose Newton
// certificate fails (the places it does list are tested through their branches), or a nonlinear
// prime whose residue-field factorization is not certified (the historic branch list) -- the
// divisor is returned together with errResidueDivisorCandidateOnly, which still matches
// ErrResidueDivisorUndecided. logTermFromResidueDivisor alone opts in: it searches a generator for
// it, discards any verdict, and leaves the log term to the exact derivative gate. This keeps the
// positive answers the historic, uncertified construction found, with no negative conclusion
// drawn from a divisor that may miss or merge places.
func residueDivisorWithPuiseuxClass(
	A *AlgebraicFunction,
	DPrime *polynomial.PolyOverField,
	denom *polynomial.PolyOverField,
	basis *IntegralBasis,
	c *polynomial.RationalFunc,
	D *polynomial.DiffOperator,
	classR int,
) (*Divisor, error) {
	if A == nil || basis == nil || basis.Extension == nil {
		return nil, fmt.Errorf("residueDivisorWithPuiseux: missing inputs")
	}
	if denom == nil || denom.Degree() == 0 {
		return nil, ErrResidueDivisorUnsupported
	}

	ext := basis.Extension
	n := 0
	if ext.MinimalPoly != nil {
		n = ext.MinimalPoly.Degree()
	}

	// Compute diff = A - c·D'
	term := DPrime.Mul(polynomial.NewPolyOverFieldConst(c))
	termRep, err := polyInBaseToAlgebraicRep(term, ext)
	if err != nil {
		return nil, err
	}
	diffRep := A.Rep.Sub(termRep)
	diffFunc := NewAlgebraicFunction(diffRep, ext)

	// A - c*D' can vanish IDENTICALLY, and then every place over a pole prime carries residue
	// exactly c, so all of them belong to the residue divisor. The zero function has no
	// valuation, so the per-place test below can neither be computed nor be allowed to fail:
	// it must be read as "the condition holds everywhere". residueDivisorFromIdeal has always
	// handled this case (its `norm.IsZero()` branch).
	//
	// It became reachable with Ferratica-42lj's ramification scaling: on y^2 = x^3 with
	// f = 1/x the eq (4.10) numerator is 2 and the residue is 2, so 2 - 2*D' = 2 - 2 = 0
	// exactly.
	diffIsZero := diffRep == nil || diffRep.IsZero()

	support, err := tragerSupportPolynomial(denom, DPrime)
	if err != nil {
		return nil, err
	}
	if support == nil || support.IsZero() || support.Degree() <= 0 {
		support = denom
	}

	candidates, err := residuePrimeCandidatesForDivisor(ext, basis, support)
	if err != nil {
		return nil, fmt.Errorf("residueDivisorWithPuiseux: candidate collection failed: %w", err)
	}

	coefficient := func(e int) (int, bool) {
		if e < 1 {
			e = 1
		}
		if classR <= 0 {
			return 1, true
		}
		if e%classR != 0 {
			return 0, false
		}
		return e / classR, true
	}

	d := NewDivisor(ext)
	uncertified := "" // why the divisor is only a candidate (empty: certified exact)
	for _, cand := range candidates {
		prime := cand.Prime
		if prime == nil || prime.IsZero() || prime.Degree() <= 0 {
			continue
		}
		if !residueCandidateIsPoleSupport(cand) {
			// A D_r prime seeded from the discriminant (Schultz Lemma 4.6) carries no pole, hence
			// no residue: letting the machinery answer for it put the ramified prime x^2+1 into the
			// residue divisor of f = 1/x on y^2 = x^3 + x when A - c*D' vanished identically, and
			// with the order-one test it could match any zero of A - c*D' there.
			continue
		}
		if cand.Mult != 1 {
			// Thm 5.2 needs simple roots of D (D'(x0) = C(x0)); the support is D/gcd(D, D').
			return nil, residueDivisorUndecided("pole support prime %v has multiplicity %d", prime, cand.Mult)
		}

		if prime.Degree() == 1 {
			roots, err := extractRootsOfFactor(prime)
			if err != nil || len(roots) != 1 {
				return nil, residueDivisorUndecided("no root of the linear pole prime %v", prime)
			}
			places, err := ComputePuiseuxPlacesAbove(ext, roots[0])
			if err != nil || places == nil {
				return nil, residueDivisorUndecided("places over %v: %v", prime, err)
			}
			var vals []int
			exactErr := places.RequireComplete()
			if exactErr == nil && !diffIsZero {
				vals, exactErr = places.exactValuations(diffFunc)
			}
			if exactErr != nil {
				// CANDIDATE ONLY: the places the enumeration does list, with the order-one test read
				// off their branches (a lower bound >= 1 is a proof of >= 1). The caller may search a
				// generator but must not conclude anything from the divisor.
				if uncertified == "" {
					uncertified = fmt.Sprintf("over %v: %v", prime, exactErr)
				}
				for branchIdx, place := range places.Places {
					if !diffIsZero {
						val, verr := place.PuiseuxValuation(diffFunc)
						if verr != nil || val < 1 {
							continue
						}
					}
					k, ok := coefficient(place.Ramification)
					if !ok {
						return nil, residueDivisorUndecided("a place of ramification %d over %v in residue class %d", place.Ramification, prime, classR)
					}
					d.AddPlace(Place{Kind: PlaceFinite, Prime: prime, BranchIdx: branchIdx}, k)
				}
				continue
			}
			for branchIdx, place := range places.Places {
				if !diffIsZero && vals[branchIdx] < 1 {
					continue
				}
				k, ok := coefficient(place.Ramification)
				if !ok {
					return nil, residueDivisorUndecided("a place of ramification %d over %v in residue class %d", place.Ramification, prime, classR)
				}
				d.AddPlace(Place{Kind: PlaceFinite, Prime: prime, BranchIdx: branchIdx}, k)
			}
			continue
		}

		// A nonlinear prime p(x): the places are the factors of F mod p over K_p = Q[x]/(p).
		branches, certified, err := finitePrimeBranchesFromResidueFieldCertified(ext, prime)
		if err != nil || len(branches) == 0 {
			return nil, residueDivisorUndecided("residue-field places over %v unavailable: %v", prime, err)
		}
		if !certified && uncertified == "" {
			// The historic branch list may merge places (Ferratica-peu9): CANDIDATE ONLY.
			uncertified = fmt.Sprintf("the residue-field factorization over %v is not certified complete", prime)
		}
		taint := func(format string, args ...interface{}) {
			if uncertified == "" {
				uncertified = fmt.Sprintf(format, args...)
			}
		}
		total := 0
		for _, br := range branches {
			if br.Factor == nil || br.Ramification < 1 {
				return nil, residueDivisorUndecided("malformed residue-field branch over %v", prime)
			}
			total += br.Ramification * br.Factor.Degree()
		}
		if total != n {
			// deg(F mod p) < n: y has a pole at a place over p that no factor describes.
			taint("the residue-field factorization over %v accounts for %d of %d", prime, total, n)
		}
		for branchIdx, br := range branches {
			e := 1
			satisfied := diffIsZero
			switch {
			case br.Ramification == 1:
				// One unramified place (a simple factor): ord >= 1 iff the factor divides A - c D'
				// modulo p.
				if !satisfied {
					val, err := valuationAtCertifiedResidueFieldBranch(ext, diffRep, br.Certificate)
					if err != nil {
						taint("order of A - c*D' over %v: %v", prime, err)
						continue
					}
					satisfied = val >= 1
				}
			case len(branches) == 1 && radicalSinglePlaceAtPrime(ext, prime):
				// The single totally ramified place: ord_P = v_p(Norm) (f(P|p) = 1).
				e = n
				if !satisfied {
					nv, ok := normOrderAtPrime(diffFunc, prime)
					if !ok {
						taint("norm order of A - c*D' over %v", prime)
						continue
					}
					satisfied = nv >= 1
				}
			default:
				// A multiple factor whose places are not determined: candidate only.
				taint("a multiple residue factor over %v that is not a single totally ramified place", prime)
				e = br.Ramification
				if !satisfied {
					val, err := valuationAtCertifiedResidueFieldBranch(ext, diffRep, br.Certificate)
					if err != nil {
						continue
					}
					satisfied = val >= 1
				}
			}
			if !satisfied {
				continue
			}
			k, ok := coefficient(e)
			if !ok {
				taint("a place of ramification %d over %v in residue class %d", e, prime, classR)
				continue
			}
			d.AddPlace(Place{Kind: PlaceFinite, Prime: prime, BranchIdx: branchIdx}, k)
		}
	}

	if uncertified != "" {
		return d, &residueDivisorCandidateOnlyError{reason: uncertified}
	}
	return d, nil
}

// radicalSinglePlaceAtPrime reports whether the model is a simple radical y^n = g with
// gcd(n, v_p(g)) = 1, so that exactly one place lies over p and it is totally ramified:
// n v_P(y) = e v_p(g) with gcd(n, v_p(g)) = 1 forces n | e, so e = n (the Eisenstein case of
// hessResolveFinitePrime; Stichtenoth Prop 3.7.3, printed p.122).
func radicalSinglePlaceAtPrime(ext *AlgebraicExtension, prime *polynomial.PolyOverField) bool {
	if ext == nil || prime == nil {
		return false
	}
	n, radicand, ok := simpleRadicalForm(ext.MinimalPoly, ext.ExtVar)
	if !ok || n < 2 || radicand == nil {
		return false
	}
	v := rationalFuncValuationAtPrime(radicand, prime, ext.BaseVar)
	if v == 0 {
		return false
	}
	return gcdInt(n, v) == 1
}

// normOrderAtPrime returns v_p(Norm(g)) = sum_{P | p} f(P | p) ord_P(g).
func normOrderAtPrime(g *AlgebraicFunction, prime *polynomial.PolyOverField) (int, bool) {
	if g == nil || g.Rep == nil || g.Rep.IsZero() || g.Extension == nil {
		return 0, false
	}
	norm, err := g.Norm()
	if err != nil || norm == nil || norm.IsZero() {
		return 0, false
	}
	baseVar := g.Extension.BaseVar
	return polynomialValuation(norm.Num, prime, baseVar) - polynomialValuation(norm.Den, prime, baseVar), true
}

// residueCandidateIsPoleSupport reports whether a candidate prime actually divides the pole
// support, as opposed to being seeded from the ramification classes D_r (Schultz Lemma 4.6).
// Only a pole prime can carry a residue.
func residueCandidateIsPoleSupport(cand residuePrimeCandidate) bool {
	return strings.HasPrefix(cand.Source, "support")
}

type residuePrimeCandidate struct {
	Prime        *polynomial.PolyOverField
	Mult         int
	Ramification int
	Source       string
}

type ramificationDivisorSequence struct {
	byRamification map[int]map[string]*polynomial.PolyOverField
	ramification   map[string]int
	source         map[string]string
	supportMult    map[string]int
}

func newRamificationDivisorSequence() *ramificationDivisorSequence {
	return &ramificationDivisorSequence{
		byRamification: make(map[int]map[string]*polynomial.PolyOverField),
		ramification:   make(map[string]int),
		source:         make(map[string]string),
		supportMult:    make(map[string]int),
	}
}

func (s *ramificationDivisorSequence) addPrime(prime *polynomial.PolyOverField, mult, ram int, source string, fromSupport bool) {
	if s == nil || prime == nil || prime.IsZero() || prime.Degree() <= 0 {
		return
	}
	if mult < 1 {
		mult = 1
	}
	if ram < 1 {
		ram = 1
	}
	key := prime.String()
	if fromSupport {
		if old, ok := s.supportMult[key]; !ok || old < mult {
			s.supportMult[key] = mult
		}
	}
	if old, ok := s.ramification[key]; ok && old > ram {
		ram = old
	}
	s.ramification[key] = ram
	if _, ok := s.byRamification[ram]; !ok {
		s.byRamification[ram] = make(map[string]*polynomial.PolyOverField)
	}
	s.byRamification[ram][key] = prime
	s.source[key] = mergeResidueCandidateSource(s.source[key], source)
}

func mergeResidueCandidateSource(oldSource, newSource string) string {
	if oldSource == "" {
		return newSource
	}
	if newSource == "" || oldSource == newSource {
		return oldSource
	}
	return oldSource + "+" + newSource
}

func computeRamificationDivisorSequence(
	ext *AlgebraicExtension,
	basis *IntegralBasis,
	support *polynomial.PolyOverField,
) (*ramificationDivisorSequence, error) {
	if ext == nil {
		return nil, fmt.Errorf("computeRamificationDivisorSequence: nil extension")
	}
	seq := newRamificationDivisorSequence()
	allPrimes := make(map[string]*polynomial.PolyOverField)
	supportPrimes := make(map[string]bool)
	supportMult := make(map[string]int)

	if support != nil && !support.IsZero() && support.Degree() > 0 {
		sqFactors, err := polynomial.Squarefree(support)
		if err != nil {
			return nil, fmt.Errorf("squarefree(support) failed: %w", err)
		}
		for mult := 1; mult < len(sqFactors); mult++ {
			for _, prime := range splitIntoIrreducibleFactors(sqFactors[mult]) {
				if prime == nil || prime.IsZero() || prime.Degree() <= 0 {
					continue
				}
				key := prime.String()
				allPrimes[key] = prime
				supportPrimes[key] = true
				if old, ok := supportMult[key]; !ok || old < mult {
					supportMult[key] = mult
				}
			}
		}
	}

	discPoly := discriminantFinitePrimePolynomial(basis, ext.BaseVar)
	if discPoly != nil && !discPoly.IsZero() && discPoly.Degree() > 0 {
		discFactors, err := polynomial.Squarefree(discPoly)
		if err == nil {
			for mult := 1; mult < len(discFactors); mult++ {
				for _, prime := range splitIntoIrreducibleFactors(discFactors[mult]) {
					if prime == nil || prime.IsZero() || prime.Degree() <= 0 {
						continue
					}
					key := prime.String()
					if _, ok := allPrimes[key]; !ok {
						allPrimes[key] = prime
					}
				}
			}
		}
	}

	for key, prime := range allPrimes {
		ram := ramificationIndexFromPlacesOrPrime(ext, basis, prime)
		if !supportPrimes[key] && ram <= 1 {
			// Lemma 4.6 support: extra finite primes are only needed when they lie
			// in some D_r with r > 1 (ramified branch places).
			continue
		}
		mult := supportMult[key]
		if mult < 1 {
			mult = 1
		}
		if supportPrimes[key] {
			src := "D_1"
			if ram > 1 {
				src = fmt.Sprintf("support+D_%d", ram)
			} else {
				src = "support"
			}
			seq.addPrime(prime, mult, ram, src, true)
			continue
		}
		seq.addPrime(prime, mult, ram, fmt.Sprintf("D_%d", ram), false)
	}

	return seq, nil
}

func ramificationIndexFromPlacesOrPrime(
	ext *AlgebraicExtension,
	basis *IntegralBasis,
	prime *polynomial.PolyOverField,
) int {
	if ext == nil || prime == nil || prime.IsZero() || prime.Degree() <= 0 {
		return 1
	}
	// For simple radical towers y^n = f(x), the valuation formula
	// e = n / gcd(n, v_p(f)) is exact and avoids false positives from
	// Puiseux branches that are split only after constant extension.
	if _, _, ok := simpleRadicalForm(ext.MinimalPoly, ext.ExtVar); ok {
		return ramificationIndexAtPrime(ext, prime)
	}
	maxRam := 1
	if prime.Degree() == 1 {
		roots, err := extractRootsOfFactor(prime)
		if err == nil && len(roots) > 0 {
			for _, root := range roots {
				places, err := ComputePuiseuxPlacesAbove(ext, root)
				if err != nil || places == nil {
					continue
				}
				for _, pl := range places.Places {
					if pl != nil && pl.Ramification > maxRam {
						maxRam = pl.Ramification
					}
				}
			}
		}
	} else {
		branches, err := finitePrimeBranchesFromResidueField(ext, prime)
		if err == nil {
			for _, br := range branches {
				if br.Ramification > maxRam {
					maxRam = br.Ramification
				}
			}
		}
	}
	if maxRam > 1 {
		return maxRam
	}
	return ramificationIndexLowerBoundAtPrime(ext, basis, prime)
}

// residuePrimeCandidatesForDivisor builds finite-prime candidates for residue
// divisor construction using the ramification divisor classes D_r (Schultz
// Lemma 4.6), rather than relying only on discriminant heuristics.
func residuePrimeCandidatesForDivisor(
	ext *AlgebraicExtension,
	basis *IntegralBasis,
	support *polynomial.PolyOverField,
) ([]residuePrimeCandidate, error) {
	if ext == nil {
		return nil, fmt.Errorf("residuePrimeCandidatesForDivisor: nil extension")
	}
	seq, err := computeRamificationDivisorSequence(ext, basis, support)
	if err != nil {
		return nil, err
	}
	out := make([]residuePrimeCandidate, 0, len(seq.ramification))
	for key, ram := range seq.ramification {
		prime := findPrimeInRamificationSeq(seq, key)
		if prime == nil {
			continue
		}
		mult := seq.supportMult[key]
		if mult < 1 {
			mult = 1
		}
		out = append(out, residuePrimeCandidate{
			Prime:        prime,
			Mult:         mult,
			Ramification: ram,
			Source:       seq.source[key],
		})
	}
	sort.Slice(out, func(i, j int) bool {
		return out[i].Prime.String() < out[j].Prime.String()
	})
	return out, nil
}

func findPrimeInRamificationSeq(seq *ramificationDivisorSequence, key string) *polynomial.PolyOverField {
	if seq == nil {
		return nil
	}
	for _, byPrime := range seq.byRamification {
		if prime, ok := byPrime[key]; ok {
			return prime
		}
	}
	return nil
}

// discriminantFinitePrimePolynomial extracts the base-variable polynomial whose
// zeros are the finite discriminant primes.
func discriminantFinitePrimePolynomial(basis *IntegralBasis, baseVar string) *polynomial.PolyOverField {
	if basis == nil || basis.Discriminant == nil || basis.Discriminant.IsZero() {
		return nil
	}

	disc := basis.Discriminant
	if disc.Var == baseVar && disc.Degree() > 0 {
		return disc
	}

	// Integral-basis code often stores discriminant as a constant PolyOverField
	// whose constant is a RationalFunc in baseVar.
	if disc.Degree() == 0 && disc.Const != nil {
		numPoly, err := polyMVToPolyOverField(disc.Const.Num, baseVar)
		if err == nil {
			return numPoly
		}
	}

	return nil
}

func splitIntoIrreducibleFactors(factor *polynomial.PolyOverField) []*polynomial.PolyOverField {
	if factor == nil || factor.IsZero() || factor.Degree() <= 0 {
		return nil
	}
	var factors []*polynomial.PolyOverField
	queue := []*polynomial.PolyOverField{factor}
	for len(queue) > 0 {
		f := queue[0]
		queue = queue[1:]
		if f == nil || f.IsZero() || f.Degree() <= 0 {
			continue
		}
		if f.Degree() == 1 {
			factors = append(factors, f)
			continue
		}
		subFactors, err := polynomial.FactorUnivariateQ(f)
		if err != nil || len(subFactors) == 0 || len(subFactors) == 1 {
			factors = append(factors, f)
			continue
		}
		for _, sf := range subFactors {
			if sf == nil || sf.IsZero() || sf.Degree() <= 0 {
				continue
			}
			queue = append(queue, sf)
		}
	}
	if len(factors) == 0 {
		return []*polynomial.PolyOverField{factor}
	}
	return factors
}

func ramificationIndexLowerBoundAtPrime(ext *AlgebraicExtension, basis *IntegralBasis, prime *polynomial.PolyOverField) int {
	e := ramificationIndexAtPrime(ext, prime)
	if e > 1 {
		return e
	}
	// Conservative default: if the prime divides the discriminant of an integral basis,
	// the extension is ramified at some place above prime, so e >= 2.
	if basis != nil && basis.Discriminant != nil && prime != nil && prime.Degree() > 0 {
		val := polynomialValuation(basis.Discriminant.ToPolyMV(), prime, ext.BaseVar)
		if val > 0 {
			return 2
		}
	}
	return 1
}

// ramificationIndexAtPrime returns a conservative lower bound for v_P(p(x)),
// where P is a place above the x-prime p(x). This is used to decide whether
// an algebraic function is divisible by p(x) in the local ring at P.
//
// For simple radicals y^n = f(x), this is exact for primes with v_p(f) != 0.
// For other cases we return 1 (unramified default).
func ramificationIndexAtPrime(ext *AlgebraicExtension, prime *polynomial.PolyOverField) int {
	if ext == nil || prime == nil || prime.IsZero() || prime.Degree() <= 0 {
		return 1
	}
	n, radicand, ok := simpleRadicalForm(ext.MinimalPoly, ext.ExtVar)
	if !ok || n <= 1 || radicand == nil {
		return 1
	}

	v := rationalFuncValuationAtPrime(radicand, prime, ext.BaseVar)
	if v == 0 {
		return 1
	}
	absV := v
	if absV < 0 {
		absV = -absV
	}
	g := int(new(big.Int).GCD(nil, nil, big.NewInt(int64(n)), big.NewInt(int64(absV))).Int64())
	if g <= 0 {
		return 1
	}
	return n / g
}

// simpleRadicalForm detects minimal polynomials of the form y^n - f(x) with no
// intermediate y terms. It returns (n, f(x), true) when detected.
func simpleRadicalForm(minPoly *polynomial.PolyOverField, extVar string) (int, *polynomial.RationalFunc, bool) {
	if minPoly == nil || minPoly.IsZero() || minPoly.Degree() <= 1 {
		return 0, nil, false
	}
	if minPoly.Var != "" && minPoly.Var != extVar {
		return 0, nil, false
	}
	// Must be monic y^n + const with exactly one head term.
	if minPoly.Head == nil || minPoly.Head.Next != nil {
		return 0, nil, false
	}
	if minPoly.Head.Exp <= 1 || minPoly.Head.Coeff == nil || !minPoly.Head.Coeff.IsOne() {
		return 0, nil, false
	}
	if minPoly.Const == nil {
		return 0, nil, false
	}
	n := minPoly.Head.Exp
	// minPoly = y^n + const, so y^n = -const.
	return n, minPoly.Const.Neg(), true
}

func rationalFuncValuationAtPrime(r *polynomial.RationalFunc, prime *polynomial.PolyOverField, baseVar string) int {
	if r == nil || prime == nil || prime.IsZero() {
		return 0
	}
	numVal := polynomialValuation(r.Num, prime, baseVar)
	denVal := polynomialValuation(r.Den, prime, baseVar)
	return numVal - denVal
}

// isRamifiedFactor checks if a prime factor p(x) is ramified in the extension.
// A prime is ramified if the discriminant of the minimal polynomial vanishes at p.
func isRamifiedFactor(p *polynomial.PolyOverField, ext *AlgebraicExtension) bool {
	if ext == nil || ext.MinimalPoly == nil {
		return false
	}

	// For hyperelliptic y^2 = f(x), ramification occurs where f has a zero
	// More generally, where the discriminant of minpoly over p vanishes

	// Simplified check: for quadratic extensions y^2 - f(x),
	// ramification occurs where f(x) ≡ 0 mod p(x)
	if ext.MinimalPoly.Degree() == 2 {
		if ext.MinimalPoly.Const != nil {
			fRat := ext.MinimalPoly.Const.Neg() // f from y^2 - f = 0
			fPoly, err := polyMVToPolyOverField(fRat.Num, ext.BaseVar)
			if err != nil {
				return false
			}

			// Check if p divides f (i.e., f ≡ 0 mod p)
			_, rem, err := polynomial.PolyDivide(fPoly, p)
			if err != nil {
				return false
			}
			return rem.IsZero()
		}
	}

	return false
}

// extractRootsOfFactor finds the roots of a polynomial factor.
// For linear factors (x - a), returns the root directly.
// For higher degree factors, returns nil (requires algebraic extension).
func extractRootsOfFactor(factor *polynomial.PolyOverField) ([]*polynomial.RationalFunc, error) {
	if factor == nil || factor.IsZero() {
		return nil, fmt.Errorf("extractRootsOfFactor: nil or zero factor")
	}

	deg := factor.Degree()
	if deg == 0 {
		return nil, nil // Constant factor has no roots
	}

	if deg == 1 {
		// Linear factor: x - a or a*x + b
		// Root is -b/a
		lc := factor.LeadingCoeff()
		if lc == nil || lc.IsZero() {
			return nil, fmt.Errorf("extractRootsOfFactor: zero leading coefficient")
		}

		constTerm := factor.Const
		if constTerm == nil {
			constTerm = polynomial.NewRationalZero()
		}

		// root = -constTerm / lc
		root := constTerm.Neg().Div(lc)
		return []*polynomial.RationalFunc{root}, nil
	}

	// For higher degree factors, we would need to find algebraic roots
	// Return nil to trigger fallback to norm-based approach
	return nil, fmt.Errorf("extractRootsOfFactor: degree %d > 1 not supported", deg)
}

type finitePrimeBranch struct {
	Factor       *polynomial.PolyOverField
	Ramification int
	Certificate  *ResidueFieldBranchCertificate
}

// ResidueFieldBranchCertificate records the exact local branch data for a
// finite prime p(x) whose roots are not represented explicitly. The branch is
// represented by an irreducible factor of F(x,y) in (Q[x]/p)[y], and its
// ramification/multiplicity is certified by exact repeated division there.
//
// This is the residue-field analogue of PuiseuxPlaceCertificate for nonlinear
// finite primes. It follows Trager Ch.5 finite-place residue construction:
// branches above denominator primes are local places, not bare array indices.
type ResidueFieldBranchCertificate struct {
	Prime                           *polynomial.PolyOverField
	Factor                          *polynomial.PolyOverField
	Ramification                    int
	CheckedDivisibility             bool
	DividesReducedMinimalPolynomial bool
	SourceCitations                 []string
}

// finitePrimeBranchesFromResidueField decomposes places above an irreducible
// finite prime p(x) by factoring the defining polynomial F(x,y) modulo p in
// k[x]/(p)[y]. Distinct factors correspond to branches; multiplicity gives a
// ramification index lower bound.
func finitePrimeBranchesFromResidueField(
	ext *AlgebraicExtension,
	prime *polynomial.PolyOverField,
) ([]finitePrimeBranch, error) {
	if ext == nil || ext.MinimalPoly == nil || prime == nil || prime.IsZero() || prime.Degree() <= 0 {
		return nil, fmt.Errorf("finitePrimeBranchesFromResidueField: missing inputs")
	}
	if ext.BaseVar == "" || ext.ExtVar == "" || prime.Var == "" {
		return nil, fmt.Errorf("finitePrimeBranchesFromResidueField: missing variable names")
	}

	minPolyMod, err := reducePolyOverFieldCoeffModPrime(ext.MinimalPoly, prime)
	if err != nil {
		return nil, err
	}
	if minPolyMod == nil || minPolyMod.IsZero() || minPolyMod.Degree() <= 0 {
		return nil, fmt.Errorf("finitePrimeBranchesFromResidueField: reduced minimal polynomial is zero")
	}

	factors, err := polynomial.FactorOverNumberField(minPolyMod, prime, prime.Var, ext.ExtVar)
	if err != nil || len(factors) == 0 {
		return nil, fmt.Errorf("finitePrimeBranchesFromResidueField: factoring failed: %w", err)
	}

	type countedBranch struct {
		factor *polynomial.PolyOverField
		count  int
	}
	byKey := make(map[string]*countedBranch)
	keys := make([]string, 0, len(factors))
	for _, f := range factors {
		if f == nil || f.IsZero() || f.Degree() <= 0 {
			continue
		}
		monic, err := polynomial.MakeMonicInK(f, prime, prime.Var, ext.ExtVar)
		if err != nil || monic == nil || monic.IsZero() {
			monic = f
		}
		key := monic.String()
		if _, ok := byKey[key]; !ok {
			byKey[key] = &countedBranch{factor: monic}
			keys = append(keys, key)
		}
		byKey[key].count++
	}

	sort.Strings(keys)
	branches := make([]finitePrimeBranch, 0, len(keys))
	for _, key := range keys {
		cb := byKey[key]
		if cb == nil || cb.factor == nil || cb.factor.IsZero() || cb.factor.Degree() <= 0 {
			continue
		}
		cert, err := certifyResidueFieldBranch(minPolyMod, prime, cb.factor, cb.count, ext.ExtVar)
		if err != nil {
			return nil, err
		}
		branches = append(branches, finitePrimeBranch{
			Factor:       cert.Factor,
			Ramification: cert.Ramification,
			Certificate:  cert,
		})
	}
	if len(branches) == 0 {
		return nil, fmt.Errorf("finitePrimeBranchesFromResidueField: no branch factors")
	}
	return branches, nil
}

func certifyResidueFieldBranch(
	reducedMinimalPoly *polynomial.PolyOverField,
	prime *polynomial.PolyOverField,
	factor *polynomial.PolyOverField,
	factorizerMultiplicity int,
	mainVar string,
) (*ResidueFieldBranchCertificate, error) {
	if reducedMinimalPoly == nil || reducedMinimalPoly.IsZero() || prime == nil || prime.IsZero() || factor == nil || factor.IsZero() {
		return nil, fmt.Errorf("certifyResidueFieldBranch: missing inputs")
	}
	if factor.Degree() <= 0 {
		return nil, fmt.Errorf("certifyResidueFieldBranch: branch factor must have positive degree")
	}
	if mainVar == "" {
		mainVar = factor.Var
	}
	if mainVar == "" {
		return nil, fmt.Errorf("certifyResidueFieldBranch: missing branch variable")
	}

	cur := reducedMinimalPoly
	multiplicity := 0
	maxIter := reducedMinimalPoly.Degree() + 1
	for iter := 0; iter < maxIter; iter++ {
		if cur == nil || cur.IsZero() || cur.Degree() < factor.Degree() {
			break
		}
		q, r, err := polynomial.PolyDivideInKFull(cur, factor, prime, prime.Var, mainVar)
		if err != nil {
			return nil, fmt.Errorf("certifyResidueFieldBranch: exact branch division failed: %w", err)
		}
		if r == nil || !r.IsZero() {
			break
		}
		multiplicity++
		cur = q
	}
	if multiplicity < 1 {
		return nil, fmt.Errorf("certifyResidueFieldBranch: branch factor %s does not divide reduced minimal polynomial %s", factor, reducedMinimalPoly)
	}
	if factorizerMultiplicity > 0 && multiplicity < factorizerMultiplicity {
		return nil, fmt.Errorf("certifyResidueFieldBranch: certified multiplicity %d is less than factorizer multiplicity %d for %s", multiplicity, factorizerMultiplicity, factor)
	}

	return &ResidueFieldBranchCertificate{
		Prime:                           prime,
		Factor:                          factor,
		Ramification:                    multiplicity,
		CheckedDivisibility:             true,
		DividesReducedMinimalPolynomial: true,
		SourceCitations: []string{
			"Trager/images/Chapter 5/page_274.png: finite-place residue computation uses branches over denominator primes and local ramification.",
		},
	}, nil
}

func reducePolyOverFieldCoeffModPrime(
	p *polynomial.PolyOverField,
	prime *polynomial.PolyOverField,
) (*polynomial.PolyOverField, error) {
	if p == nil || p.IsZero() {
		return polynomial.NewPolyOverFieldZero(), nil
	}
	if prime == nil || prime.IsZero() || prime.Degree() <= 0 {
		return nil, fmt.Errorf("reducePolyOverFieldCoeffModPrime: invalid prime")
	}

	res := polynomial.NewPolyOverFieldZero()
	if p.Const != nil && !p.Const.IsZero() {
		c, err := reduceRatModPoly(p.Const, prime)
		if err != nil {
			return nil, err
		}
		if c != nil && !c.IsZero() {
			res = res.Add(polynomial.NewPolyOverFieldConst(c))
		}
	}
	for t := p.Head; t != nil; t = t.Next {
		if t.Coeff == nil || t.Coeff.IsZero() {
			continue
		}
		c, err := reduceRatModPoly(t.Coeff, prime)
		if err != nil {
			return nil, err
		}
		if c == nil || c.IsZero() {
			continue
		}
		res = res.Add(polynomial.NewPolyOverFieldMonomial(p.Var, c, t.Exp))
	}
	return res, nil
}

func valuationAtCertifiedResidueFieldBranch(
	ext *AlgebraicExtension,
	rep *polynomial.PolyOverField,
	cert *ResidueFieldBranchCertificate,
) (int, error) {
	if cert == nil || cert.Prime == nil || cert.Factor == nil || cert.Factor.IsZero() {
		return 0, fmt.Errorf("valuationAtCertifiedResidueFieldBranch: missing branch certificate")
	}
	if !cert.CheckedDivisibility || !cert.DividesReducedMinimalPolynomial || cert.Ramification < 1 {
		return 0, fmt.Errorf("valuationAtCertifiedResidueFieldBranch: uncertified residue-field branch")
	}
	return valuationAtResidueFieldBranch(ext, rep, cert.Prime, cert.Factor)
}

// valuationAtResidueFieldBranch estimates v_P(f) for a place P over prime p(x)
// associated with a residue-field branch factor g(y) by counting the exponent of
// g dividing f mod p in k[x]/(p)[y].
func valuationAtResidueFieldBranch(
	ext *AlgebraicExtension,
	rep *polynomial.PolyOverField,
	prime *polynomial.PolyOverField,
	branchFactor *polynomial.PolyOverField,
) (int, error) {
	if ext == nil || rep == nil || prime == nil || prime.IsZero() || branchFactor == nil || branchFactor.IsZero() {
		return 0, fmt.Errorf("valuationAtResidueFieldBranch: missing inputs")
	}

	reduced, err := reducePolyOverFieldCoeffModPrime(rep, prime)
	if err != nil {
		return 0, err
	}
	if reduced == nil || reduced.IsZero() {
		return int(^uint(0) >> 2), nil
	}

	cur := reduced
	val := 0
	deg := reduced.Degree()
	if deg < 1 {
		deg = 1
	}
	maxIter := 2*deg + 16
	for iter := 0; iter < maxIter; iter++ {
		if cur == nil || cur.IsZero() || cur.Degree() < branchFactor.Degree() {
			break
		}
		q, r, err := polynomial.PolyDivideInKFull(cur, branchFactor, prime, prime.Var, ext.ExtVar)
		if err != nil || r == nil || !r.IsZero() {
			break
		}
		val++
		cur = q
	}
	return val, nil
}

// hyperellipticConjugatePairGenerator constructs a generator for divisors of the exact
// shape n·P₊ − n·P₋, where P± are the two conjugate branch places over ONE nonlinear pole
// prime q(x) of a quadratic radical curve y² = M(x) (the hyperelliptic involution swaps
// them). The general Riemann-Roch span is not exact for branch conditions over a shared
// nonlinear prime — for Hearn #13 (Ferratica-34en: residues ±5/2 over 2x²−1 on
// y² = x⁴+4x³+2x²+1, the atanh term) it degenerated to a naive monomial span and the
// combined-divisor route failed.
//
// Construction (classical norm equation): Hensel-lift the branch root y ≡ r (mod q) to
// r_n with r_n² ≡ M (mod qⁿ); then N + D·y vanishes to order n along P₊ exactly when
// N + D·r_n ≡ 0 (mod qⁿ) — a LINEAR system over Q in the coefficients of N, D. With the
// degree profile balancing deg(N²) = deg(qⁿ) = deg(D²M), the norm N² − D²M is forced to
// c·qⁿ, so div(N+Dy) = n·P₊ − (infinity part) and u = (N+Dy)/(N−Dy) has divisor exactly
// n·P₊ − n·P₋. The candidate is only returned after the caller's place-by-place divisor
// verification, so an imperfect profile can never produce a wrong generator.
func hyperellipticConjugatePairGenerator(basis *IntegralBasis, target *Divisor) (*AlgebraicFunction, bool) {
	if basis == nil || basis.Extension == nil || target == nil || len(target.Coeffs) != 2 {
		return nil, false
	}
	ext := basis.Extension
	if ext.MinimalPoly == nil || ext.MinimalPoly.Degree() != 2 {
		return nil, false
	}
	// y² = M(x) with polynomial M.
	mMV, okM := extensionRadicand(ext)
	if !okM || mMV == nil {
		return nil, false
	}
	M, err := polyMVToPolyOverField(mMV, ext.BaseVar)
	if err != nil || M == nil || M.Degree() < 1 {
		return nil, false
	}

	// Shape: exactly two finite places over the SAME prime, opposite weights ±n.
	var places []Place
	var weights []int
	for pl, w := range target.Coeffs {
		if !pl.IsFinite() || pl.Prime == nil || w == 0 {
			return nil, false
		}
		places = append(places, pl)
		weights = append(weights, w)
	}
	if len(places) != 2 || places[0].Prime.String() != places[1].Prime.String() ||
		places[0].BranchIdx == places[1].BranchIdx || weights[0]+weights[1] != 0 {
		return nil, false
	}
	q := places[0].Prime
	if q.Degree() < 1 {
		return nil, false
	}
	// Linear primes are NOT "fully handled by the exact span" as previously assumed. For
	// int((1+x)/((-2+x)*sqrt(1+x^3))) on y^2 = x^3+1 the residue divisor is P+ - P- over the
	// LINEAR prime x-2, and riemannRochBasisGeneralExact returns an empty span at every
	// order 1..12 with decided=false — neither a generator nor a proof of non-principality.
	// The norm-equation construction below handles that shape directly, so it must not be
	// gated on q.Degree() >= 2 (Ferratica-xclo).
	n := weights[0]
	plusIdx := places[0].BranchIdx
	if n < 0 {
		n = -n
		plusIdx = places[1].BranchIdx
	}

	// Branch roots from the residue-field factorization (ordering matches the BranchIdx
	// convention used by residueDivisorWithPuiseux via finitePrimeBranchesFromResidueField).
	branches, berr := finitePrimeBranchesFromResidueField(ext, q)
	if berr != nil || len(branches) != 2 || plusIdx >= len(branches) {
		return nil, false
	}
	bf := branches[plusIdx].Factor
	if bf == nil || bf.Degree() != 1 {
		return nil, false
	}
	// Monic linear factor y − r  ⇒  r = −const.
	r := polynomial.NewPolyOverFieldZero()
	if bf.Const != nil {
		rr := polynomial.RationalFuncToPolyOverField(bf.Const.Neg(), ext.BaseVar)
		if rr == nil {
			return nil, false
		}
		r = rr
	}
	rBase := r // branch root mod q, kept for the branch-separation certificate

	// q^n and the Hensel lift r_n with r_n² ≡ M (mod qⁿ).
	qn := polynomial.NewPolyOverFieldConst(polynomial.NewRationalOne())
	for i := 0; i < n; i++ {
		qn = qn.Mul(q)
	}
	modQn := func(p *polynomial.PolyOverField) (*polynomial.PolyOverField, bool) {
		_, rem, derr := polynomial.PolyDivide(p, qn)
		if derr != nil || rem == nil {
			return nil, false
		}
		return rem, true
	}
	// Newton iteration: r ← r − (r²−M)·(2r)⁻¹ (mod qⁿ), inverse via extended Euclid.
	for iter := 0; iter < n+2; iter++ {
		res := r.Mul(r).Sub(M)
		res, okR := modQn(res)
		if !okR {
			return nil, false
		}
		if res.IsZero() {
			break
		}
		twoR := r.Mul(polynomial.NewPolyOverFieldConst(polynomial.NewRationalConst(big.NewRat(2, 1))))
		inv, okI := polyInverseModulo(twoR, qn)
		if !okI {
			return nil, false
		}
		delta := res.Mul(inv)
		delta, okR = modQn(delta)
		if !okR {
			return nil, false
		}
		r = r.Sub(delta)
		if r, okR = modQn(r); !okR {
			return nil, false
		}
	}
	if chk, okC := modQn(r.Mul(r).Sub(M)); !okC || !chk.IsZero() {
		return nil, false
	}

	// Degree profiles: deg(N²) = n·deg(q) = deg(D²·M) balances the norm to c·qⁿ.
	nq := n * q.Degree()
	dM := M.Degree()
	profiles := [][2]int{}
	for _, dN := range []int{nq / 2, (nq + 1) / 2, nq/2 + 1} {
		dD := dN - (dM+1)/2
		for _, d := range []int{dD, dD + 1, dD - 1} {
			if dN >= 0 && d >= 0 {
				profiles = append(profiles, [2]int{dN, d})
			}
		}
	}

	for _, prof := range profiles {
		dN, dD := prof[0], prof[1]
		unknowns := dN + dD + 2
		rows := n * q.Degree()
		if unknowns < 2 || unknowns > 40 {
			continue
		}
		// Condition: N(x) + D(x)·r_n(x) ≡ 0 (mod qⁿ). Column j < dN+1 ↦ x^j; column
		// dN+1+j ↦ x^j·r_n. Coefficients extracted after reduction mod qⁿ.
		mat := make([][]*big.Rat, rows)
		for i := range mat {
			mat[i] = make([]*big.Rat, unknowns)
			for j := range mat[i] {
				mat[i][j] = big.NewRat(0, 1)
			}
		}
		colPoly := func(j int) (*polynomial.PolyOverField, bool) {
			mono := polynomial.NewPolyOverFieldMonomial(ext.BaseVar, polynomial.NewRationalOne(), j%(dN+1))
			if j <= dN {
				return mono, true
			}
			mono = polynomial.NewPolyOverFieldMonomial(ext.BaseVar, polynomial.NewRationalOne(), j-dN-1)
			return modQn(mono.Mul(r))
		}
		okBuild := true
		for j := 0; j < unknowns; j++ {
			cp, okC := colPoly(j)
			if !okC {
				okBuild = false
				break
			}
			if cp.Const != nil && !cp.Const.IsZero() {
				if v, okV := ratFromConstRationalFunc(cp.Const); okV {
					mat[0][j] = v
				} else {
					okBuild = false
					break
				}
			}
			for t := cp.Head; t != nil; t = t.Next {
				if t.Exp >= rows {
					okBuild = false
					break
				}
				v, okV := ratFromConstRationalFunc(t.Coeff)
				if !okV {
					okBuild = false
					break
				}
				mat[t.Exp][j] = v
			}
			if !okBuild {
				break
			}
		}
		if !okBuild {
			continue
		}
		for _, vec := range ratNullspaceBasis(mat, unknowns) {
			N := polynomial.NewPolyOverFieldZero()
			Dp := polynomial.NewPolyOverFieldZero()
			for j := 0; j <= dN; j++ {
				if vec[j].Sign() != 0 {
					N = N.Add(polynomial.NewPolyOverFieldMonomial(ext.BaseVar, polynomial.NewRationalConst(vec[j]), j))
				}
			}
			for j := 0; j <= dD; j++ {
				if vec[dN+1+j].Sign() != 0 {
					Dp = Dp.Add(polynomial.NewPolyOverFieldMonomial(ext.BaseVar, polynomial.NewRationalConst(vec[dN+1+j]), j))
				}
			}
			if Dp.IsZero() {
				continue
			}
			// EXACT CERTIFICATE (the general place-valuation machinery mishandles
			// quotient functions at branch places over nonlinear primes, so the
			// construction certifies itself):
			//  (1) Norm equation: N² − D²·M = c·qⁿ exactly (c a nonzero constant) —
			//      all finite zeros of (N+Dy)(N−Dy) lie over q with total order n·deg q.
			//  (2) Branch separation: (N − D·r) ≢ 0 (mod q) — combined with (1) and the
			//      built-in congruence N + D·r ≡ 0 (mod qⁿ) this forces
			//      ord_{P₊}(N+Dy) = n and ord_{P₋}(N+Dy) = 0 exactly.
			//  (3) Infinity balance (even-degree M, split infinity): 2·deg N = n·deg q
			//      and lead(N)² ≠ lead(D)²·lead(M), so N±Dy have full pole order at both
			//      infinite places and u = (N+Dy)/(N−Dy) is a unit there. Odd-degree M
			//      has a single involution-fixed infinite place where the quotient's
			//      contributions cancel identically.
			// The caller re-verifies the assembled log part against h by the exact
			// completion, so no unsound term can escape even if a profile slips through.
			norm := N.Mul(N).Sub(Dp.Mul(Dp).Mul(M))
			quoC, remC, derrN := polynomial.PolyDivide(norm, qn)
			if derrN != nil || remC == nil || !remC.IsZero() || quoC == nil || quoC.IsZero() {
				continue
			}
			// Condition (1) admits a cofactor supported ENTIRELY on ramification, not just a
			// constant. If every irreducible factor of the cofactor divides M (and M is
			// squarefree, so those roots are simple), each such place P is fixed by the
			// involution y -> -y and contributes NOTHING to div(u):
			//   ord_P(x-a) = 2 and ord_P(y) = 1, so ord_P(N) is even while ord_P(D*y) is odd.
			//   The two are never equal, hence ord_P(N±D*y) = min(ord_P(N), ord_P(D*y)) is the
			//   SAME for both signs and cancels in u = (N+D*y)/(N-D*y).
			// The same parity argument covers the single involution-fixed infinite place when
			// deg(M) is odd: ord(N) is even, ord(D*y) = -2*deg(D) - deg(M) is odd.
			// For EVEN deg(M) infinity splits into two places and the degree/leading-coefficient
			// balance below is what controls them, so a cofactor is not admitted there.
			//
			// Without this, the correct generator for the reproducer above is rejected:
			// N = (1/3)(1+x)^2, D = 1 gives N^2 - D^2*M = (1/9)(x+1)(x-2)^3, whose cofactor
			// (x+1) divides M = x^3+1 and is exactly the ramified place over x = -1.
			if quoC.Degree() != 0 {
				if M.Degree()%2 == 0 || !polyOverFieldIsSquarefree(M) ||
					!cofactorSupportedOnRamification(quoC, M) {
					continue
				}
			} else if quoC.Const == nil || quoC.Const.IsZero() {
				continue
			}
			sep := N.Sub(Dp.Mul(rBase))
			_, sepRem, derrS := polynomial.PolyDivide(sep, q)
			if derrS != nil || sepRem == nil || sepRem.IsZero() {
				continue
			}
			if M.Degree()%2 == 0 {
				if 2*N.Degree() != n*q.Degree() {
					continue
				}
				lnN, okN := ratFromConstRationalFunc(N.LeadingCoeff())
				lnD, okD := ratFromConstRationalFunc(Dp.LeadingCoeff())
				lnM, okM2 := ratFromConstRationalFunc(M.LeadingCoeff())
				if !okN || !okD || !okM2 {
					continue
				}
				lhs := new(big.Rat).Mul(lnN, lnN)
				rhs := new(big.Rat).Mul(new(big.Rat).Mul(lnD, lnD), lnM)
				if lhs.Cmp(rhs) == 0 {
					continue
				}
			}
			nAlg, aerr := polyInBaseToAlgebraicRep(N, ext)
			if aerr != nil {
				continue
			}
			dAlg, derr2 := polyInBaseToAlgebraicRep(Dp, ext)
			if derr2 != nil {
				continue
			}
			yMono := polynomial.NewPolyOverFieldMonomial(ext.ExtVar, polynomial.NewRationalOne(), 1)
			plus := NewAlgebraicFunction(nAlg.Add(dAlg.Mul(yMono)), ext)
			minus := NewAlgebraicFunction(nAlg.Sub(dAlg.Mul(yMono)), ext)
			minusInv, ierr := minus.Inv()
			if ierr != nil {
				continue
			}
			cand := plus.Mul(minusInv)
			return cand, true
		}
	}
	return nil, false
}

// polyInverseModulo computes a⁻¹ mod m in Q[x] by the extended Euclidean algorithm.
func polyInverseModulo(a, m *polynomial.PolyOverField) (*polynomial.PolyOverField, bool) {
	r0 := m
	_, r1, err := polynomial.PolyDivide(a, m)
	if err != nil || r1 == nil || r1.IsZero() {
		return nil, false
	}
	s0 := polynomial.NewPolyOverFieldZero()
	s1 := polynomial.NewPolyOverFieldConst(polynomial.NewRationalOne())
	for r1.Degree() > 0 {
		quo, rem, derr := polynomial.PolyDivide(r0, r1)
		if derr != nil || rem == nil {
			return nil, false
		}
		s2 := s0.Sub(quo.Mul(s1))
		r0, r1 = r1, rem
		s0, s1 = s1, s2
		if r1.IsZero() {
			return nil, false
		}
	}
	c := r1.Const
	if c == nil || c.IsZero() {
		return nil, false
	}
	inv := polynomial.NewPolyOverFieldConst(polynomial.NewRationalOne().Div(c))
	out := s1.Mul(inv)
	_, rem, derr := polynomial.PolyDivide(out, m)
	if derr != nil || rem == nil {
		return nil, false
	}
	return rem, true
}

// ratNullspaceBasis computes a basis of {v : M v = 0} over Q by Gauss-Jordan elimination.
func ratNullspaceBasis(mat [][]*big.Rat, cols int) [][]*big.Rat {
	rows := len(mat)
	m := make([][]*big.Rat, rows)
	for i := range mat {
		m[i] = make([]*big.Rat, cols)
		for j := range mat[i] {
			m[i][j] = new(big.Rat).Set(mat[i][j])
		}
	}
	pivotCol := make([]int, 0, rows)
	rank := 0
	for c := 0; c < cols && rank < rows; c++ {
		sel := -1
		for r := rank; r < rows; r++ {
			if m[r][c].Sign() != 0 {
				sel = r
				break
			}
		}
		if sel < 0 {
			continue
		}
		m[rank], m[sel] = m[sel], m[rank]
		inv := new(big.Rat).Inv(m[rank][c])
		for j := c; j < cols; j++ {
			m[rank][j].Mul(m[rank][j], inv)
		}
		for r := 0; r < rows; r++ {
			if r == rank || m[r][c].Sign() == 0 {
				continue
			}
			f := new(big.Rat).Set(m[r][c])
			for j := c; j < cols; j++ {
				t := new(big.Rat).Mul(f, m[rank][j])
				m[r][j].Sub(m[r][j], t)
			}
		}
		pivotCol = append(pivotCol, c)
		rank++
	}
	isPivot := make([]bool, cols)
	for _, c := range pivotCol {
		isPivot[c] = true
	}
	var basis [][]*big.Rat
	for c := 0; c < cols; c++ {
		if isPivot[c] {
			continue
		}
		v := make([]*big.Rat, cols)
		for j := range v {
			v[j] = big.NewRat(0, 1)
		}
		v[c] = big.NewRat(1, 1)
		for r, pc := range pivotCol {
			v[pc] = new(big.Rat).Neg(m[r][c])
		}
		basis = append(basis, v)
	}
	return basis
}

// cofactorSupportedOnRamification reports whether every irreducible factor of c divides M,
// i.e. whether the cofactor's places are all ramified in y^2 = M(x). It strips shared factors
// repeatedly rather than factoring, so it is exact and cheap.
func cofactorSupportedOnRamification(c, M *polynomial.PolyOverField) bool {
	if c == nil || M == nil || c.IsZero() || M.Degree() < 1 {
		return false
	}
	cur := c
	for cur.Degree() > 0 {
		g, err := polynomial.PolyGCD(cur, M)
		if err != nil || g == nil || g.Degree() < 1 {
			return false
		}
		quo, rem, derr := polynomial.PolyDivide(cur, g)
		if derr != nil || rem == nil || !rem.IsZero() || quo == nil || quo.IsZero() {
			return false
		}
		cur = quo
	}
	return !cur.IsZero()
}

// polyOverFieldIsSquarefree reports whether p has no repeated factor, via gcd(p, p').
// The ramification parity argument in hyperellipticConjugatePairGenerator needs the roots of
// M to be simple, so a repeated factor must disqualify the cofactor relaxation.
func polyOverFieldIsSquarefree(p *polynomial.PolyOverField) bool {
	if p == nil || p.Degree() < 1 {
		return false
	}
	dp := polyOverFieldFormalDerivative(p)
	if dp == nil || dp.IsZero() {
		return false
	}
	g, err := polynomial.PolyGCD(p, dp)
	if err != nil || g == nil {
		return false
	}
	return g.Degree() == 0
}

// polyOverFieldFormalDerivative differentiates p with respect to its own variable, treating
// every coefficient as a constant (d/dx of sum a_i x^i).
func polyOverFieldFormalDerivative(p *polynomial.PolyOverField) *polynomial.PolyOverField {
	if p == nil || p.Degree() < 1 {
		return polynomial.NewPolyOverFieldZero()
	}
	res := polynomial.NewPolyOverFieldZero()
	for t := p.Head; t != nil; t = t.Next {
		if t.Exp < 1 || t.Coeff == nil || t.Coeff.IsZero() {
			continue
		}
		coeff := t.Coeff.Mul(polynomial.NewRationalConst(big.NewRat(int64(t.Exp), 1)))
		res = res.Add(polynomial.NewPolyOverFieldMonomial(p.Var, coeff, t.Exp-1))
	}
	return res
}

// logTermFromResidueWeightedDivisor constructs the COMPLETE logarithmic term for a set of
// rational residues by building the residue-weighted divisor
//
//	Delta = sum_P res_P(omega) * P
//
// and finding l, g with div(g) = l*Delta, emitting (1/(l*m))*log(g) where m clears the
// residue denominators.
//
// Why the weighted divisor and not one divisor per residue value: the per-residue object
// sum_{P: res_P = c} P generally has NONZERO degree, and a principal divisor has degree 0, so
// the principality search can only ever decline on it. For
// int((1+x)/((-2+x)*sqrt(1+x^3))) the two residues +1 and -1 give single places of degree 1
// each, and logTermFromResidueDivisor declined on both. Delta = P+ - P- is degree 0 by the
// residue theorem (sum of all residues is 0), which is the object Trager Ch. 5 requires.
//
// Coefficient: a single term a*log(g) reproduces the residues iff res_P = a*ord_P(g) for every
// P. With ord_P(g) = l*m*res_P that forces a = 1/(l*m). For the reproducer above m = 1 and
// l = 3 (on y^2 = x^3+1 the points over x = 2 are (2,+-3) and (2,3) generates E(Q)_tors = Z/6,
// so P+ - P- ~ 2*(2,3) has order 3), giving 1/3 -- exactly RUBI's
// -2/3*atanh((1+x)^2/(3y)) = -1/3*log(3y+(1+x)^2) + 1/3*log(3y-(1+x)^2).
//
// Declines (false, nil) unless the weighted divisor comes out degree 0, which also guards the
// case where some residues are irrational: the rational roots alone need not sum to zero, and
// those orbits are handled by the irreducible-factor path instead.
func logTermFromResidueWeightedDivisor(
	f *AlgebraicFunction,
	A *AlgebraicFunction,
	DPrime *polynomial.PolyOverField,
	denom *polynomial.PolyOverField,
	basis *IntegralBasis,
	roots []*big.Rat,
	D *polynomial.DiffOperator,
	fields ...*polynomial.DifferentialField,
) (LogTerm, bool, error) {
	if A == nil || basis == nil || basis.Extension == nil || len(roots) == 0 {
		return LogTerm{}, false, nil
	}
	if denom == nil || denom.Degree() == 0 {
		return LogTerm{}, false, nil
	}

	// m = lcm of residue denominators, so every m*res is an integer.
	m := big.NewInt(1)
	for _, c := range roots {
		if c == nil {
			return LogTerm{}, false, nil
		}
		d := new(big.Int).Set(c.Denom())
		g := new(big.Int).GCD(nil, nil, m, d)
		if g.Sign() == 0 {
			return LogTerm{}, false, nil
		}
		m.Div(m, g)
		m.Mul(m, d)
	}
	if !m.IsInt64() || m.Int64() < 1 {
		return LogTerm{}, false, nil
	}

	weighted := NewDivisor(basis.Extension)
	for _, c := range roots {
		cRat := polynomial.NewRationalConst(c)
		div, err := residueDivisorByRamification(A, DPrime, denom, basis, cRat, D)
		if err != nil || div == nil {
			return LogTerm{}, false, nil
		}
		if div == nil || div.IsZero() {
			continue
		}
		// weight = m*c, an exact integer by construction of m.
		w := new(big.Rat).Mul(new(big.Rat).SetInt(m), c)
		if !w.IsInt() {
			return LogTerm{}, false, nil
		}
		wi := w.Num()
		if !wi.IsInt64() {
			return LogTerm{}, false, nil
		}
		for pl, k := range div.Coeffs {
			weighted.AddPlace(pl, k*int(wi.Int64()))
		}
	}
	// DESCENT PROOF for the Mazur ladder (Ferratica-2e36).
	//
	// Two conditions together prove this weighted class lies in J(Q):
	//
	//  1. Every residue is RATIONAL. That is structural here -- roots is []*big.Rat -- so the
	//     residue condition picking out the supporting places is Galois invariant, and the
	//     support is a union of Galois orbits with equal coefficients. A divisor supported on
	//     conjugate places with non-trivial residue fields is still fine; what matters is that
	//     the DIVISOR is Galois stable, not that each place is individually rational.
	//
	//  2. The AMBIENT data is defined over Q. Condition 1 alone is NOT enough: an automorphism
	//     of Qbar/Q fixes a rational residue but can still move the coefficients of the curve or
	//     the differential if those live over a proper extension, and then the class need not
	//     descend. In this codebase "ambient data over Q" is exactly "the constant field carries
	//     no algebraic constants".
	//
	// Absent either condition the divisor keeps DivisorDescentUnknown and the ladder declines
	// rather than issuing a Q-only verdict.
	if ambientFieldIsRationalOverQ(fields...) {
		markDivisorDescentQ(weighted)
	}

	if weighted.IsZero() || weighted.Degree() != 0 {
		return LogTerm{}, false, nil
	}

	gen, order, ok, err := principalDivisorGeneratorWithOrder(basis, weighted)
	if err != nil {
		return LogTerm{}, false, err
	}
	if !ok || gen == nil || order < 1 {
		return LogTerm{}, false, nil
	}

	scale := new(big.Int).Mul(big.NewInt(int64(order)), m)
	if !scale.IsInt64() || scale.Int64() == 0 {
		return LogTerm{}, false, nil
	}

	// ORIENTATION. |a| = 1/(l*m) is forced by res_P = a*ord_P(g), but the SIGN depends on
	// whether the generator search returns g with div(g) = l*Delta or -l*Delta. That
	// convention is not pinned by the existing machinery: hyperellipticConjugatePairGenerator
	// builds u = (N+D*y)/(N-D*y) and states outright that "the caller re-verifies the
	// assembled log part against h by the exact completion", i.e. it relies on the caller for
	// exactness rather than guaranteeing an orientation. Rather than assume one, decide it by
	// the exact derivative identity sum_i a_i * v_i'/v_i = h, which IS the correctness
	// condition. Only a verified orientation is returned, so no unsound term can escape; if
	// neither verifies, decline.
	for _, sign := range []int64{1, -1} {
		coeff := polynomial.NewRationalConst(new(big.Rat).SetFrac(big.NewInt(sign), scale))
		term := LogTerm{Coeff: coeff, Argument: gen}
		if f == nil {
			return term, true, nil
		}
		if _, mismatch, verr := verifyLogPartDerivative(f, []LogTerm{term}, basis, D, fields...); verr == nil && !mismatch {
			return term, true, nil
		}
	}
	return LogTerm{}, false, nil
}

// ambientFieldIsRationalOverQ reports whether the ambient differential data is defined over Q,
// i.e. the constant field is Q itself with no algebraic constants adjoined.
//
// This is the second half of the descent proof in logTermFromResidueWeightedDivisor. It is a
// check on the FIELD, not on the divisor's shape, precisely because the divisor's shape cannot
// establish it: a place may carry a Q[x] prime while the selected branch requires an extension.
//
// Conservative in the missing-information direction: no field supplied means no proof, so the
// answer is false and the caller falls back to an undecided decline.
func ambientFieldIsRationalOverQ(fields ...*polynomial.DifferentialField) bool {
	if len(fields) == 0 {
		return false
	}
	for _, fld := range fields {
		if fld == nil {
			return false
		}
		if fld.HasAlgebraicConstants() {
			return false
		}
	}
	return true
}
