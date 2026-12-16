package algebraic

import (
	"ferratica/polynomial"
	"fmt"
	"strings"
)

// IsPrincipal checks if divisor D is principal (i.e., D = (f) for some function f).
//
// For hyperelliptic curves, a degree-0 divisor D is principal iff L(-D) is non-trivial.
// This is because D ~ 0 ⟺ there exists f with (f) = D ⟺ f ∈ L(-D)\{0}.
//
// For genus-0 curves: all degree-0 divisors are principal.
//
// For genus > 0 on a supported quadratic (hyperelliptic) model, hyperellipticRiemannRochExact
// computes L(-D) exactly (Trager Ch.6 §6.1 Prop 6.1/Thm 6.3), including the weighted degree
// that accounts for inert places (residue degree 2) and ramified places of degree > 1 -- raw
// D.Degree() undercounts those. Ferratica-3lho: the old code here delegated straight to
// the heuristic RiemannRochBasisGeneral span, which on y^2 = x^5-x reported [(0,0)] - [inf] as
// principal (l(inf - (0,0)) = {1,x} instead of the true {0}) for a class of exact order 2.
//
// Outside the exact routes' scope, this falls back to a heuristic Riemann-Roch span whose
// candidates (and their expandRRCandidates combinations) are each independently verified against
// D -- EXACTLY, at every place (route (iv) below) -- before being trusted. An inexact span that
// verifies no candidate is UNDECIDED, not false -- claiming false there would be exactly the same
// silent unsoundness this function exists to fix.
//
// Ferratica-2uww: for an extension of degree >= 3, and for a quadratic one outside the
// hyperelliptic solver's scope, the exact route is hessRiemannRochBasis (riemann_roch_hess.go): it
// returns L(-D) exactly together with the weighted degree sum D_P [k(P):Q]. The exact answer is:
// weighted degree != 0 => not principal; otherwise principal iff dim L(-D) = 1 (it cannot exceed
// 1). The bit riemannRochBasisGeneralExact used to report for degree >= 3 was unsound (y^3 = x,
// D = Q0 - P1 came back with exact = true and dimension 3).
//
// EVERY DECIDED VERDICT IS SOUND (Ferratica-atoj). A verdict is returned only from one
// of these certified routes, tried in this order (principal_certified.go has the sources):
//
//	(i) "degree != 0 => not principal" (Stichtenoth Thm 1.4.11, p.19) with a CERTIFIED degree:
//	    the degree sum D_P deg P of certifiedDivisorDegree (every place degree certified by
//	    Kummer's theorem through a certified factorization, the generalized Eisenstein criterion,
//	    or the Newton-polygon certificate of finite_places_newton.go), or, when some place degree
//	    is not certified, the
//	    certified BOUNDS deg p <= deg P <= n deg p of certifiedDegreeBounds when they exclude 0 (a
//	    nonzero divisor whose coefficients all have one sign is never principal). The raw
//	    D.Degree() is gone: on a place of residue degree > 1 it answered both ways wrongly;
//	(ii) "degree 0 => principal" on a CERTIFIED genus-0 curve with exact constant field Q
//	    (hessCertifiedGenus0: Stichtenoth Cor 3.7.4, p.123, with Thm 3.6.3, p.114, for a radical;
//	    Riemann-Roch Thm 1.5.15, p.30), with the certified degree. The old shortcut read
//	    Genus(basis), which is 0 for every non-binomial model of degree >= 3 whatever its genus
//	    (and 1 for y^2 = x^4 + x^2, which has genus 0), together with the raw degree;
//	(iii) an EXACT L(-D): the hyperelliptic solver or Hess (isPrincipalByExactSpace);
//	(iv) a generator f whose divisor is verified EXACTLY equal to D at every place of the function
//	    field, the infinite ones included (exactDivisorPlan.check). The legacy candidate search
//	    used divisorMatchesAtPlaces, which looks only at the target's own places and averages
//	    valuations through the norm: it accepted 1/x for -3R on y^3 + x y + x = 0 and for -P+ - P-
//	    on y^2 = x^4 + x^2, so IsPrincipal answered TRUE for divisors of nonzero degree. When the
//	    exact check cannot be planned (a place set it needs is incomplete or unnameable) the
//	    candidate span is not even computed.
//
// Anything else is an UNDECIDED error, never false. A Hess decline because a factorization could
// not be certified complete is reported as undecided at once (isPrincipalByExactSpace).
func IsPrincipal(D *Divisor, basis *IntegralBasis) (bool, error) {
	if D == nil || basis == nil {
		return false, fmt.Errorf("IsPrincipal: nil divisor or basis")
	}

	// Zero divisor is always principal: (1) = 0
	if D.IsZero() {
		return true, nil
	}

	negD := D.Neg()
	extDegree := 0
	if basis.Extension != nil && basis.Extension.MinimalPoly != nil {
		extDegree = basis.Extension.MinimalPoly.Degree()
	}

	// (i)/(ii) CERTIFIED DEGREE FIRST (place resolution only -- no lattice, no reduction): the cost
	// of one certified residue factorization per support prime, where the exact routes are full
	// Riemann-Roch computations.
	certDeg, haveCertDeg := certifiedDivisorDegree(D, basis)
	if haveCertDeg && certDeg != 0 {
		return false, nil // a principal divisor has degree 0 (Thm 1.4.11)
	}
	if !haveCertDeg {
		if lo, hi, ok := certifiedDegreeBounds(D, basis); ok && (lo > 0 || hi < 0) {
			return false, nil // the certified bounds exclude degree 0 (Thm 1.4.11)
		}
	}
	if haveCertDeg && hessCertifiedGenus0(basis.Extension) {
		return true, nil // degree 0 on a certified genus-0 curve over Q: Pic^0 = 0
	}

	// (iii) Degree >= 3: the exact route (Hess).
	if extDegree >= 3 {
		if verdict, decided, err := isPrincipalByExactSpace(negD, basis); decided {
			return verdict, err
		}
	}

	// D is principal iff L(-D) contains a non-zero element: if D = (f), then f ∈ L(-D) since
	// (f) + (-D) = 0 ≥ 0; conversely, if f ∈ L(-D)\{0} and deg D = 0, then (f) - D ≥ 0 has
	// degree 0, so (f) = D.
	if space, negWeightedDeg, supported, herr := hyperellipticRiemannRochExact(negD, basis); herr == nil && supported {
		weightedDeg := -negWeightedDeg // deg(-D) = -deg(D)
		if weightedDeg != 0 {
			return false, nil
		}
		if len(space) > 1 {
			return false, fmt.Errorf("IsPrincipal: internal inconsistency: dim L(-D) = %d > 1 for a degree-0 divisor class", len(space))
		}
		return len(space) == 1, nil
	}

	// A quadratic extension outside the hyperelliptic solver's scope: the exact route (Hess).
	if extDegree == 2 {
		if verdict, decided, err := isPrincipalByExactSpace(negD, basis); decided {
			return verdict, err
		}
	}

	// (iv) LEGACY SPAN, EXACT VERIFICATION ONLY (isPrincipalByVerifiedGenerator).
	return isPrincipalByVerifiedGenerator(D, basis)
}

// isPrincipalByVerifiedGenerator is IsPrincipal's route (iv): the candidates of the legacy L(-D)
// span, which is NOT certified, decide only through a generator whose divisor is verified EXACTLY
// at every place (exactDivisorPlan.check). Without a plan for that check no candidate could ever
// decide, so the span is not computed. Nothing else is a verdict: an empty search, or a candidate
// the heuristic divisorMatchesAtPlaces accepts, proves nothing -- that comparison accepted 1/x for
// -3R on y^3 + x y + x = 0 and for -P+ - P- on y^2 = x^4 + x^2 (round 2), divisors of nonzero
// degree. It is a separate function so that the round-2 counterexamples, which the certified
// degree of route (i) now decides first, still pin this route (TestAtojIsPrincipalRouteIV).
func isPrincipalByVerifiedGenerator(D *Divisor, basis *IntegralBasis) (bool, error) {
	plan, whyPlan := newExactDivisorPlan(D, basis)
	if plan == nil {
		return false, fmt.Errorf("IsPrincipal: undecided: no certified degree or genus and no exact Riemann-Roch space, and a generator cannot be verified exactly (%s)", whyPlan)
	}
	rrBasis, exact, weightedDeg, haveDeg, err := riemannRochBasisGeneralExactDeg(D.Neg(), basis)
	if err != nil {
		return false, fmt.Errorf("IsPrincipal: L(-D) computation failed: %w", err)
	}

	// exact = true is a certificate (an exact route above already decided every shape it covers,
	// so this is a defensive branch): with the weighted degree, the same decision as
	// isPrincipalByExactSpace.
	if exact && haveDeg {
		if weightedDeg != 0 {
			return false, nil
		}
		// L(-D) is non-trivial iff it contains more than just 0
		if len(rrBasis) > 1 {
			return false, fmt.Errorf("IsPrincipal: internal inconsistency: dim L(-D) = %d > 1 for a degree-0 divisor class", len(rrBasis))
		}
		return len(rrBasis) > 0, nil
	}

	// Inexact span: only an EXACTLY verified generator proves principality; an empty or
	// non-matching search proves nothing (Ferratica-3lho's underlying failure mode --
	// the span itself, not just its emptiness, could be wrong).
	for _, f := range expandRRCandidates(rrBasis) {
		if f == nil || f.Rep == nil || f.Rep.IsZero() {
			continue
		}
		if eq, decided, _ := plan.check(f); decided && eq {
			return true, nil
		}
	}

	return false, fmt.Errorf("IsPrincipal: undecided: no certified degree or genus, no exact Riemann-Roch space, and no exactly verified generator")
}

// isPrincipalByExactSpace decides principality from an EXACT L(-D) (riemannRochExactSpace: the
// hyperelliptic solver or Hess's algorithm). negD is -D. decided = false means no exact route
// applied (a declined shape, or a failed Hess self-check, logged through mrlDebugf): the caller
// must continue with the legacy path and must not read anything into the absence of a verdict.
//
// With the weighted degree d = deg_Q(-D) = -deg_Q(D) in hand: a principal divisor has degree 0,
// so d != 0 is a proof of "not principal"; for d = 0, f in L(-D)\{0} satisfies (f) - D >= 0 with
// degree 0, hence (f) = D, so D is principal iff L(-D) != {0}, and dim L(-D) <= 1 (two
// independent elements would give a nonconstant function with no poles).
//
// One decline is NOT handed to the legacy path: a factorization that could not be certified
// complete (factorizationNotCertifiedReason, Ferratica-peu9). The places of D's support
// are then unknown -- one "place" may be several -- and the legacy verified-generator search reads
// exactly that unknown structure (the exact generator check needs the complete place sets).
// IsPrincipal reports it as undecided instead: decided = true with a non-nil err, which
// IsPrincipal returns as (false, err). (The raw-degree and uncertified genus-0 shortcuts this
// used to guard against were removed from the legacy path by Ferratica-atoj.)
func isPrincipalByExactSpace(negD *Divisor, basis *IntegralBasis) (verdict bool, decided bool, err error) {
	space, weightedDeg, ok, reason, hessErr := riemannRochExactSpace(negD, basis)
	if hessErr != nil {
		mrlDebugf("IsPrincipal: Hess self-check failed (%v); falling back to the legacy search", hessErr)
		return false, false, nil
	}
	if !ok {
		if strings.Contains(reason, factorizationNotCertifiedReason) {
			return false, true, fmt.Errorf("IsPrincipal: undecided: %s", reason)
		}
		mrlDebugf("IsPrincipal: no exact route (%s); falling back to the legacy search", reason)
		return false, false, nil
	}
	if weightedDeg != 0 {
		return false, true, nil
	}
	if len(space) > 1 {
		return false, true, fmt.Errorf("IsPrincipal: internal inconsistency: dim L(-D) = %d > 1 for a degree-0 divisor class", len(space))
	}
	return len(space) == 1, true, nil
}

// DivisorClass represents an equivalence class [D] in Pic^0(C),
// the group of degree-0 divisor classes modulo linear equivalence.
//
// NORMALIZATION (Ferratica-pso4). A divisor of nonzero degree d stands for the degree-0
// class [D - d O] with O = InfinitePlace (BranchIdx 0 at infinity). That is a degree-0 divisor only
// when d is the TRUE degree sum D_P deg P and deg O = 1, so both are CERTIFIED (certifiedBalance,
// principal_certified.go). The old normalization used the raw D.Degree() with no check on O: for a
// place of residue degree > 1 the representative had a nonzero true degree, and IsZero answered a
// decided false for PRINCIPAL classes (Q3 - 2 P1 = div(y/(x - 1)) on y^3 = 1 - x^3, Q3 of degree
// 2; div(x) = Place{x,0} - INF0 - INF1 on y^2 = x^4 + 3), which the torsion consumers
// (DecideTorsionFromReducedOrders, the good-reduction order search, Order) turned into
// non-torsion. When the degree or deg O = 1 cannot be certified the class keeps its
// UNNORMALIZED representative and says so (unnormalized): IsZero and Order are then UNDECIDED
// unless the representative is itself principal (a principal divisor has degree 0, so it IS the
// normalized representative and the class is zero).
type DivisorClass struct {
	Representative *Divisor // A representative of the class
	Extension      *AlgebraicExtension

	// unnormalized: Representative could not be brought to CERTIFIED degree 0 (see above). The
	// zero value means normalized, which is what a struct literal with a degree-0 representative
	// (the zero class) needs.
	unnormalized bool
}

// NewDivisorClass creates a divisor class from a divisor D: [D] when deg D is certified 0,
// [D - deg(D) O] when deg D is certified nonzero and O = InfinitePlace is certified of degree 1,
// and otherwise an UNNORMALIZED class whose IsZero/Order are undecided unless D is principal
// (see DivisorClass).
func NewDivisorClass(D *Divisor, basis *IntegralBasis) *DivisorClass {
	if D == nil {
		return nil
	}
	rep := D.clone()
	balanced, _, ok := certifiedBalance(rep, basis)
	if ok {
		rep = balanced
	}
	return &DivisorClass{
		Representative: rep,
		Extension:      D.Extension,
		unnormalized:   !ok,
	}
}

// IsNormalized reports whether the representative has CERTIFIED degree 0.
func (dc *DivisorClass) IsNormalized() bool {
	return dc == nil || !dc.unnormalized
}

// IsZero returns true if this divisor class is the identity (principal divisors). An error is an
// UNDECIDED answer, never "false": IsPrincipal's own undecided cases, and an unnormalized class
// whose representative is not principal (its true class is [rep - d O] for a degree d that is not
// certified, or certified nonzero with no certified degree-1 balancing place).
func (dc *DivisorClass) IsZero(basis *IntegralBasis) (bool, error) {
	if dc == nil || dc.Representative == nil {
		return true, nil
	}
	isPrinc, err := IsPrincipal(dc.Representative, basis)
	if err != nil {
		return false, err
	}
	if !dc.unnormalized || isPrinc {
		return isPrinc, nil
	}
	return false, fmt.Errorf("DivisorClass.IsZero: undecided: the representative is not principal, but it could not be normalized to certified degree 0 (no certified degree, or no balancing place of certified degree 1)")
}

// Add returns [D1] + [D2] in the divisor class group. The sum of two normalized representatives
// has degree 0 and is kept as it is; otherwise the sum is normalized afresh (certifiedBalance)
// and stays unnormalized when that is impossible.
func (dc *DivisorClass) Add(other *DivisorClass, basis *IntegralBasis) *DivisorClass {
	if dc == nil || other == nil {
		return nil
	}
	if dc.Extension != other.Extension {
		return nil // Cannot add divisors from different curves
	}

	sum := dc.Representative.Add(other.Representative)
	if !dc.unnormalized && !other.unnormalized {
		return &DivisorClass{Representative: sum, Extension: dc.Extension}
	}
	balanced, _, ok := certifiedBalance(sum, basis)
	if ok {
		sum = balanced
	}
	return &DivisorClass{
		Representative: sum,
		Extension:      dc.Extension,
		unnormalized:   !ok,
	}
}

// Neg returns -[D] in the divisor class group.
func (dc *DivisorClass) Neg() *DivisorClass {
	if dc == nil {
		return nil
	}
	return &DivisorClass{
		Representative: dc.Representative.Neg(),
		Extension:      dc.Extension,
		unnormalized:   dc.unnormalized,
	}
}

// Order computes the order of this class in Pic^0(C) by testing n[D] = 0 for n = 1..maxSearch.
//
//   - n > 0: n[D] = 0 and m[D] != 0 for every 1 <= m < n, each of those answers DECIDED.
//   - 0 with a nil error: every multiple up to maxSearch was DECIDED nonzero. That is a proof of
//     infinite order only together with a PROVEN torsion bound >= maxSearch (OrderWithBound);
//     on its own it means "not found within the search bound", and callers that need a verdict
//     must treat it as UNDECIDED (PrincipalDivisorTestWithBound).
//   - an error: some multiple is UNDECIDED (IsZero's error), including every multiple of an
//     unnormalized class that is not itself principal. Skipping it would let a later multiple
//     report a multiple of the true order.
//
// This is used for termination bounds in principal divisor tests.
// For elliptic curves, this relates to torsion in the Mordell-Weil group.
func (dc *DivisorClass) Order(basis *IntegralBasis, maxSearch int) (int, error) {
	if dc == nil || dc.Representative == nil {
		return 1, nil // Identity has order 1
	}

	isZero, err := dc.IsZero(basis)
	if err != nil {
		return 0, err
	}
	if isZero {
		return 1, nil
	}

	// Search for order by computing multiples
	// This is a naive approach suitable for small orders
	if maxSearch <= 0 {
		maxSearch = 20 // Default search bound
	}

	current := dc
	for n := 2; n <= maxSearch; n++ {
		current = current.Add(dc, basis)
		if current == nil {
			return 0, fmt.Errorf("addition failed at n=%d", n)
		}
		isZero, err := current.IsZero(basis)
		if err != nil {
			return 0, err
		}
		if isZero {
			return n, nil
		}
	}

	// Order not found within search bound (every multiple decided nonzero)
	return 0, nil
}

// FindGenerator attempts to find a function f with (f) = D.
// Returns (f, true) if found, (nil, false) if D is not principal.
//
// This is a refined version of principalDivisorGenerator that first
// checks IsPrincipal before searching L(-D).
func FindGenerator(D *Divisor, basis *IntegralBasis) (*AlgebraicFunction, bool, error) {
	if D == nil || basis == nil {
		return nil, false, fmt.Errorf("FindGenerator: nil input")
	}

	// Zero divisor has generator 1
	if D.IsZero() {
		one := NewAlgebraicFunction(
			polynomial.NewPolyOverFieldConst(polynomial.NewRationalOne()),
			basis.Extension,
		)
		return one, true, nil
	}

	// First check if D is even principal
	isPrinc, err := IsPrincipal(D, basis)
	if err != nil {
		return nil, false, err
	}
	if !isPrinc {
		return nil, false, nil
	}

	// D is principal, so L(-D) is non-trivial
	// Search for a generator in L(-D). The internal span is enough here: every candidate is
	// checked below via DivisorOf + divisorEqual before it is returned.
	negD := D.Neg()
	rrBasis, exact, weightedDeg, haveDeg, err := riemannRochBasisGeneralExactDeg(negD, basis)
	if err != nil {
		return nil, false, err
	}

	// An EXACT L(-D) of a divisor of weighted degree 0 has dimension <= 1 and its element IS the
	// generator: (f) - D >= 0 of degree 0 forces (f) = D (Hess's theorem and a degree count). The
	// DivisorOf comparison below names every finite place BranchIdx 0 and reads infinite places
	// from a norm average, so it cannot confirm a generator on split, infinite or non-rational
	// places; it is kept only as the route for a span that is not certified (Ferratica-2uww).
	if exact && haveDeg && weightedDeg == 0 && len(rrBasis) == 1 &&
		rrBasis[0] != nil && rrBasis[0].Rep != nil && !rrBasis[0].Rep.IsZero() {
		return rrBasis[0], true, nil
	}

	// Candidates of a span that is not certified (Ferratica-atoj): a candidate whose divisor
	// is verified EXACTLY (exactDivisorPlan.check) is returned at once, and one the exact check
	// REFUTES is skipped. Only where the exact check cannot be planned or stays undecided does the
	// legacy DivisorOf comparison still select a candidate; that comparison names every finite
	// place BranchIdx 0 and reads infinite places from a norm average, so such a generator is
	// UNCERTIFIED (the principality itself was certified by IsPrincipal above).
	plan, _ := newExactDivisorPlan(D, basis)
	var legacy *AlgebraicFunction
	for _, f := range expandRRCandidates(rrBasis) {
		if f == nil || f.Rep == nil || f.Rep.IsZero() {
			continue
		}
		if plan != nil {
			eq, decided, _ := plan.check(f)
			if decided {
				if eq {
					return f, true, nil
				}
				continue
			}
		}
		if legacy != nil {
			continue
		}
		fDiv, err := DivisorOf(f, basis)
		if err != nil {
			continue
		}
		if divisorEqual(fDiv, D) {
			legacy = f
		}
	}
	if legacy != nil {
		return legacy, true, nil
	}

	// D is principal but we couldn't find the generator explicitly
	// This shouldn't happen if IsPrincipal is correct
	return nil, false, fmt.Errorf("FindGenerator: D is principal but generator not found")
}
