package algebraic

// Certified principality decisions (Ferratica-atoj, Ferratica-pso4).
//
// THE RULE. A DECIDED principality, torsion or zero-class verdict follows from CERTIFIED facts
// only; everything else is UNDECIDED (an error, or decided = false), never a guess. The certified
// facts this file supplies, with their sources (Stichtenoth, Algebraic Function Fields and Codes,
// 2nd ed., GTM 254, pdf/Stichtenoth_...pdf, PDF page = printed + 12 in Ch.1-2, + 11 in Ch.3-5):
//
//   - DEGREE BOUNDS (certifiedDegreeBounds). deg P = [F_P : Q] = f(P|p) deg p for a place P over
//     the place p of Q(x) (Def 3.1.5, p.71), and 1 <= f(P|p) <= n by the Fundamental Equality
//     sum e_i f_i = n (Thm 3.1.11, p.74). So every place over a finite prime p has
//     deg p <= deg P <= n deg p, and every place over infinity 1 <= deg P <= n, whichever place a
//     BranchIdx names; a certified place degree (certifiedPlaceDegree) pins it. When the bounds
//     exclude 0 the divisor is not principal (Thm 1.4.11, p.19: principal divisors have degree 0).
//     In particular a nonzero divisor whose coefficients all have one sign is never principal.
//   - THE CERTIFIED BALANCE (certifiedBalance): D - deg(D) O with deg D certified
//     (certifiedDivisorDegree) and O = InfinitePlace a place of CERTIFIED degree 1, so the
//     balanced divisor has degree exactly 0. The raw D.Degree() and divisorWeightedDegree (which
//     counts a place by the degree of its PRIME) are not degrees of D once a place has residue
//     degree > 1: balancing with them produced representatives of nonzero true degree, and the
//     degree verdicts on those were wrong (R - 3 P2 on y^3 = 1 - x^3, R of degree 3, was
//     "decided not principal" although it is div((x - 2)/(y - 1))).
//   - THE EXACT GENERATOR CHECK (exactDivisorPlan.check): div(f) = D verified at EVERY place of the
//     function field -- every place over every prime of D's support, every place over every prime
//     at which f's coordinates have a denominator, every place at infinity -- with EXACT valuations
//     (the Hess local machinery: hessUPlace / hessTPlace .valuationAtLeast, Hensel lifts and the
//     Eisenstein formula, riemann_roch_hess_local.go), and every other finite place discharged by
//     integrality and the exact norm (below). divisorMatchesAtPlaces is NOT such a check: it
//     iterates only the target's own places (an infinite place outside the support is never
//     looked at), skips the target's other names over a handled linear prime, and its norm test
//     averages valuations with f_P = 1. It accepted 1/x as a generator of -3R on
//     y^3 + x y + x = 0 (div(1/x) = -3R + the poles at infinity) and of -P+ - P- on
//     y^2 = x^4 + x^2, so IsPrincipal answered TRUE for divisors of nonzero degree.
//
// What a decided check needs, and why it is exact. Let f = (sum_k num_k y^k)/den with num_k, den
// in Q[x], and the model monic over Q[x] (y integral over Q[x]).
//
//   - A finite prime p outside D's support and not dividing den: f is integral over the local ring
//     O_p, so v_P(f) >= 0 at every place over p, and N(f) = det/den^n (det = the exact norm
//     numerator, hessNormNumerator) is p-integral. If p does not divide det, N(f) is a p-unit and
//     f is a unit at every P | p: its characteristic polynomial T^n + ... + c_1 T + c_0 has
//     p-integral coefficients and c_0 = +-N(f), so f^{-1} = -(f^{n-1} + ... + c_1)/c_0 is integral
//     at p too, and v_P(f) = 0 as the target requires. If p divides det, f is not a unit at some
//     P | p (the norm of a unit is a unit), so v_P(f) > 0 = D_P there and the check is DECIDED
//     false.
//   - A prime of D's support, or a prime dividing den (factored with a factorization CERTIFIED
//     complete): every place over it is resolved by hessResolveFinitePrime, which must report the
//     COMPLETE place set (not incomplete); at each place v_P(f) = D_P is tested as
//     "v_P(f) >= D_P and not v_P(f) >= D_P + 1" with the exact local valuation tests.
//   - Infinity: the complete set of places over x = infinity (hessInfinityPlacesAll, or
//     hessResolveInfinity when the target distinguishes the infinite places and their names
//     therefore matter), in the model at t = 1/x, with the same exact tests on the element
//     transported by hessElemToInfinity. When the target has the SAME coefficient at every
//     infinite place (in particular none), no naming is needed.
//
// Anything else -- a place set that is incomplete (a ramified place of a non-radical model, a
// residue factor of multiplicity > 1, an infinite place of index e > 1 outside the Eisenstein
// case), a name that does not resolve, an uncertified factorization, a coefficient outside Q --
// makes the plan unavailable or the check UNDECIDED; it never produces a verdict.

import (
	"fmt"
	"math/big"

	"ferratica/polynomial"
)

// certifiedDegreeBounds returns lo <= deg D <= hi, deg D = sum_P D_P deg P, from certified place
// degrees where they exist and from deg p <= deg P <= n deg p (finite) or 1 <= deg P <= n
// (infinite) elsewhere; see the file comment. ok = false when a place does not denote a place:
// a finite prime that is not CERTIFIED irreducible over Q (or not over Q at all), or a BranchIdx
// outside [0, n) -- no prime of Q(x) has more than n places above it.
func certifiedDegreeBounds(D *Divisor, basis *IntegralBasis) (lo, hi int, ok bool) {
	if D == nil || basis == nil || basis.Extension == nil || basis.Extension.MinimalPoly == nil {
		return 0, 0, false
	}
	ext := basis.Extension
	n := ext.MinimalPoly.Degree()
	if n < 1 {
		return 0, 0, false
	}
	for pl, c := range D.Coeffs {
		if c == 0 {
			continue
		}
		if pl.BranchIdx < 0 || pl.BranchIdx >= n {
			return 0, 0, false
		}
		var pLo, pHi int
		if d, okD := certifiedPlaceDegree(basis, pl); okD {
			pLo, pHi = d, d
		} else if pl.IsInfinite() {
			pLo, pHi = 1, n
		} else {
			if !pl.IsFinite() || pl.Prime == nil || pl.Prime.Degree() < 1 ||
				(pl.Prime.Var != "" && pl.Prime.Var != ext.BaseVar) {
				return 0, 0, false
			}
			if irr, cert := hessPrimeIrreducibility(makeMonic(pl.Prime)); !irr || !cert {
				return 0, 0, false
			}
			dp := pl.Prime.Degree()
			pLo, pHi = dp, n*dp
		}
		if c > 0 {
			lo += c * pLo
			hi += c * pHi
		} else {
			lo += c * pHi
			hi += c * pLo
		}
	}
	return lo, hi, true
}

// certifiedDegreeNonzero reports whether deg D != 0 is CERTIFIED: the certified degree is
// nonzero, or the certified bounds exclude 0. Then D is not principal (Thm 1.4.11).
func certifiedDegreeNonzero(D *Divisor, basis *IntegralBasis) bool {
	if d, ok := certifiedDivisorDegree(D, basis); ok {
		return d != 0
	}
	lo, hi, ok := certifiedDegreeBounds(D, basis)
	return ok && (lo > 0 || hi < 0)
}

// certifiedBalance returns D - deg(D) O, with deg D CERTIFIED (certifiedDivisorDegree) and
// O = InfinitePlace(ext) a place of CERTIFIED degree 1 (certifiedPlaceDegree), so the result has
// degree exactly 0 (Ferratica-pso4). shift = deg D. A divisor of certified degree 0 is
// returned unchanged (the same pointer) with ok = true. ok = false -- the degree is not certified,
// or it is nonzero and InfinitePlace is not certified to have degree 1 -- returns D unchanged:
// the caller must then treat every degree-dependent conclusion about the balanced class as
// UNDECIDED. The returned divisor keeps D's ReducedOrders; its Descent is D's when shift = 0 and
// left for the caller to set otherwise (adding a place can move the class off J(Q)).
func certifiedBalance(D *Divisor, basis *IntegralBasis) (out *Divisor, shift int, ok bool) {
	if D == nil || basis == nil || basis.Extension == nil {
		return D, 0, false
	}
	d, okDeg := certifiedDivisorDegree(D, basis)
	if !okDeg {
		return D, 0, false
	}
	if d == 0 {
		return D, 0, true
	}
	O := InfinitePlace(D.Extension)
	if dO, okO := certifiedPlaceDegree(basis, O); !okO || dO != 1 {
		return D, 0, false
	}
	out = D.clone()
	out.Descent = D.Descent
	out.AddPlace(O, -d)
	return out, d, true
}

// certifiedGenus returns the genus of the function field of ext over its EXACT constant field Q,
// CERTIFIED, or ok = false (Ferratica-atoj, blocker B3 of round 4). Genus(basis) is not a
// certificate: it reads a radicand's degree without checking squarefreeness or the constant field,
// and before round 4 it read -c as the radicand of a quadratic with a y-linear term, so X_1(13)
// (genus 2, J_1(13)(Q) = Z/19) written as Y^2 + 2hY + (h^2 - f) = 0 came out genus 1 and Mazur's
// genus-1 bound produced a false non-elementary verdict for a class of order 19.
//
// Two certificates (Stichtenoth, Algebraic Function Fields and Codes, 2nd ed., GTM 254):
//
//   - a simple radical y^n = u(x), u in Q[x] nonconstant, with a place Q of Q(x) at which
//     gcd(v_Q(u), n) = 1 (a root of u of multiplicity prime to n, or gcd(deg u, n) = 1):
//     Cor 3.7.4 (p.123) over Q(zeta_n) gives the exact constant field and the genus
//     g = 1 + n(0 - 1) + 1/2 sum_P (n - gcd(n, v_P(u))) deg P, and Thm 3.6.3 (p.114) carries the
//     genus and the constant field down to Q (hessKnownGenusEntry with coprimePlace; the argument
//     is written out at hessCertifiedGenus0);
//   - a quadratic a y^2 + b y + c with b != 0: Y = 2ay + b generates the same function field
//     and Y^2 = b^2 - 4ac (quadraticRadicandRF), a simple radical of degree 2, certified as above.
//
// Every other model is ok = false. (The genus Hess reads off the D = 0 normal form, Cor 5.5 of
// Hess 2002, needs the two maximal orders to be maximal, which only the radical cross-check of
// hessRiemannRochCompute confirms; it is not used here.)
func certifiedGenus(ext *AlgebraicExtension) (int, bool) {
	if ext == nil || ext.MinimalPoly == nil || ext.MinimalPoly.Degree() < 2 {
		return 0, false
	}
	radical := ext
	if ext.MinimalPoly.Degree() == 2 && quadraticHasYLinearTerm(ext.MinimalPoly) {
		R, completed, okR := quadraticRadicandRF(ext.MinimalPoly)
		if !okR || R == nil || !completed || R.IsZero() {
			return 0, false
		}
		minPoly := polynomial.NewPolyOverFieldMonomial(ext.ExtVar, polynomial.NewRationalOne(), 2).
			Add(polynomial.NewPolyOverFieldConst(R.Simplify().Neg()))
		radical = NewAlgebraicExtension(minPoly, ext.BaseVar, ext.ExtVar)
	}
	model, _ := hessFiniteModel(radical)
	if model == nil || !model.radical {
		return 0, false
	}
	e := hessKnownGenusEntry(radical, model)
	if !e.known || !e.coprimePlace {
		return 0, false
	}
	return e.g, true
}

// certifiedRationalPlaceExists reports whether the function field is CERTIFIED to have a place of
// degree 1 (a Q-rational point): InfinitePlace(ext), or a place of D's support, of certified degree
// 1 (certifiedPlaceDegree). false is "not known", never a proof that none exists.
func certifiedRationalPlaceExists(basis *IntegralBasis, D *Divisor) bool {
	if basis == nil || basis.Extension == nil {
		return false
	}
	if d, ok := certifiedPlaceDegree(basis, InfinitePlace(basis.Extension)); ok && d == 1 {
		return true
	}
	if D == nil {
		return false
	}
	for pl, c := range D.Coeffs {
		if c == 0 {
			continue
		}
		if d, ok := certifiedPlaceDegree(basis, pl); ok && d == 1 {
			return true
		}
	}
	return false
}

// exactDivisorPlan is the place resolution the exact generator check needs for one target
// divisor, built once and reused for every candidate.
type exactDivisorPlan struct {
	ext    *AlgebraicExtension
	model  *hessModel
	xVar   string
	n      int
	fin    []*hessPlaceSet // one complete place set per prime of the target's finite support
	finQ   map[string]bool // the support primes, by hzString of the monic dense prime
	inf    *hessModel
	mScale int
	infSet *hessPlaceSet // the complete place set over infinity
	// infTarget[pi] is the target coefficient at infSet.places[pi].
	infTarget []int
}

// newExactDivisorPlan resolves every place the exact generator check of D will read: the complete
// place set over every prime of D's support (with D's names resolved) and over infinity. nil with
// a reason when any of it is unavailable; the check is then UNDECIDED for every candidate, so a
// caller can skip computing candidates at all.
func newExactDivisorPlan(D *Divisor, basis *IntegralBasis) (*exactDivisorPlan, string) {
	if D == nil || basis == nil || basis.Extension == nil || basis.Extension.MinimalPoly == nil {
		return nil, "nil divisor or basis"
	}
	ext := basis.Extension
	model, why := hessFiniteModel(ext)
	if model == nil {
		return nil, "no monic model over Q[x]: " + why
	}
	plan := &exactDivisorPlan{ext: ext, model: model, xVar: ext.BaseVar, n: model.n, finQ: map[string]bool{}}
	fin, keys, infNamed, whyG := hessGroupPlaces(D, ext.BaseVar)
	if whyG != "" {
		return nil, whyG
	}
	for _, key := range keys {
		g := fin[key]
		ps, whyR := hessResolveFinitePrime(ext, model, g.q, g.qPOF, g.named)
		if ps == nil {
			return nil, "a support prime does not resolve: " + whyR
		}
		if ps.incomplete {
			return nil, "the place set over a support prime is incomplete: " + ps.why
		}
		plan.fin = append(plan.fin, ps)
		plan.finQ[key] = true
	}
	inf, mScale, whyInf := hessInfinityModel(ext)
	if inf == nil {
		return nil, whyInf
	}
	plan.inf, plan.mScale = inf, mScale
	all, whyAll := hessInfinityPlacesAll(ext, inf)
	if all == nil {
		return nil, whyAll
	}
	if all.incomplete {
		return nil, "the place set over infinity is incomplete: " + all.why
	}
	if c, uniform := infiniteTargetUniform(infNamed, len(all.places)); uniform {
		plan.infSet = all
		plan.infTarget = make([]int, len(all.places))
		for i := range plan.infTarget {
			plan.infTarget[i] = c
		}
		return plan, ""
	}
	named, whyN := hessResolveInfinity(ext, inf, infNamed)
	if named == nil {
		return nil, "the infinite places of the target do not resolve: " + whyN
	}
	if named.incomplete || len(named.places) != len(all.places) {
		return nil, "the place set over infinity is incomplete"
	}
	plan.infSet = named
	plan.infTarget = make([]int, len(named.places))
	for pi, c := range named.named {
		plan.infTarget[pi] = c
	}
	return plan, ""
}

// infiniteTargetUniform reports whether the target has the same coefficient c at every one of the
// r places over infinity: no infinite place named (c = 0), or every index 0..r-1 named with one
// common coefficient.
func infiniteTargetUniform(infNamed map[int]int, r int) (int, bool) {
	nonzero := map[int]int{}
	for idx, c := range infNamed {
		if c != 0 {
			nonzero[idx] = c
		}
	}
	if len(nonzero) == 0 {
		return 0, true
	}
	if len(nonzero) != r {
		return 0, false
	}
	c0, first := 0, true
	for idx, c := range nonzero {
		if idx < 0 || idx >= r {
			return 0, false
		}
		if first {
			c0, first = c, false
		} else if c != c0 {
			return 0, false
		}
	}
	return c0, true
}

// check decides div(f) = target from exact data only (see the file comment). decided = false is
// UNDECIDED; equal = false with decided = true is a proof that f is not a generator.
func (plan *exactDivisorPlan) check(f *AlgebraicFunction) (equal, decided bool, why string) {
	if plan == nil {
		return false, false, "no plan"
	}
	if f == nil || f.Rep == nil || f.Rep.IsZero() {
		return false, false, "zero or missing function"
	}
	e, ok := hessElemFromAlg(f, plan.xVar, plan.n)
	if !ok {
		return false, false, "a coefficient of f lies outside Q(x)"
	}
	det := hessNormNumerator(e.num, plan.model.F)
	if hzIsZero(det) {
		return false, false, "zero norm"
	}
	remDen, remDet := hzMonic(e.den), hzMonic(det)
	for _, ps := range plan.fin {
		remDen = hzRemoveFactor(remDen, ps.q)
		remDet = hzRemoveFactor(remDet, ps.q)
	}
	// Primes of den outside the support: f need not be integral there, so they get the full
	// place-by-place test, with target 0, over a CERTIFIED factorization.
	var extra []*hessPlaceSet
	if hzDeg(remDen) > 0 {
		facs, cert, err := factorUnivariateQCertifiedFn(hzToPOF(remDen, plan.xVar))
		if err != nil || !cert {
			return false, false, "the denominator of f outside the support has no certified factorization"
		}
		seen := map[string]bool{}
		for _, fac := range facs {
			if fac == nil || fac.Degree() < 1 {
				continue
			}
			dense, okD := hessPOFToDense(fac)
			if !okD {
				return false, false, "a denominator factor has a coefficient outside Q"
			}
			q := hzMonic(dense)
			key := hzString(q)
			if seen[key] || plan.finQ[key] {
				continue
			}
			seen[key] = true
			ps, whyR := hessResolveFinitePrime(plan.ext, plan.model, q, makeMonic(fac), nil)
			if ps == nil {
				return false, false, "a denominator prime does not resolve: " + whyR
			}
			if ps.incomplete {
				return false, false, "the place set over a denominator prime is incomplete: " + ps.why
			}
			extra = append(extra, ps)
			remDet = hzRemoveFactor(remDet, q)
		}
	}
	if hzDeg(remDet) > 0 {
		// A prime p outside the support and outside den divides the norm: f is integral at every
		// place over p and sum_{P|p} f(P|p) v_P(f) = v_p(det) > 0, so f has a zero there.
		return false, true, "f has a zero outside the target's support"
	}

	mismatch, undecided := false, ""
	test := func(pl hessLocalPlace, elem hessElem, d int) {
		ge, err := pl.valuationAtLeast(elem, d)
		if err != nil {
			undecided = fmt.Sprintf("valuation test at %s failed: %v", pl.describe(), err)
			return
		}
		if !ge {
			mismatch = true
			return
		}
		gt, err := pl.valuationAtLeast(elem, d+1)
		if err != nil {
			undecided = fmt.Sprintf("valuation test at %s failed: %v", pl.describe(), err)
			return
		}
		if gt {
			mismatch = true
		}
	}
	for _, ps := range plan.fin {
		for pi, pl := range ps.places {
			test(pl, e, ps.named[pi])
		}
	}
	for _, ps := range extra {
		for _, pl := range ps.places {
			test(pl, e, 0)
		}
	}
	ei := hessElemToInfinity(e, plan.mScale)
	for pi, pl := range plan.infSet.places {
		test(pl, ei, plan.infTarget[pi])
	}
	if mismatch {
		return false, true, "a valuation differs from the target"
	}
	if undecided != "" {
		return false, false, undecided
	}
	return true, true, ""
}

// exactGeneratorDivisorCheck is newExactDivisorPlan(D).check(f) for a single candidate.
func exactGeneratorDivisorCheck(f *AlgebraicFunction, D *Divisor, basis *IntegralBasis) (equal, decided bool, why string) {
	plan, whyP := newExactDivisorPlan(D, basis)
	if plan == nil {
		return false, false, whyP
	}
	return plan.check(f)
}

// hzRemoveFactor divides a by the prime q as often as q divides it.
func hzRemoveFactor(a, q hzPoly) hzPoly {
	cur := hzTrim(a)
	if len(cur) == 0 || hzDeg(q) < 1 {
		return cur
	}
	for hzDeg(cur) >= hzDeg(q) {
		quo, rem, ok := hzDivMod(cur, q)
		if !ok || len(rem) != 0 {
			break
		}
		cur = quo
	}
	return cur
}

// hzToPOF converts a dense polynomial over Q to a PolyOverField in v.
func hzToPOF(a hzPoly, v string) *polynomial.PolyOverField {
	out := polynomial.NewPolyOverFieldZero()
	for i, c := range hzTrim(a) {
		if c.Sign() == 0 {
			continue
		}
		out = out.Add(polynomial.NewPolyOverFieldMonomial(v, polynomial.NewRationalConst(new(big.Rat).Set(c)), i))
	}
	return out
}
