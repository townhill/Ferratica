// riemann_roch_hess.go
//
// Exact Riemann-Roch spaces L(D) over Q for algebraic function fields K(x, y) of ANY degree n,
// by the method of
//
//	F. Hess, Computing Riemann-Roch spaces in algebraic function fields and related topics,
//	J. Symbolic Computation 33 (2002), 425-445   (pdf/Hess_Computing_Riemann_Roch_Spaces_...pdf;
//	PDF page N is journal page 424+N).
//
// This replaces, for degree >= 3, the candidate-span search of riemannRochBasisGeneralExact
// (riemann_roch.go), whose "exact" bit is NOT a certificate there (Ferratica-2uww:
// y^3 = x, D = Q0 - P1 reports dimension 3 for a degree-0 divisor, so l(D) <= 1 is violated).
// It is wired in through riemannRochExactSpace (riemann_roch.go), which feeds
// riemannRochBasisGeneralExact, the public certified API, IsPrincipal, FindGenerator and the
// log-divisor generator search (stage B of the bead).
//
// THE METHOD (Hess Prop 5.3, Thm 5.1, Alg 6.1; printed pp.431-434).
//
//	S = the places over x = infinity; o^S = Cl(k[x], F) the finite maximal order, o_S the
//	infinite one. Then
//
//	    L(D) = (D^S)^{-1} ∩ (D_S)^{-1},
//	    (D^S)^{-1} = { a : v_P(a) >= -D_P for every FINITE place P }   (free k[x]-module, rank n),
//	    (D_S)^{-1} = { a : v_P(a) >= -D_P for every place P over infinity }  (free o_inf-module).
//
//	(1) A k[x]-basis v'_1..v'_n of (D^S)^{-1} and an o_inf-basis b_1..b_n of (D_S)^{-1} are built
//	    from EXACT LOCAL CONDITIONS, one prime at a time:
//	      start   (1/A) o^S with A = prod p^{c_p},  c_p = max over P|p with D_P > 0 of ceil(D_P/e_P);
//	      impose  v_P(sum lambda_i omega_i) >= m_P := e_P c_p - D_P  at EVERY place P over every
//	              prime p in the support of D whenever it is not automatic (m_P > 0). That includes
//	              the places over p with D_P = 0, which still need v_P >= 0 as soon as c_p > 0
//	              (hole 1 of Ferratica-2uww).
//	      Each condition is k-linear in lambda modulo p^N, N = ceil(m_P/e_P); the constrained set is
//	      the k[x]-lattice spanned by the kernel and p^N e_i (Hermite basis over Q[x]).
//	      At infinity the same with t = 1/x on x^{c_inf} o_S, whose basis comes from
//	      localIntegralBasisAtInfinity (Trager Ch.2 §2.3), and with the lattice imposed on
//	      the o_inf-module as a whole (hole 2: no per-candidate filtering).
//	(2) M in k(x)^{n x n} with (b_1..b_n) M = (v'_1..v'_n).
//	(3) Column-reduce M over k[x] (Lemma 4.1 (i): the leading coefficient vectors of the columns
//	    become k-linearly independent; Cor 4.3 / 4.4), giving v_1..v_n and d_1 >= ... >= d_n with
//	    deg(column i of M T_2) = -d_i.
//	(4) {x^j v_i : 0 <= j <= d_i} is a k-basis of L(D) (Thm 5.1, proof p.432), EMPTY when every
//	    d_i < 0. There is no x-degree cap and no candidate enumeration (hole 3).
//
// WHAT "ok = true" MEANS. The returned space is exactly L(D), over the constant field Q:
//
//   - every local condition is imposed at EVERY place of the support (and over every support
//     prime, when c_p > 0) by exact arithmetic -- Hensel lifting of the residue factor at an
//     unramified place, the Eisenstein valuation formula at a totally ramified radical place --
//     so the constrained module is exactly (D^S)^{-1} and (D_S)^{-1};
//   - the reduction is Hess's algorithm, which is exact;
//   - and the output is re-verified (see "SELF-CHECKS").
//
// ok = false is a DECLINE (an unsupported shape), never a statement about L(D). It is returned for:
//
//   - a constant field other than Q (a coefficient that is not a rational number, e.g. a symbolic
//     parameter), a non-monic or non-polynomial defining polynomial, degree < 2;
//   - a finite Prime that is not irreducible over Q, or a BranchIdx outside the range of the
//     repo's own place enumeration for that prime (Puiseux order for the RATIONAL places over a
//     linear prime -- a place of residue degree > 1 there is nameable only as the single place
//     over its prime, BranchIdx 0, because the rest of the repo reads any other index through the
//     branch-agnostic norm fallback; the sorted residue-field factors for a nonlinear one, the
//     Newton-polygon order of infinitePlacesAtInfinity at infinity);
//   - a factorization that defines places -- the residue factors over a support prime, the
//     irreducibility of a Place.Prime, the characteristic polynomials at infinity -- that cannot
//     be CERTIFIED complete (reason factorizationNotCertifiedReason, certified_factorization.go;
//     Ferratica-peu9). An under-factored residue merges several places into one of the
//     summed residue degree, and every local condition, the weighted degree and Cor 5.5 are then
//     consistent with the merged place, so no self-check below can catch it;
//   - a place P of the support, or any place that needs a condition, whose local structure is not
//     expressible exactly: a ramified place of a non-radical model, a radical prime with
//     gcd(n, v_p(f)) > 1, an irreducible residue factor of multiplicity > 1 outside the Eisenstein
//     case, a Newton-polygon segment at infinity with e > 1 outside the Eisenstein case, and the
//     BranchIdx of an infinite place of an even-degree quadratic curve (no convention exists);
//   - the integral bases (finite or infinite) being unavailable.
//
// SELF-CHECKS (any failure is an ERROR, never ok = true):
//   - the leading-coefficient vectors of the reduced columns are k-independent (the reduction
//     loop ends only then), so the v_i are k(x)-independent;
//   - the coordinate matrix M is re-verified, (b) M = (v'), in exact dense arithmetic;
//   - every returned element x^j v_i satisfies every local condition (re-evaluated freshly on the
//     final element at freshly resolved places) and A*v_i has polynomial coordinates in o^S;
//   - the exact norm of v_i (a dense determinant, independent of Norm()) and of x^{d_i} v_i obeys
//     the necessary inequality v_p(N(h)) >= -sum_{P|p} f(P|p) D_P at every prime of the support
//     and at infinity;
//   - Hess Cor 5.5, sum d_i = deg D + (1 - g) - n. The genus g is read off the normal form of
//     D = 0 (no local condition at all), so the identity ties every local condition at every
//     place to the two maximal orders; for an absolutely irreducible simple radical y^n = f the
//     D = 0 genus must in addition equal the Riemann-Hurwitz value, which certifies the maximal
//     order bases themselves. For other models the D = 0 genus is the only reference
//     (hessResult.genusIndependent is then false).
//
// NOT IMPLEMENTED (declined, see above): ramified places of non-radical models. The repo's
// Puiseux enumeration (places.go) is a rational-only heuristic whose place set is not certified
// complete (IsComplete), so it cannot supply the exact local coordinates plus the complete
// complement this method needs; Hess/Ore-Montes style local data would be the correct source.
//
// Tests: riemann_roch_hess_test.go (Hess Example 6.3, the 2uww counterexample, an exact oracle on
// y^n = x, genus-1 cubic with hand-derived principal classes, agreement with
// hyperellipticRiemannRochExact, higher-genus superelliptic, declines).
package algebraic

import (
	"ferratica/polynomial"
	"fmt"
	"math/big"
	"sort"
	"strings"
	"sync"
)

// hessResult is the outcome of a successful hessRiemannRochBasis computation.
type hessResult struct {
	space []*AlgebraicFunction
	// vs is built on demand (algVs): the reduced basis vectors are the biggest objects of a
	// computation on a divisor of large degree and almost no caller wants them.
	vsOnce sync.Once
	vs     []*AlgebraicFunction
	ext    *AlgebraicExtension
	ds     []int
	// denseVs / denseSpace are the same elements in dense (num/den over Q[x]) form, which is what
	// the self-checks read; building the function-field objects is the expensive part.
	denseVs     []hessElem
	denseSpace  []hessElem
	weightedDeg int // deg_Q D = sum_P D_P * f_P
	genus       int // from the D = 0 normal form (Cor 5.5)
	// genusIndependent: the D = 0 genus was also confirmed by Riemann-Hurwitz (a radical y^n = f).
	genusIndependent bool
}

// algVs returns the reduced k[x]-basis v_1..v_n of (D^S)^{-1} as function-field elements, building
// them on first use.
func (r *hessResult) algVs() []*AlgebraicFunction {
	r.vsOnce.Do(func() {
		r.vs = make([]*AlgebraicFunction, len(r.denseVs))
		for i, e := range r.denseVs {
			r.vs[i] = hessAlgFromElem(e, r.ext)
		}
	})
	return r.vs
}

// hessRiemannRochBasis computes L(D) = {a : (a) + D >= 0} ∪ {0} exactly for the divisor D on the
// function field of basis.Extension, by Hess's method (see the file comment).
//
//	space  a Q-basis of L(D): {x^j v_i : 0 <= j <= d_i}; empty when L(D) = {0}
//	vs     the reduced k[x]-basis v_1..v_n of (D^S)^{-1} (Hess Thm 5.1)
//	ds     the k[x]-invariants d_1 >= ... >= d_n
//	ok     false is a DECLINE (unsupported shape), never a wrong answer; ok = true means the space
//	       is EXACTLY L(D)
//	err    a failed self-check or an internal inconsistency; never combined with ok = true
func hessRiemannRochBasis(D *Divisor, basis *IntegralBasis) (space []*AlgebraicFunction, vs []*AlgebraicFunction, ds []int, ok bool, err error) {
	res, _, err := hessRiemannRochCompute(D, basis)
	if err != nil {
		return nil, nil, nil, false, err
	}
	if res == nil {
		return nil, nil, nil, false, nil
	}
	space = res.space
	if space == nil {
		space = []*AlgebraicFunction{} // ok with an empty slice is the PROOF that L(D) = {0}
	}
	return space, res.algVs(), res.ds, true, nil
}

// hessDeclineReason runs hessRiemannRochBasis and returns the reason for a decline (empty when
// the computation succeeded or failed with an error). Tests use it to pin WHY a shape declines.
func hessDeclineReason(D *Divisor, basis *IntegralBasis) string {
	_, reason, _ := hessRiemannRochCompute(D, basis)
	return reason
}

// ---------------------------------------------------------------------------------------
// Models
// ---------------------------------------------------------------------------------------

// hessModel is a monic defining polynomial sum_j F[j](z) Y^j over Q[z] together with, when it is
// a simple radical Y^n = g(z), the radicand g.
type hessModel struct {
	n       int
	F       []hzPoly
	radical bool
	g       hzPoly
}

func (m *hessModel) detectRadical() {
	m.radical = false
	if m.n < 2 || hzIsZero(m.F[0]) {
		return
	}
	for j := 1; j < m.n; j++ {
		if !hzIsZero(m.F[j]) {
			return
		}
	}
	m.radical = true
	m.g = hzNeg(m.F[0])
}

// hessRFToDense reads a rational function as num/den over Q in the variable v. ok = false for a
// coefficient that is not a rational number (symbolic parameter) or another variable.
func hessRFToDense(rf *polynomial.RationalFunc, v string) (num, den hzPoly, ok bool) {
	if rf == nil || rf.IsZero() {
		return nil, hzInt(1), true
	}
	nc, ok1 := polyMVConstCoeffsInVar(rf.Num, v)
	if !ok1 {
		return nil, nil, false
	}
	var dc []*big.Rat
	if rf.Den == nil {
		dc = []*big.Rat{big.NewRat(1, 1)}
	} else {
		var ok2 bool
		dc, ok2 = polyMVConstCoeffsInVar(rf.Den, v)
		if !ok2 {
			return nil, nil, false
		}
	}
	den = hzTrim(hzPoly(dc))
	if len(den) == 0 {
		return nil, nil, false
	}
	return hzTrim(hzPoly(nc)), den, true
}

// hessPOFToDense reads a polynomial over the field (rational-constant coefficients) as a dense
// polynomial in its own variable.
func hessPOFToDense(p *polynomial.PolyOverField) (hzPoly, bool) {
	if p == nil {
		return nil, false
	}
	if p.IsZero() {
		return nil, true
	}
	deg := p.Degree()
	out := make(hzPoly, deg+1)
	for i := range out {
		out[i] = new(big.Rat)
	}
	if p.Const != nil && !p.Const.IsZero() {
		c := extractRationalConst(p.Const)
		if c == nil {
			return nil, false
		}
		out[0].Set(c)
	}
	for t := p.Head; t != nil; t = t.Next {
		if t.Coeff == nil || t.Coeff.IsZero() {
			continue
		}
		c := extractRationalConst(t.Coeff)
		if c == nil || t.Exp < 0 || t.Exp > deg {
			return nil, false
		}
		out[t.Exp].Add(out[t.Exp], c)
	}
	return hzTrim(out), true
}

// hessFiniteModel reads the defining polynomial of ext as a monic polynomial over Q[x].
func hessFiniteModel(ext *AlgebraicExtension) (*hessModel, string) {
	F := ext.MinimalPoly
	n := F.Degree()
	if n < 2 {
		return nil, "extension degree < 2"
	}
	coeffs := make([]hzPoly, n+1)
	read := func(j int, rf *polynomial.RationalFunc) string {
		if rf == nil || rf.IsZero() {
			return ""
		}
		num, den, ok := hessRFToDense(rf, ext.BaseVar)
		if !ok {
			return "defining polynomial has a coefficient outside Q[x]"
		}
		if hzDeg(den) != 0 {
			return "defining polynomial has a non-polynomial coefficient"
		}
		coeffs[j] = hzScale(num, new(big.Rat).Inv(hzLead(den)))
		return ""
	}
	if why := read(0, F.Const); why != "" {
		return nil, why
	}
	for t := F.Head; t != nil; t = t.Next {
		if t.Exp < 0 || t.Exp > n {
			return nil, "malformed defining polynomial"
		}
		if why := read(t.Exp, t.Coeff); why != "" {
			return nil, why
		}
	}
	if hzDeg(coeffs[n]) != 0 {
		return nil, "defining polynomial is not monic with constant leading coefficient"
	}
	inv := new(big.Rat).Inv(hzLead(coeffs[n]))
	for j := range coeffs {
		coeffs[j] = hzScale(coeffs[j], inv)
	}
	m := &hessModel{n: n, F: coeffs}
	m.detectRadical()
	return m, ""
}

// hessInfinityModel is G(t, Y) = t^{mn} F(1/t, Y/t^m), monic in Y (infinite_places.go).
func hessInfinityModel(ext *AlgebraicExtension) (*hessModel, int, string) {
	rm, ok := buildScaledReciprocalModel(ext)
	if !ok {
		return nil, 0, "the reciprocal model at infinity is unavailable (non-polynomial or non-monic defining polynomial)"
	}
	coeffs := make([]hzPoly, rm.Degree+1)
	for j := 0; j <= rm.Degree; j++ {
		coeffs[j] = hzTrim(hzPoly(rm.Coeffs[j]))
	}
	m := &hessModel{n: rm.Degree, F: coeffs}
	m.detectRadical()
	return m, rm.Scale, ""
}

// hessElemFromAlg writes f = sum_k num_k(z) y^k / den(z) over one common denominator.
func hessElemFromAlg(f *AlgebraicFunction, xVar string, n int) (hessElem, bool) {
	if f == nil || f.Rep == nil {
		return hessElem{}, false
	}
	type pair struct{ num, den hzPoly }
	parts := make(map[int]pair)
	den := hzInt(1)
	add := func(k int, rf *polynomial.RationalFunc) bool {
		if rf == nil || rf.IsZero() {
			return true
		}
		if k < 0 || k >= n {
			return false
		}
		nn, dd, ok := hessRFToDense(rf, xVar)
		if !ok {
			return false
		}
		parts[k] = pair{nn, dd}
		den = hzLCM(den, dd)
		return true
	}
	if !add(0, f.Rep.Const) {
		return hessElem{}, false
	}
	for t := f.Rep.Head; t != nil; t = t.Next {
		if !add(t.Exp, t.Coeff) {
			return hessElem{}, false
		}
	}
	num := make([]hzPoly, n)
	for k, p := range parts {
		quo, _, _ := hzDivMod(den, p.den)
		num[k] = hzMul(p.num, quo)
	}
	return hessElem{num: num, den: den}, true
}

// hessElemToInfinity maps u = sum c_k(x) y^k to the model at infinity, x = 1/t and Y = y t^m:
// sum_k [c_k(1/t) t^{-mk}] Y^k, rewritten over a common denominator that is a polynomial in t.
func hessElemToInfinity(e hessElem, m int) hessElem {
	d := hzDeg(e.den)
	exps := make([]int, len(e.num))
	minExp := 0
	first := true
	for k, c := range e.num {
		if hzIsZero(c) {
			continue
		}
		exps[k] = d - hzDeg(c) - m*k
		if first || exps[k] < minExp {
			minExp = exps[k]
			first = false
		}
	}
	S := 0
	if !first && minExp < 0 {
		S = -minExp
	}
	num := make([]hzPoly, len(e.num))
	for k, c := range e.num {
		if hzIsZero(c) {
			continue
		}
		num[k] = hzShiftUp(hzReverse(c, hzDeg(c)), exps[k]+S)
	}
	den := hzShiftUp(hzReverse(e.den, d), S)
	return hessElem{num: num, den: den}
}

// ---------------------------------------------------------------------------------------
// Conversion back to the repo's types
// ---------------------------------------------------------------------------------------

func hzToPolyMV(a hzPoly, v string) *polynomial.PolyMV {
	res := polynomial.NewPolyZero()
	for i, c := range hzTrim(a) {
		if c.Sign() == 0 {
			continue
		}
		term := polynomial.NewPolyConst(c)
		if i > 0 {
			term = term.Mul(polynomial.NewPolyMVTerm(v, i))
		}
		res = res.Add(term)
	}
	return res
}

func hzToRF(num, den hzPoly, v string) *polynomial.RationalFunc {
	return polynomial.NewRationalFunc(hzToPolyMV(num, v), hzToPolyMV(den, v)).Simplify()
}

// ---------------------------------------------------------------------------------------
// Places
// ---------------------------------------------------------------------------------------

// hessPlaceSet is every place over one prime q (or over infinity) that this code can represent.
type hessPlaceSet struct {
	q          hzPoly
	places     []hessLocalPlace
	named      map[int]int // index into places -> coefficient of D
	incomplete bool        // some place over q cannot be represented
	why        string
}

type hessResidueFactor struct {
	phi  hwPoly
	mult int
	key  string
}

// hessPureMemo memoizes pure functions of (printed model, prime): the residue factorization of the
// defining polynomial modulo a prime, the Puiseux place list above a rational point, and the
// irreducibility of a prime. The generator search and the order ladder resolve the same few primes
// over and over (every rung, and again in the self-check), and the factorizations
// (FactorUnivariateQ, FactorOverNumberField) are the expensive part of a place resolution. The
// stored values are only read afterwards.
var hessPureMemo = struct {
	mu      sync.Mutex
	factors map[string]hessFactorsEntry
	puiseux map[string]hessPuiseuxEntry
	irreduc map[string]hessIrreducEntry
}{
	factors: map[string]hessFactorsEntry{},
	puiseux: map[string]hessPuiseuxEntry{},
	irreduc: map[string]hessIrreducEntry{},
}

type hessIrreducEntry struct {
	irreducible bool
	certified   bool
}

type hessFactorsEntry struct {
	factors []hessResidueFactor
	reason  string
}

type hessPuiseuxEntry struct {
	places *PuiseuxPlaceCollection
	err    error
}

func hessMemoCapReset[T any](m *map[string]T) {
	if len(*m) >= 8*hessZeroCacheCap {
		*m = map[string]T{}
	}
}

// hessPrimeIrreducible is polyOverFieldIrreducibleOverQ (PROVEN irreducible over Q), memoized by
// the printed prime.
func hessPrimeIrreducible(qPOF *polynomial.PolyOverField) bool {
	irr, cert := hessPrimeIrreducibility(qPOF)
	return irr && cert
}

// hessPrimeIrreducibility is polyOverFieldIrreducibilityOverQ memoized by the printed prime:
// certified = false means the factorization of the prime could not be certified complete
// (Ferratica-peu9), so neither "irreducible" nor "reducible" is proven.
func hessPrimeIrreducibility(qPOF *polynomial.PolyOverField) (irreducible, certified bool) {
	key := qPOF.String()
	hessPureMemo.mu.Lock()
	v, hit := hessPureMemo.irreduc[key]
	hessPureMemo.mu.Unlock()
	if hit {
		return v.irreducible, v.certified
	}
	v.irreducible, v.certified = polyOverFieldIrreducibilityOverQ(qPOF)
	hessPureMemo.mu.Lock()
	hessMemoCapReset(&hessPureMemo.irreduc)
	hessPureMemo.irreduc[key] = v
	hessPureMemo.mu.Unlock()
	return v.irreducible, v.certified
}

// hessPuiseuxPlaces is ComputePuiseuxPlacesAbove at the rational point a, memoized per model.
func hessPuiseuxPlaces(ext *AlgebraicExtension, a *big.Rat) (*PuiseuxPlaceCollection, error) {
	key := hessExtSignature(ext) + "#" + a.RatString()
	hessPureMemo.mu.Lock()
	e, hit := hessPureMemo.puiseux[key]
	hessPureMemo.mu.Unlock()
	if hit {
		return e.places, e.err
	}
	places, err := ComputePuiseuxPlacesAbove(ext, polynomial.NewRationalConst(a))
	hessPureMemo.mu.Lock()
	hessMemoCapReset(&hessPureMemo.puiseux)
	hessPureMemo.puiseux[key] = hessPuiseuxEntry{places: places, err: err}
	hessPureMemo.mu.Unlock()
	return places, err
}

// hessResidueFactors factors the model polynomial modulo q over K_q = Q[z]/(q); memoized per
// (printed model, prime). Every factor is a place (or, with multiplicity > 1, a lump of places),
// so the factorization must be CERTIFIED complete (Ferratica-peu9): an under-factored
// residue merges places -- y^36 = x - 1 over x = 0 has y^36 + 1 = Phi_8 Phi_24 Phi_72, three
// places of degrees 4, 8 and 24, which FactorUnivariateQ returned as ONE factor of degree 36 --
// and every local condition, the weighted degree and L(D) built on the merged place are wrong
// while the self-checks stay consistent with it. An uncertified factorization is a decline with
// factorizationNotCertifiedReason.
func hessResidueFactors(ext *AlgebraicExtension, model *hessModel, q hzPoly, qPOF *polynomial.PolyOverField) ([]hessResidueFactor, string) {
	key := hessExtSignature(ext) + "#" + hzString(q)
	hessPureMemo.mu.Lock()
	e, hit := hessPureMemo.factors[key]
	hessPureMemo.mu.Unlock()
	if hit {
		return e.factors, e.reason
	}
	factors, reason := hessResidueFactorsUncached(ext, model, q, qPOF)
	hessPureMemo.mu.Lock()
	hessMemoCapReset(&hessPureMemo.factors)
	hessPureMemo.factors[key] = hessFactorsEntry{factors: factors, reason: reason}
	hessPureMemo.mu.Unlock()
	return factors, reason
}

func hessResidueFactorsUncached(ext *AlgebraicExtension, model *hessModel, q hzPoly, qPOF *polynomial.PolyOverField) ([]hessResidueFactor, string) {
	n := model.n
	var out []hessResidueFactor
	if hzDeg(q) == 1 {
		a := new(big.Rat).Neg(hzCoef(q, 0))
		poly := polynomial.NewPolyOverFieldZero()
		for j := 0; j <= n; j++ {
			c := hzEval(model.F[j], a)
			if c.Sign() != 0 {
				poly = poly.Add(polynomial.NewPolyOverFieldMonomial(ext.ExtVar, polynomial.NewRationalConst(c), j))
			}
		}
		factors, certified, err := factorUnivariateQCertifiedFn(poly)
		if err != nil {
			return nil, fmt.Sprintf("factoring the model modulo the prime failed: %v", err)
		}
		if !certified {
			return nil, factorizationNotCertifiedReason + " (the model modulo a linear prime)"
		}
		byKey := map[string]*hessResidueFactor{}
		var keys []string
		for _, fac := range factors {
			if fac == nil || fac.Degree() < 1 {
				continue
			}
			dense, ok := hessPOFToDense(fac)
			if !ok {
				return nil, "residue factor has a non-rational coefficient"
			}
			dense = hzMonic(dense)
			key := hzString(dense)
			if byKey[key] == nil {
				phi := make(hwPoly, len(dense))
				for i := range dense {
					phi[i] = hzConst(dense[i])
				}
				byKey[key] = &hessResidueFactor{phi: phi, key: key}
				keys = append(keys, key)
			}
			byKey[key].mult++
		}
		sort.Strings(keys)
		total := 0
		for _, k := range keys {
			out = append(out, *byKey[k])
			total += byKey[k].mult * (len(byKey[k].phi) - 1)
		}
		if total != n {
			return nil, "residue factorization does not account for the full degree"
		}
		return out, ""
	}

	branches, certified, err := finitePrimeBranchesFromResidueFieldCertified(ext, qPOF)
	if err != nil {
		return nil, fmt.Sprintf("residue-field branches unavailable: %v", err)
	}
	if !certified {
		return nil, factorizationNotCertifiedReason + " (the residue-field branches of a nonlinear prime)"
	}
	R1 := hzRing{q}
	total := 0
	for _, br := range branches {
		if br.Factor == nil || br.Factor.Degree() < 1 {
			return nil, "malformed residue-field branch"
		}
		deg := br.Factor.Degree()
		phi := make(hwPoly, deg+1)
		coeffAt := func(k int) *polynomial.RationalFunc {
			if k == 0 {
				return br.Factor.Const
			}
			for t := br.Factor.Head; t != nil; t = t.Next {
				if t.Exp == k {
					return t.Coeff
				}
			}
			return nil
		}
		for k := 0; k <= deg; k++ {
			rf := coeffAt(k)
			if rf == nil || rf.IsZero() {
				continue
			}
			num, den, ok := hessRFToDense(rf, ext.BaseVar)
			if !ok {
				return nil, "residue-field branch has a non-rational coefficient"
			}
			dinv, okI := R1.inv(den)
			if !okI {
				return nil, "residue-field branch coefficient has a denominator divisible by the prime"
			}
			phi[k] = R1.mul(R1.red(num), dinv)
		}
		phi = R1.wTrim(phi)
		if len(phi) != deg+1 {
			return nil, "residue-field branch is not of the stated degree"
		}
		lead := phi[deg]
		if !hzEq(lead, hzInt(1)) {
			li, okI := R1.inv(lead)
			if !okI {
				return nil, "residue-field branch has a zero leading coefficient"
			}
			phi = R1.wScale(phi, li)
		}
		keyParts := make([]string, len(phi))
		for i := range phi {
			keyParts[i] = hzString(phi[i])
		}
		out = append(out, hessResidueFactor{phi: phi, mult: br.Ramification, key: fmt.Sprint(keyParts)})
		total += br.Ramification * deg
	}
	if total != n {
		return nil, "residue-field factorization does not account for the full degree"
	}
	return out, ""
}

// hessResolveFinitePrime builds the places over the monic irreducible prime q and resolves the
// BranchIdx values of D at q (named: BranchIdx -> coefficient).
func hessResolveFinitePrime(ext *AlgebraicExtension, model *hessModel, q hzPoly, qPOF *polynomial.PolyOverField, named map[int]int) (*hessPlaceSet, string) {
	ps := &hessPlaceSet{q: q, named: map[int]int{}}

	// (a) The Eisenstein case: a simple radical Y^n = g with gcd(n, v_q(g)) = 1 has exactly one
	// place over q, totally ramified (v_P(Y)*n = e*v and gcd(n, v) = 1 force e = n).
	if model.radical {
		v := hzVal(model.g, q)
		if v >= 1 && gcdInt(model.n, v) == 1 {
			ps.places = []hessLocalPlace{&hessTPlace{q: q, n: model.n, v: v}}
			for idx, c := range named {
				if idx != 0 {
					return nil, "BranchIdx out of range: a totally ramified prime has a single place"
				}
				ps.named[0] += c
			}
			return ps, ""
		}
	}

	// (b) Unramified places from the factors of the model modulo q of multiplicity one.
	factors, why := hessResidueFactors(ext, model, q, qPOF)
	if why != "" {
		return nil, why
	}
	placeOfFactor := map[string]int{}
	for _, f := range factors {
		if f.mult == 1 {
			placeOfFactor[f.key] = len(ps.places)
			ps.places = append(ps.places, &hessUPlace{q: q, phi: f.phi, fw: model.F})
		} else {
			ps.incomplete = true
			ps.why = fmt.Sprintf("an irreducible residue factor of degree %d has multiplicity %d (ramified or non-separated places over the prime)", len(f.phi)-1, f.mult)
		}
	}
	if len(named) == 0 {
		return ps, ""
	}

	if hzDeg(q) == 1 {
		a := new(big.Rat).Neg(hzCoef(q, 0))
		places, err := hessPuiseuxPlaces(ext, a)
		if err != nil || places == nil {
			return nil, "Puiseux places above the linear prime are unavailable"
		}
		// The Puiseux enumeration is rational-only: a prime over which every place has an
		// irrational residue field (an inert prime of a quadratic curve, y^3 = 2 above x = 1)
		// yields NO branches. The repo then names the place BranchIdx 0 (its valuations fall back
		// to the branch-agnostic norm), which is unambiguous exactly when the prime has ONE place.
		if len(places.Places) == 0 && len(ps.places) == 1 && !ps.incomplete {
			for idx, c := range named {
				if idx != 0 {
					return nil, "BranchIdx out of range: the prime has a single place"
				}
				ps.named[0] += c
			}
			return ps, ""
		}
		// BRANCHIDX CONVENTION over a linear prime (the repo's, stage A of Ferratica-2uww;
		// restored in Ferratica-peu9): BranchIdx names the place at that index of
		// ComputePuiseuxPlacesAbove -- the historic rational branches first, in their order, then
		// the Newton-certified places they did not cover (Ferratica-0y53q.7), among them
		// the places of residue degree > 1, which have no Puiseux branch. Such a place is named
		// here when it is the SINGLE place over the prime, or when it is unramified on the
		// horizontal segment and so IS a simple residue factor psi of the model (Kummer); the
		// rest of the repo reads the same index (valuationAtPlaceWithPuiseux uses the exact
		// valuations of the complete set). Any other index -- a ramified place, or a place of
		// residue degree > 1 on a sloped segment -- DECLINES. Places not named still receive
		// their local conditions below as complement places (ps.places holds every place over
		// the prime), so L(D) for a divisor supported elsewhere stays exact.
		for idx, c := range named {
			if idx < 0 || idx >= len(places.Places) {
				return nil, fmt.Sprintf("BranchIdx %d is outside the Puiseux place list of the prime (%d places): it names no rational place, and a place of residue degree > 1 is nameable only as the single place over its prime", idx, len(places.Places))
			}
			pp := places.Places[idx]
			br := pp.PuiseuxBranch
			if br == nil && pp.ResidueDegree > 1 && pp.newton != nil {
				// A place of residue degree > 1, certified by the Newton polygon
				// (Ferratica-0y53q.7). Unramified on the horizontal segment it IS the
				// residue factor psi of F(a, Y) (Kummer, Stichtenoth Thm 3.3.7, printed p.86);
				// as the single place over the prime it is that place whatever its shape.
				pi := -1
				if len(ps.places) == 1 && !ps.incomplete && len(places.Places) == 1 {
					pi = 0
				} else if pp.newton.p == 0 && pp.newton.q == 1 {
					if dense, okD := hessPOFToDense(pp.newton.psi); okD {
						if k, okK := placeOfFactor[hzString(hzMonic(dense))]; okK {
							pi = k
						}
					}
				}
				if pi < 0 {
					return nil, "the named place has residue degree > 1 and is not a simple residue factor of the model"
				}
				ps.named[pi] += c
				continue
			}
			// An unramified branch y = b + c_1 (x-a) + ... has InitialExp 0 and value b; one that
			// starts at a positive integer exponent has b = 0.
			if br == nil || br.InitialExp == nil || br.InitialExp.Sign() < 0 || !br.InitialExp.IsInt() ||
				br.Ramification != 1 {
				return nil, "the named place is ramified or has a non-constant branch: not expressible exactly"
			}
			b := new(big.Rat)
			if br.InitialExp.Sign() == 0 {
				if len(br.Coefficients) == 0 || br.Coefficients[0] == nil {
					return nil, "the named place has no branch value"
				}
				b = br.Coefficients[0]
			}
			phi := hwPoly{hzConst(new(big.Rat).Neg(b)), hzInt(1)}
			key := hzString(hzPoly{new(big.Rat).Neg(b), big.NewRat(1, 1)})
			pi, okP := placeOfFactor[key]
			if !okP {
				return nil, "the named branch value is not a simple root of the model modulo the prime"
			}
			_ = phi
			ps.named[pi] += c
		}
		return ps, ""
	}

	// factors holds exactly one entry per residue-field branch, in the repo's BranchIdx order
	// (hessResidueFactorsUncached walks finitePrimeBranchesFromResidueField), so BranchIdx indexes it.
	for idx, c := range named {
		if idx < 0 || idx >= len(factors) {
			return nil, fmt.Sprintf("BranchIdx %d is outside the residue-field branch list of the prime (%d branches)", idx, len(factors))
		}
		pi, okP := placeOfFactor[factors[idx].key]
		if !okP {
			return nil, "the named place lies over a residue factor of multiplicity > 1: not expressible exactly"
		}
		ps.named[pi] += c
	}
	return ps, ""
}

// hessResolveInfinity builds the places over x = infinity (in the model at t = 1/x) and
// resolves the BranchIdx values of D there.
func hessResolveInfinity(ext *AlgebraicExtension, inf *hessModel, named map[int]int) (*hessPlaceSet, string) {
	t := hzVar()
	ps := &hessPlaceSet{q: t, named: map[int]int{}}
	if len(named) == 0 {
		return ps, ""
	}
	if inf.radical {
		v := hzVal(inf.g, t)
		if v >= 1 && gcdInt(inf.n, v) == 1 {
			ps.places = []hessLocalPlace{&hessTPlace{q: t, n: inf.n, v: v}}
			for idx, c := range named {
				if idx != 0 {
					return nil, "BranchIdx out of range: a totally ramified infinity has a single place"
				}
				ps.named[0] += c
			}
			return ps, ""
		}
	}
	if ext.MinimalPoly.Degree() == 2 {
		return nil, "an infinite place of an even-degree quadratic curve has no BranchIdx convention"
	}
	details, whyDetails := infinitePlaceDetailsAtInfinityReason(ext)
	if whyDetails != "" {
		if strings.HasPrefix(whyDetails, factorizationNotCertifiedReason) {
			return nil, whyDetails
		}
		return nil, "the places over infinity are not computable (Newton-polygon first stage declines: " + whyDetails + ")"
	}
	placeOfDetail := map[int]int{}
	for i, d := range details {
		if d.Ramification != 1 {
			ps.incomplete = true
			ps.why = "a place over infinity has ramification index > 1 outside the Eisenstein case"
			continue
		}
		up, whyU := hessInfinityUPlace(inf, d)
		if up == nil {
			return nil, whyU
		}
		placeOfDetail[i] = len(ps.places)
		ps.places = append(ps.places, up)
	}
	for idx, c := range named {
		pi, okP := placeOfDetail[idx]
		if !okP {
			if idx < 0 || idx >= len(details) {
				return nil, fmt.Sprintf("BranchIdx %d is outside the places over infinity (%d places)", idx, len(details))
			}
			return nil, "the named infinite place is ramified outside the Eisenstein case: not expressible exactly"
		}
		ps.named[pi] += c
	}
	return ps, ""
}

// hessInfinityUPlace builds the unramified place at infinity of one Newton-polygon detail (e = 1)
// in the model inf at t = 1/x.
func hessInfinityUPlace(inf *hessModel, d infinitePlaceDetail) (*hessUPlace, string) {
	t := hzVar()
	dense, okD := hessPOFToDense(d.Factor)
	if !okD {
		return nil, "infinite place factor has a non-rational coefficient"
	}
	dense = hzMonic(dense)
	phi := make(hwPoly, len(dense))
	for k := range dense {
		phi[k] = hzConst(dense[k])
	}
	// Y = t^p W; G_W(t, W) = t^{-mu} sum_j G_j(t) t^{pj} W^j with mu = v_start + p*start.j.
	p := d.SlopeNum
	mu := d.StartV + p*d.StartJ
	fw := make(hwPoly, inf.n+1)
	for j := 0; j <= inf.n; j++ {
		shift := p*j - mu
		if hzIsZero(inf.F[j]) {
			continue
		}
		if shift >= 0 {
			fw[j] = hzShiftUp(inf.F[j], shift)
		} else {
			c, okS := hzShiftDownExact(inf.F[j], -shift)
			if !okS {
				return nil, "internal: Newton polygon rescaling is not integral"
			}
			fw[j] = c
		}
	}
	return &hessUPlace{q: t, phi: phi, fw: fw, rescale: p}, ""
}

// hessInfinityPlacesAll returns EVERY place over x = infinity in the model inf, with no BranchIdx
// resolution (Ferratica-atoj: the exact generator check of exactDivisorPlan needs the
// complete set even where no infinite place is named, and a set on which the target is constant
// needs no naming). It is hessResolveInfinity without the naming and without the even-degree
// quadratic decline (that decline is about NAMES only; the places themselves are the
// Newton-polygon places like any others). incomplete is set as there: a place of ramification
// index > 1 outside the radical Eisenstein case has no exact local machinery.
func hessInfinityPlacesAll(ext *AlgebraicExtension, inf *hessModel) (*hessPlaceSet, string) {
	t := hzVar()
	ps := &hessPlaceSet{q: t, named: map[int]int{}}
	if inf.radical {
		v := hzVal(inf.g, t)
		if v >= 1 && gcdInt(inf.n, v) == 1 {
			ps.places = []hessLocalPlace{&hessTPlace{q: t, n: inf.n, v: v}}
			return ps, ""
		}
	}
	details, whyDetails := infinitePlaceDetailsAtInfinityReason(ext)
	if whyDetails != "" {
		return nil, "the places over infinity are not computable: " + whyDetails
	}
	for _, d := range details {
		if d.Ramification != 1 {
			ps.incomplete = true
			ps.why = "a place over infinity has ramification index > 1 outside the Eisenstein case"
			continue
		}
		up, whyU := hessInfinityUPlace(inf, d)
		if up == nil {
			return nil, whyU
		}
		ps.places = append(ps.places, up)
	}
	return ps, ""
}

// ---------------------------------------------------------------------------------------
// Lattices
// ---------------------------------------------------------------------------------------

// hzLatticeBasisModulo returns the reduced Hermite form of the lattice M spanned by gens and d*e_1, ...,
// d*e_n over Q[z]: n rows, row c zero before column c, monic pivot p_c dividing d, and every entry right
// of a pivot of lower degree than the pivot of its column. That form is unique, so its coefficients are as
// large as the lattice needs and no larger.
//
// The generators are inserted one at a time into the form of d*I. A generator whose entry in column c is a
// multiple of p_c is reduced by row c; otherwise row c and the generator are replaced by
// (s*g + t*b, (p_c/h)*g - (g_c/h)*b), with h = s*g_c + t*p_c = gcd(g_c, p_c), a unimodular change. Since
// d*e_j lies in M throughout, entries of the generator may be taken modulo d as well.
//
// Elimination of all generators at once swelled: y^4 = (x+1)/x^3 has 90 generators of four columns modulo
// a power of degree 30, and the rational coefficients reached 30,000 bits before the plain Euclidean
// elimination finished. Most of the generators are Q-combinations that lie in the Q[z]-span of the
// earlier ones, and are found so by exact division.
func hzLatticeBasisModulo(gens [][]hzPoly, n int, d hzPoly) [][]hzPoly {
	dm := hzMonic(d)
	basis := make([][]hzPoly, n)
	for c := range basis {
		basis[c] = make([]hzPoly, n)
		basis[c][c] = dm
	}
	// reduce subtracts multiples of the rows from..n-1 to bring row's entries below their pivots.
	reduce := func(row []hzPoly, from int) {
		for c := from; c < n; c++ {
			quo, _, _ := hzDivMod(row[c], basis[c][c])
			if hzIsZero(quo) {
				continue
			}
			for k := c; k < n; k++ {
				row[k] = hzSub(row[k], hzMul(quo, basis[c][k]))
			}
		}
	}
	for _, g0 := range gens {
		g := make([]hzPoly, n)
		for c := 0; c < n && c < len(g0); c++ {
			g[c] = hzMod(hzTrim(g0[c]), dm)
		}
		for col := 0; col < n; col++ {
			if hzIsZero(g[col]) {
				continue
			}
			b := basis[col]
			if quo, rem, _ := hzDivMod(g[col], b[col]); hzIsZero(rem) {
				for c := col; c < n; c++ {
					g[c] = hzMod(hzSub(g[c], hzMul(quo, b[c])), dm)
				}
				continue
			}
			h, s, t := hzExtGCD(g[col], b[col])
			u, _, _ := hzDivMod(b[col], h)
			v, _, _ := hzDivMod(g[col], h)
			pivot := make([]hzPoly, n)
			rest := make([]hzPoly, n)
			for c := col; c < n; c++ {
				pivot[c] = hzAdd(hzMul(s, g[c]), hzMul(t, b[c]))
				rest[c] = hzMod(hzSub(hzMul(u, g[c]), hzMul(v, b[c])), dm)
			}
			reduce(pivot, col+1)
			basis[col] = pivot
			for r := 0; r < col; r++ {
				reduce(basis[r], col)
			}
			g = rest
		}
	}
	return basis
}

// hessConstrain intersects the lattice spanned by cols (cols[c][j] = coefficient of omega_j in
// the c-th basis vector) with the conditions conds, all modulo powers of the prime q, and
// returns a basis of the constrained lattice. The constrained set depends only on mu mod
// q^Rmax, is therefore the preimage of a k-subspace of (Q[z]/(q^Rmax))^n, and is spanned by that
// subspace's lifts together with q^Rmax e_c.
func hessConstrain(cols [][]hzPoly, conds []hessCond, q hzPoly) ([][]hzPoly, error) {
	if len(conds) == 0 {
		return cols, nil
	}
	n := len(cols)
	dq := hzDeg(q)
	Rmax := 0
	for _, c := range conds {
		if c.prec > Rmax {
			Rmax = c.prec
		}
	}
	L := Rmax * dq
	var rows [][]*big.Rat
	for _, cond := range conds {
		qp := hzPow(q, cond.prec)
		Lc := cond.prec * dq
		B := make([]hzPoly, n)
		for c := 0; c < n; c++ {
			var acc hzPoly
			for j, aj := range cond.a {
				if hzIsZero(aj) {
					continue
				}
				acc = hzAdd(acc, hzMul(cols[c][j], aj))
			}
			B[c] = hzMod(acc, qp)
		}
		block := make([][]*big.Rat, Lc)
		for b := range block {
			block[b] = make([]*big.Rat, n*L)
			for i := range block[b] {
				block[b][i] = new(big.Rat)
			}
		}
		for c := 0; c < n; c++ {
			for r := 0; r < L; r++ {
				v := hzMod(hzShiftUp(B[c], r), qp)
				for b := 0; b < Lc; b++ {
					block[b][c*L+r] = new(big.Rat).Set(hzCoef(v, b))
				}
			}
		}
		rows = append(rows, block...)
	}
	null := rationalNullspaceBasis(rows, n*L)
	var gens [][]hzPoly
	for _, vec := range null {
		g := make([]hzPoly, n)
		for c := 0; c < n; c++ {
			g[c] = hzTrim(hzPoly(vec[c*L : (c+1)*L]))
		}
		gens = append(gens, g)
	}
	basis := hzLatticeBasisModulo(gens, n, hzPow(q, Rmax))
	newCols := make([][]hzPoly, n)
	for r := 0; r < n; r++ {
		col := make([]hzPoly, len(cols[0]))
		for c := 0; c < n; c++ {
			if hzIsZero(basis[r][c]) {
				continue
			}
			for j := range col {
				col[j] = hzAdd(col[j], hzMul(basis[r][c], cols[c][j]))
			}
		}
		newCols[r] = col
	}
	return newCols, nil
}

// ---------------------------------------------------------------------------------------
// The driver
// ---------------------------------------------------------------------------------------

type hessFinGroup struct {
	q     hzPoly
	qPOF  *polynomial.PolyOverField
	named map[int]int
	key   string
}

// hessRiemannRochCompute is hessRiemannRochBasis plus a decline reason. (nil, reason, nil) is a
// decline; (nil, "", err) a failed self-check; (res, "", nil) success.
//
// It is memoized per (integral basis, canonical divisor): L(D) is a pure function of the function
// field, the maximal-order basis and D, and the callers ask for the same divisor several times
// (IsPrincipal, then FindGenerator or the generator search, the order ladder's rung 1, the two
// log-part assembly sites). A hit returns the very same hessResult, which callers only read; a
// decline is memoized too (it is deterministic); a failed self-check (an error) never is.
func hessRiemannRochCompute(D *Divisor, basis *IntegralBasis) (*hessResult, string, error) {
	if D == nil || basis == nil || basis.Extension == nil || basis.Extension.MinimalPoly == nil {
		return nil, "", fmt.Errorf("hessRiemannRochBasis: nil divisor or basis")
	}
	key, keyed := hessDivisorKey(D, basis.Extension.BaseVar)
	if keyed {
		if res, reason, hit := hessComputeMemo.get(basis, key); hit {
			return res, reason, nil
		}
	}
	res, reason, err := hessRiemannRochComputeUncached(D, basis)
	if err == nil && keyed && res.memoizable() {
		hessComputeMemo.put(basis, key, res, reason)
	}
	return res, reason, err
}

// hessMemoMaxCoeffs bounds the size (number of rational coefficients in the dense vectors) of a
// result the memo will retain. A result for a divisor of large degree (the Mazur ladder's upper
// rungs) is consumed once and is the biggest object in the process; retaining up to
// hessComputeMemoPerBasisCap of them would pin hundreds of megabytes for no reuse. Declines (res
// = nil) are always retained. This only limits caching, never a result.
const hessMemoMaxCoeffs = 1 << 16

// memoizable reports whether a result is small enough to retain.
func (r *hessResult) memoizable() bool {
	if r == nil {
		return true
	}
	total := 0
	for _, e := range r.denseVs {
		total += len(e.den)
		for _, p := range e.num {
			total += len(p)
		}
	}
	return total <= hessMemoMaxCoeffs
}

// hessDivisorKey is a canonical string of D: its places (finite ones by monic prime, branch and
// coefficient; infinite ones by branch and coefficient) in sorted order. keyed = false when a
// prime is not a rational-coefficient polynomial (such a divisor declines anyway).
func hessDivisorKey(D *Divisor, xVar string) (string, bool) {
	parts := make([]string, 0, len(D.Coeffs))
	for pl, c := range D.Coeffs {
		if c == 0 {
			continue
		}
		if pl.IsInfinite() {
			parts = append(parts, fmt.Sprintf("I:%d:%d", pl.BranchIdx, c))
			continue
		}
		if pl.Prime == nil || (pl.Prime.Var != "" && pl.Prime.Var != xVar) {
			return "", false
		}
		dense, ok := hessPOFToDense(pl.Prime)
		if !ok {
			return "", false
		}
		parts = append(parts, fmt.Sprintf("F:%s:%d:%d", hzString(hzMonic(dense)), pl.BranchIdx, c))
	}
	sort.Strings(parts)
	return fmt.Sprint(parts), true
}

type hessComputeMemoT struct {
	mu sync.Mutex
	m  map[*IntegralBasis]map[string]hessMemoEntry
}

type hessMemoEntry struct {
	res    *hessResult
	reason string
}

var hessComputeMemo = &hessComputeMemoT{m: map[*IntegralBasis]map[string]hessMemoEntry{}}

const hessComputeMemoPerBasisCap = 2048

func (c *hessComputeMemoT) get(b *IntegralBasis, key string) (*hessResult, string, bool) {
	c.mu.Lock()
	defer c.mu.Unlock()
	if e, ok := c.m[b][key]; ok {
		return e.res, e.reason, true
	}
	return nil, "", false
}

func (c *hessComputeMemoT) put(b *IntegralBasis, key string, res *hessResult, reason string) {
	c.mu.Lock()
	defer c.mu.Unlock()
	if len(c.m) >= hessZeroCacheCap {
		c.m = map[*IntegralBasis]map[string]hessMemoEntry{}
	}
	per := c.m[b]
	if per == nil {
		per = map[string]hessMemoEntry{}
		c.m[b] = per
	}
	if len(per) >= hessComputeMemoPerBasisCap {
		per = map[string]hessMemoEntry{}
		c.m[b] = per
	}
	per[key] = hessMemoEntry{res: res, reason: reason}
}

func hessRiemannRochComputeUncached(D *Divisor, basis *IntegralBasis) (*hessResult, string, error) {
	ext := basis.Extension
	xVar := ext.BaseVar
	n := ext.MinimalPoly.Degree()

	model, why := hessFiniteModel(ext)
	if model == nil {
		return nil, why, nil
	}

	// The finite maximal order. An empty basis is computed, exactly as riemannRochBasisGeneralExact does.
	if len(basis.Elements) == 0 {
		var err error
		basis, err = ComputeIntegralBasisGeneral(ext)
		if err != nil {
			return nil, fmt.Sprintf("integral basis unavailable: %v", err), nil
		}
	}
	if len(basis.Elements) != n {
		return nil, "the integral basis does not have n elements", nil
	}
	omega := make([]hessElem, n)
	for j, w := range basis.Elements {
		e, ok := hessElemFromAlg(w, xVar, n)
		if !ok {
			return nil, "an integral basis element has a coefficient outside Q(x)", nil
		}
		omega[j] = e
	}

	// --- Group D's places. ---
	fin, keys, infNamed, whyGroup := hessGroupPlaces(D, xVar)
	if whyGroup != "" {
		return nil, whyGroup, nil
	}

	// --- Finite lattice. ---
	cols := make([][]hzPoly, n)
	for c := 0; c < n; c++ {
		cols[c] = make([]hzPoly, n)
		cols[c][c] = hzInt(1)
	}
	A := hzInt(1)
	weighted := 0
	for _, key := range keys {
		g := fin[key]
		ps, why := hessResolveFinitePrime(ext, model, g.q, g.qPOF, g.named)
		if ps == nil {
			return nil, fmt.Sprintf("prime %s: %s", key, why), nil
		}
		cp := 0
		for pi, c := range ps.named {
			weighted += c * ps.places[pi].residueDegree()
			if c > 0 {
				if v := ceilDivInt(c, ps.places[pi].ramification()); v > cp {
					cp = v
				}
			}
		}
		if cp > 0 && ps.incomplete {
			return nil, fmt.Sprintf("prime %s: %s", key, ps.why), nil
		}
		A = hzMul(A, hzPow(g.q, cp))
		var conds []hessCond
		for pi, pl := range ps.places {
			m := pl.ramification()*cp - ps.named[pi]
			if m <= 0 {
				continue
			}
			cs, err := pl.conds(omega, m)
			if err != nil {
				return nil, "", fmt.Errorf("hessRiemannRochBasis: prime %s: %s: %w", key, pl.describe(), err)
			}
			conds = append(conds, cs...)
		}
		var err error
		cols, err = hessConstrain(cols, conds, g.q)
		if err != nil {
			return nil, "", fmt.Errorf("hessRiemannRochBasis: prime %s: %w", key, err)
		}
	}

	// --- Infinite lattice. ---
	infModel, mScale, whyInf := hessInfinityModel(ext)
	var infSet *hessPlaceSet
	cInf := 0
	var localInf []*AlgebraicFunction
	var omegaInfX []hessElem
	var colsInf [][]hzPoly
	{
		var errLoc error
		localInf, errLoc = hessLocalInfinityBasis(ext)
		if errLoc != nil || len(localInf) != n {
			return nil, fmt.Sprintf("local integral basis at infinity unavailable: %v", errLoc), nil
		}
		if infModel == nil {
			return nil, whyInf, nil
		}
		omegaInf := make([]hessElem, n)
		omegaInfX = make([]hessElem, n)
		for j, w := range localInf {
			e, ok := hessElemFromAlg(w, xVar, n)
			if !ok {
				return nil, "a local integral basis element at infinity has a coefficient outside Q(x)", nil
			}
			omegaInfX[j] = e
			omegaInf[j] = hessElemToInfinity(e, mScale)
		}
		var why string
		infSet, why = hessResolveInfinity(ext, infModel, infNamed)
		if infSet == nil {
			return nil, "infinity: " + why, nil
		}
		for pi, c := range infSet.named {
			weighted += c * infSet.places[pi].residueDegree()
			if c > 0 {
				if v := ceilDivInt(c, infSet.places[pi].ramification()); v > cInf {
					cInf = v
				}
			}
		}
		if cInf > 0 && infSet.incomplete {
			return nil, "infinity: " + infSet.why, nil
		}
		colsInf = make([][]hzPoly, n)
		for c := 0; c < n; c++ {
			colsInf[c] = make([]hzPoly, n)
			colsInf[c][c] = hzInt(1)
		}
		var conds []hessCond
		for pi, pl := range infSet.places {
			m := pl.ramification()*cInf - infSet.named[pi]
			if m <= 0 {
				continue
			}
			cs, err := pl.conds(omegaInf, m)
			if err != nil {
				return nil, "", fmt.Errorf("hessRiemannRochBasis: infinity: %s: %w", pl.describe(), err)
			}
			conds = append(conds, cs...)
		}
		var err error
		colsInf, err = hessConstrain(colsInf, conds, hzVar())
		if err != nil {
			return nil, "", fmt.Errorf("hessRiemannRochBasis: infinity: %w", err)
		}
	}

	// --- The two bases, DENSE. ---
	//
	// Everything up to the final output is exact dense arithmetic over Q[x]: the finite basis
	// vectors v'_c = (1/A) sum_l P_c,l omega_l and the infinite ones b_c = x^{cInf} sum_l U_c,l(1/x)
	// omega^inf_l as polynomial vectors in the power basis over one denominator each, the
	// coordinate matrix by Cramer's rule, and the reduction as column operations on both M0 and the
	// v's. The function-field objects (AlgebraicFunction, whose every Add normalizes a
	// RationalFunc by a multivariate GCD and swells with the coefficients of a large divisor) are
	// built ONCE, at the end, one rational function per power of y.
	Dw := hzInt(1)
	for _, e := range omega {
		Dw = hzLCM(Dw, e.den)
	}
	omegaScaled := make([][]hzPoly, n) // omega_l * Dw, as polynomial coordinates
	for l, e := range omega {
		quo, _, _ := hzDivMod(Dw, e.den)
		omegaScaled[l] = make([]hzPoly, n)
		for k := 0; k < n; k++ {
			if k < len(e.num) {
				omegaScaled[l][k] = hzMul(e.num[k], quo)
			}
		}
	}
	vElems := make([]hessElem, n)
	for c := 0; c < n; c++ {
		num := make([]hzPoly, n)
		nonzero := false
		for l := 0; l < n; l++ {
			if hzIsZero(cols[c][l]) {
				continue
			}
			for k := 0; k < n; k++ {
				num[k] = hzAdd(num[k], hzMul(cols[c][l], omegaScaled[l][k]))
			}
			nonzero = true
		}
		if !nonzero {
			return nil, "", fmt.Errorf("hessRiemannRochBasis: internal: zero finite basis vector")
		}
		vElems[c] = hessElemReduce(hessElem{num: num, den: hzMul(A, Dw)})
	}
	DwInf := hzInt(1)
	for _, e := range omegaInfX {
		DwInf = hzLCM(DwInf, e.den)
	}
	omegaInfScaled := make([][]hzPoly, n)
	for l, e := range omegaInfX {
		quo, _, _ := hzDivMod(DwInf, e.den)
		omegaInfScaled[l] = make([]hzPoly, n)
		for k := 0; k < n; k++ {
			if k < len(e.num) {
				omegaInfScaled[l][k] = hzMul(e.num[k], quo)
			}
		}
	}
	bElems := make([]hessElem, n)
	for c := 0; c < n; c++ {
		// x^{cInf} * U(1/x) = num(x)/x^K, with K depending on the entry: bring all to x^{Kmax}.
		type ent struct {
			num hzPoly
			K   int
		}
		ents := make([]ent, n)
		Kmax := 0
		for l := 0; l < n; l++ {
			if hzIsZero(colsInf[c][l]) {
				continue
			}
			nm, K := hessTPolyAsX(colsInf[c][l], cInf)
			ents[l] = ent{nm, K}
			if K > Kmax {
				Kmax = K
			}
		}
		num := make([]hzPoly, n)
		nonzero := false
		for l := 0; l < n; l++ {
			if hzIsZero(ents[l].num) {
				continue
			}
			coef := hzShiftUp(ents[l].num, Kmax-ents[l].K)
			for k := 0; k < n; k++ {
				num[k] = hzAdd(num[k], hzMul(coef, omegaInfScaled[l][k]))
			}
			nonzero = true
		}
		if !nonzero {
			return nil, "", fmt.Errorf("hessRiemannRochBasis: internal: zero infinite basis vector")
		}
		bElems[c] = hessElemReduce(hessElem{num: num, den: hzShiftUp(DwInf, Kmax)})
	}

	// --- M with (b_1..b_n) M = (v'_1..v'_n), then the reduction. ---
	M0, commonDen, err := hessCoordinateMatrix(bElems, vElems)
	if err != nil {
		return nil, "", fmt.Errorf("hessRiemannRochBasis: coordinates in the infinite basis failed: %w", err)
	}
	cols0 := make([][]hzPoly, n) // cols0[c][i] = entry i of column c of M0
	for c := 0; c < n; c++ {
		cols0[c] = make([]hzPoly, n)
		for i := 0; i < n; i++ {
			cols0[c][i] = M0[i][c]
		}
	}
	// The column operations combine the v's, so they must share one denominator.
	Dv := hzInt(1)
	for _, e := range vElems {
		Dv = hzLCM(Dv, e.den)
	}
	vCommon := make([]hessElem, n)
	for c, e := range vElems {
		quo, _, _ := hzDivMod(Dv, e.den)
		num := make([]hzPoly, len(e.num))
		for k := range e.num {
			num[k] = hzMul(e.num[k], quo)
		}
		vCommon[c] = hessElem{num: num, den: Dv}
	}
	redCols, redVs, err := hessReduceColumns(cols0, vCommon)
	if err != nil {
		return nil, "", err
	}
	degD := hzDeg(commonDen)

	// --- Output. ---
	type outCol struct {
		v hessElem
		d int
	}
	outs := make([]outCol, n)
	for c := 0; c < n; c++ {
		outs[c] = outCol{v: redVs[c], d: degD - hessColumnDegree(redCols[c])}
	}
	sort.SliceStable(outs, func(i, j int) bool { return outs[i].d > outs[j].d })
	res := &hessResult{weightedDeg: weighted, ext: ext}
	sumD := 0
	for _, o := range outs {
		// No common-factor reduction here: it is a dense polynomial GCD over rationals that swells
		// with the size of the vectors (it dominated the cost on a divisor of large degree), the
		// self-checks read the unreduced form, and hessAlgFromElem normalizes each coefficient it
		// builds anyway.
		res.denseVs = append(res.denseVs, o.v)
		res.ds = append(res.ds, o.d)
		sumD += o.d
		for s := 0; s <= o.d; s++ {
			shifted := make([]hzPoly, len(o.v.num))
			for k := range shifted {
				shifted[k] = hzShiftUp(o.v.num[k], s)
			}
			e := hessElem{num: shifted, den: o.v.den}
			res.denseSpace = append(res.denseSpace, e)
			res.space = append(res.space, hessAlgFromElem(e, ext))
		}
	}

	// --- Self-checks. ---
	//
	// Hess Cor 5.5: sum d_i = deg D + (1 - g) - n. The genus is read off the normal form of
	// D = 0, which imposes no local condition at all (only the two maximal orders), and then
	// every other divisor must satisfy the same identity: a local condition that is too weak or
	// too strong at any place breaks it. When the genus is also known independently (an
	// absolutely irreducible simple radical, by Riemann-Hurwitz) it must agree with the D = 0
	// value, which in addition certifies the two maximal-order bases.
	sumD0, cached := hessZeroSumCache.get(basis)
	if !cached {
		// A basis rebuilt for the same model (the pipeline re-creates extensions) presents the same
		// maximal orders: look it up by its printed model and elements before recomputing.
		sig := hessBasisSignature(basis)
		sumD0, cached = hessZeroSumBySig.get(sig)
		if !cached {
			var err error
			sumD0, err = hessZeroDivisorInvariantSum(omega, omegaInfX)
			if err != nil {
				return nil, "", err
			}
			hessZeroSumBySig.put(sig, sumD0)
		}
		hessZeroSumCache.put(basis, sumD0)
	}
	g0 := 1 - n - sumD0
	if g0 < 0 {
		return nil, "", fmt.Errorf("hessRiemannRochBasis: self-check failed: the D = 0 normal form gives genus %d < 0 (sum d_i = %d): the maximal-order bases are inconsistent", g0, sumD0)
	}
	res.genus = g0
	if g, known := hessKnownGenus(ext, model); known {
		if g != g0 {
			return nil, "", fmt.Errorf("hessRiemannRochBasis: self-check failed: genus %d from D = 0 against %d from Riemann-Hurwitz: the maximal-order bases are inconsistent", g0, g)
		}
		res.genusIndependent = true
	}
	if want := weighted + (1 - g0) - n; sumD != want {
		return nil, "", fmt.Errorf("hessRiemannRochBasis: self-check failed: Cor 5.5 sum d_i = %d, deg D + (1-g) - n = %d (deg D = %d, g = %d, d = %v)", sumD, want, weighted, g0, res.ds)
	}
	if err := hessVerifyOutput(res, ext, model, mScale, A, basis, fin, infSet, cInf); err != nil {
		return nil, "", err
	}
	return res, "", nil
}

// hessTPolyAsX returns x^c * P(1/x) for a polynomial P in t = 1/x as num(x) / x^K, with K >= 0
// chosen so that num is a polynomial: x^c * sum_e p_e x^{-e} = (sum_e p_e x^{c-e+K}) / x^K.
func hessTPolyAsX(P hzPoly, c int) (hzPoly, int) {
	P = hzTrim(P)
	K := 0
	if d := len(P) - 1; d-c > 0 {
		K = d - c
	}
	num := make(hzPoly, c+K+1)
	for i := range num {
		num[i] = new(big.Rat)
	}
	for e, pe := range P {
		num[c-e+K].Add(num[c-e+K], pe)
	}
	return hzTrim(num), K
}

// hessGroupPlaces groups D's places: the finite ones by monic prime (merging Place keys whose Prime
// pointers differ but whose primes are equal up to a scalar), the infinite ones by BranchIdx.
// reason != "" is a decline.
func hessGroupPlaces(D *Divisor, xVar string) (fin map[string]*hessFinGroup, keys []string, infNamed map[int]int, reason string) {
	fin = map[string]*hessFinGroup{}
	infNamed = map[int]int{}
	for pl, c := range D.Coeffs {
		if c == 0 {
			continue
		}
		if pl.IsInfinite() {
			if pl.BranchIdx < 0 {
				return nil, nil, nil, "negative BranchIdx"
			}
			infNamed[pl.BranchIdx] += c
			continue
		}
		if !pl.IsFinite() || pl.Prime == nil || pl.Prime.Degree() < 1 {
			return nil, nil, nil, "a finite place without a prime of positive degree"
		}
		if pl.Prime.Var != "" && pl.Prime.Var != xVar {
			return nil, nil, nil, "a prime in a variable other than the base variable"
		}
		dense, ok := hessPOFToDense(pl.Prime)
		if !ok {
			return nil, nil, nil, "a prime with a coefficient outside Q"
		}
		q := hzMonic(dense)
		key := hzString(q)
		g := fin[key]
		if g == nil {
			qPOF := makeMonic(pl.Prime)
			irr, cert := hessPrimeIrreducibility(qPOF)
			if !cert {
				return nil, nil, nil, factorizationNotCertifiedReason + " (the irreducibility of a Place.Prime)"
			}
			if !irr {
				return nil, nil, nil, "a Place.Prime that is not irreducible over Q"
			}
			g = &hessFinGroup{q: q, qPOF: qPOF, named: map[int]int{}, key: key}
			fin[key] = g
		}
		if pl.BranchIdx < 0 {
			return nil, nil, nil, "negative BranchIdx"
		}
		g.named[pl.BranchIdx] += c
	}
	keys = make([]string, 0, len(fin))
	for k := range fin {
		keys = append(keys, k)
	}
	sort.Strings(keys)
	return fin, keys, infNamed, ""
}

// hessWeightedDegree returns deg_Q D = sum_P D_P [k(P):Q], [k(P):Q] = f(P|p) * deg p, WITHOUT any
// lattice work: only the place resolution (the residue factorization of each support prime and the
// Newton polygon at infinity). ok = false when a named place cannot be resolved exactly (the same
// declines as hessRiemannRochBasis, which would then decline too). It is the degree Riemann-Roch
// and "a principal divisor has degree 0" are about; D.Degree() is the raw coefficient sum and
// undercounts a place of residue degree > 1.
func hessWeightedDegree(D *Divisor, basis *IntegralBasis) (int, bool) {
	if D == nil || basis == nil || basis.Extension == nil || basis.Extension.MinimalPoly == nil {
		return 0, false
	}
	ext := basis.Extension
	model, _ := hessFiniteModel(ext)
	if model == nil {
		return 0, false
	}
	fin, keys, infNamed, why := hessGroupPlaces(D, ext.BaseVar)
	if why != "" {
		return 0, false
	}
	weighted := 0
	for _, key := range keys {
		g := fin[key]
		ps, why := hessResolveFinitePrime(ext, model, g.q, g.qPOF, g.named)
		if ps == nil || why != "" {
			return 0, false
		}
		for pi, c := range ps.named {
			weighted += c * ps.places[pi].residueDegree()
		}
	}
	if len(infNamed) > 0 {
		infModel, _, whyInf := hessInfinityModel(ext)
		if infModel == nil || whyInf != "" {
			return 0, false
		}
		infSet, why := hessResolveInfinity(ext, infModel, infNamed)
		if infSet == nil || why != "" {
			return 0, false
		}
		for pi, c := range infSet.named {
			weighted += c * infSet.places[pi].residueDegree()
		}
	}
	return weighted, true
}

// certifiedDivisorDegree returns deg D = sum_P D_P deg P with EVERY deg P CERTIFIED, or
// ok = false (Ferratica-atoj). It is the only degree a "degree != 0 => not principal"
// verdict (Stichtenoth Thm 1.4.11, p.19: every principal divisor has degree 0) or a genus-0
// "degree 0 => principal" verdict may read; D.Degree(), the raw coefficient sum, undercounts a
// place of residue degree > 1 and is a certified degree only when every place has degree 1.
//
// deg P = f(P|p) deg p (Hess, JSC 33 (2002), Appendix p.443: deg P = deg N(p)), with f(P|p)
// certified by Kummer's theorem (Stichtenoth Thm 3.3.7, p.86) through a factorization certified
// complete: under hypothesis (*), every residue factor of multiplicity one, the places over p are
// exactly the irreducible factors gamma_i of the reduced minimal polynomial and
// f(P_i|p) = deg gamma_i. Two routes, in order:
//
//  1. hessWeightedDegree: the Hess place resolution names every place of D exactly (certified
//     residue factors, the Eisenstein place of a radical, certified Newton-polygon places at
//     infinity);
//  2. place by place (certifiedPlaceDegree), for a place Hess cannot NAME but whose degree is
//     certain anyway: every place over its prime has the same certified degree, so whichever
//     place the BranchIdx denotes in the repo's convention has that degree.
func certifiedDivisorDegree(D *Divisor, basis *IntegralBasis) (int, bool) {
	if wd, ok := hessWeightedDegree(D, basis); ok {
		return wd, true
	}
	if D == nil || basis == nil || basis.Extension == nil || basis.Extension.MinimalPoly == nil {
		return 0, false
	}
	total := 0
	for pl, c := range D.Coeffs {
		if c == 0 {
			continue
		}
		deg, ok := certifiedPlaceDegree(basis, pl)
		if !ok {
			return 0, false
		}
		total += c * deg
	}
	return total, true
}

// certifiedPlaceDegree returns deg P for one place, certified (see certifiedDivisorDegree), or
// ok = false. Beyond the Hess resolution of the single place it accepts:
//
//   - a finite place over an irreducible (certified) prime p whose COMPLETE place set is known
//     (hessResolveFinitePrime without names and not incomplete: Kummer's case (*) with a
//     certified factorization, or the single Eisenstein place of a radical) when all places over
//     p have the same degree and BranchIdx is below their number;
//   - a place at infinity when the certified Newton-polygon decomposition at infinity
//     (infinitePlaceDetailsAtInfinityReason: every characteristic polynomial squarefree and
//     certified factored, sum e f = n) has places of one common residue degree and BranchIdx is
//     below their number (this covers the infinite places of an even-degree quadratic, for which
//     Hess has no BranchIdx convention but whose places all have the same degree);
//   - (Ferratica-atoj) the single place over a prime p at which the monic model
//     F = Y^n + a_{n-1} Y^{n-1} + ... + a_0 over Q[x] is EISENSTEIN in the generalized sense of
//     Stichtenoth Prop 3.1.15 (1) (p.76): v_p(a_i) >= v_p(a_0) > 0 for 1 <= i < n and
//     gcd(n, v_p(a_0)) = 1. Then p has a unique extension P, e(P|p) = n and f(P|p) = 1, so
//     deg P = deg p, and BranchIdx 0 is the only name. This is the non-radical companion of the
//     radical Eisenstein place hessResolveFinitePrime already resolves (y^3 + x y + x = 0 over x);
//   - (Ferratica-atoj) a place over a LINEAR prime x - a when the Newton polygon of the
//     monic model at x = a CERTIFIES that every place over x - a is rational
//     (finiteLinearRationalPlaces: every residual polynomial squarefree and split into distinct
//     linear factors over Q by a certified factorization, so each root is a rational place with
//     e = q and sum e f = n makes them all the places, Stichtenoth Thm 3.1.11, p.74), the Puiseux
//     collection is complete and FAITHFUL (puiseuxEnumerationFaithful: each branch is exactly one
//     of those places) and BranchIdx is below its size. This certifies the rational places of a
//     singular point the Hess resolution declines (y^2 = x^4 + x^2 over x: two places
//     y = +-x(1 + ...), the residue y^2 being a double factor). Round 4 (blocker B1): this route
//     used to accept a complete Puiseux COUNT alone, claiming the enumerated branches were distinct
//     places. They are not: a repeated edge root is listed once per occurrence and an edge whose
//     lower end lies at y-exponent j > 0 adds j spurious roots c = 0 (finite_places_newton.go), so
//     (y - x)^2 = x^4 (2 + x), whose single place over x has degree 2, was certified degree 1 and
//     IsPrincipal(div(x)) became a decided false.
//
// Everything else -- a residue factor of multiplicity > 1 (Kummer's theorem then gives only
// f >= deg gamma) outside the two cases above, places over p of different degrees named by an
// index Hess cannot resolve, an uncertified factorization -- is ok = false.
func certifiedPlaceDegree(basis *IntegralBasis, pl Place) (int, bool) {
	if basis == nil || basis.Extension == nil || basis.Extension.MinimalPoly == nil ||
		basis.Extension.MinimalPoly.Degree() < 2 || pl.BranchIdx < 0 {
		return 0, false
	}
	ext := basis.Extension
	single := NewDivisor(ext)
	single.AddPlace(pl, 1)
	if d, ok := hessWeightedDegree(single, basis); ok {
		return d, true
	}
	commonDegree := func(degs []int) (int, bool) {
		if len(degs) == 0 || pl.BranchIdx >= len(degs) {
			return 0, false
		}
		for _, d := range degs {
			if d != degs[0] {
				return 0, false
			}
		}
		return degs[0], degs[0] >= 1
	}
	if pl.IsInfinite() {
		details, why := infinitePlaceDetailsAtInfinityReason(ext)
		if why != "" {
			return 0, false
		}
		degs := make([]int, len(details))
		for i, d := range details {
			degs[i] = d.ResidueDegree
		}
		return commonDegree(degs)
	}
	if !pl.IsFinite() || pl.Prime == nil || pl.Prime.Degree() < 1 ||
		(pl.Prime.Var != "" && pl.Prime.Var != ext.BaseVar) {
		return 0, false
	}
	model, _ := hessFiniteModel(ext) // monic over Q[x]: the integrality Kummer's theorem needs
	if model == nil {
		return 0, false
	}
	dense, ok := hessPOFToDense(pl.Prime)
	if !ok {
		return 0, false
	}
	q := hzMonic(dense)
	qPOF := makeMonic(pl.Prime)
	if irr, cert := hessPrimeIrreducibility(qPOF); !irr || !cert {
		return 0, false
	}
	if hessModelEisensteinAt(model, q) {
		// A single place, totally ramified with f = 1 (Prop 3.1.15): only BranchIdx 0 names it.
		if pl.BranchIdx == 0 {
			return hzDeg(q), true
		}
		return 0, false
	}
	if ps, why := hessResolveFinitePrime(ext, model, q, qPOF, nil); ps != nil && why == "" && !ps.incomplete {
		degs := make([]int, len(ps.places))
		for i, P := range ps.places {
			degs[i] = P.residueDegree()
		}
		if d, okC := commonDegree(degs); okC {
			return d, true
		}
	}
	if hzDeg(q) == 1 {
		// Round 4 (blocker B1): a complete Puiseux COUNT is not a certificate -- the enumeration
		// repeats a repeated edge root and adds spurious roots c = 0 (finite_places_newton.go). The
		// Newton polygon of the monic model must certify that every place over x - a is rational,
		// and the enumeration must list each of those places exactly once.
		a := new(big.Rat).Neg(hzCoef(q, 0))
		if places, err := hessPuiseuxPlaces(ext, a); err == nil && places != nil && places.IsComplete() &&
			pl.BranchIdx >= 0 && pl.BranchIdx < len(places.Places) {
			// A complete collection is now CERTIFIED by the Newton polygon of F(x + a, y) itself:
			// each place is one (segment, irreducible residual factor) with f = the factor's
			// degree, and the list holds each certified place once (Ferratica-0y53q.7).
			if pp := places.Places[pl.BranchIdx]; pp != nil && pp.newton != nil {
				return pp.residueDegreeOrOne(), true
			}
			if rational, why := finiteLinearRationalPlaces(model, a); why == "" && puiseuxEnumerationFaithful(places, rational) {
				return 1, true
			}
		}
	}
	return 0, false
}

// hessModelEisensteinAt reports whether the monic model sum_j F[j] Y^j satisfies condition (1) of
// Stichtenoth Prop 3.1.15 (p.76) at the irreducible prime q: v_q(F[n]) = 0 (F is monic),
// v_q(F[i]) >= v_q(F[0]) > 0 for 1 <= i < n, and gcd(n, v_q(F[0])) = 1. The prime then has a
// unique extension, totally ramified with relative degree 1.
func hessModelEisensteinAt(model *hessModel, q hzPoly) bool {
	if model == nil || model.n < 2 || len(model.F) != model.n+1 || hzDeg(q) < 1 || hzIsZero(model.F[0]) {
		return false
	}
	if hzDeg(model.F[model.n]) != 0 {
		return false
	}
	v0 := hzVal(model.F[0], q)
	if v0 < 1 || gcdInt(model.n, v0) != 1 {
		return false
	}
	for i := 1; i < model.n; i++ {
		if hzIsZero(model.F[i]) {
			continue
		}
		if hzVal(model.F[i], q) < v0 {
			return false
		}
	}
	return true
}

// hessCertifiedGenus0 reports whether the function field of ext is CERTIFIED to have genus 0 over
// the exact constant field Q. Memoized per extension (it factors the radicand).
//
// The certificate is Stichtenoth, Algebraic Function Fields and Codes, 2nd ed. (GTM 254;
// pdf/Stichtenoth_...pdf, PDF page = printed + 11 in Ch.3), for a simple radical y^n = u(x),
// u in Q[x] nonconstant:
//
//   - Corollary 3.7.4 (p.123), over K = Q(zeta_n), which contains a primitive n-th root of unity:
//     if some place Q of K(x) has gcd(v_Q(u), n) = 1, then K is the FULL constant field of
//     K(x, y), the extension is cyclic of degree n, and
//     g = 1 + n(0 - 1) + 1/2 sum_P (n - r_P) deg P,  r_P = gcd(n, v_P(u)).
//     The places of K(x) with r_P < n are the roots of u and infinity; an irreducible factor of u
//     over Q of multiplicity v and degree d splits over K into factors of total degree d, each of
//     multiplicity v, so the sum is the Riemann-Hurwitz sum of hessKnownGenus. The hypothesis is a
//     root of u of multiplicity prime to n, or gcd(deg u, n) = 1 (v_inf(u) = -deg u)
//     (hessGenusEntry.coprimePlace).
//   - Q itself is then the full constant field of Q(x, y): a constant field k0 of Q(x, y) lies in
//     K, and k0 != Q would give [K(x, y) : K(x)] <= [Q(x, y) : k0(x)] < n.
//   - Theorem 3.6.3 (p.114): the constant field extension Q(x, y) K / Q(x, y) preserves the genus,
//     degrees and L(A), so the genus over Q is the genus computed over K.
//
// With g = 0 and constant field Q, Riemann-Roch (Thm 1.5.15, p.30) gives l(A) >= deg A + 1 = 1
// for every divisor A of degree 0, so A ~ an effective divisor of degree 0, i.e. A is principal
// (Cor 1.4.12 (c), p.19): Pic^0 is trivial and "principal iff degree 0" -- with the degree that
// Thm 1.4.11 is about, sum D_P deg P (certifiedDivisorDegree), not the raw coefficient sum.
func hessCertifiedGenus0(ext *AlgebraicExtension) bool {
	if ext == nil || ext.MinimalPoly == nil {
		return false
	}
	hessGenus0Cache.mu.Lock()
	v, hit := hessGenus0Cache.m[ext]
	hessGenus0Cache.mu.Unlock()
	if hit {
		return v
	}
	res := false
	if model, _ := hessFiniteModel(ext); model != nil {
		if e := hessKnownGenusEntry(ext, model); e.known && e.coprimePlace && e.g == 0 {
			res = true
		}
	}
	hessGenus0Cache.mu.Lock()
	if len(hessGenus0Cache.m) >= hessZeroCacheCap {
		hessGenus0Cache.m = map[*AlgebraicExtension]bool{}
	}
	hessGenus0Cache.m[ext] = res
	hessGenus0Cache.mu.Unlock()
	return res
}

var hessGenus0Cache = struct {
	mu sync.Mutex
	m  map[*AlgebraicExtension]bool
}{m: map[*AlgebraicExtension]bool{}}

// hessKnownGenus returns the genus when it is known independently of the Hess computation: a
// simple radical y^n = f, f a nonconstant polynomial over Q, absolutely irreducible
// (gcd(n, all multiplicities of f) = 1, so the exact constant field is Q), where Riemann-Hurwitz
// gives 2g - 2 = -2n + sum_{roots a of f} (n - gcd(n, v_a)) + (n - gcd(n, deg f)).
func hessKnownGenus(ext *AlgebraicExtension, model *hessModel) (int, bool) {
	e := hessKnownGenusEntry(ext, model)
	return e.g, e.known
}

// hessKnownGenusEntry is hessKnownGenus with the Cor 3.7.4 hypothesis (coprimePlace); memoized.
func hessKnownGenusEntry(ext *AlgebraicExtension, model *hessModel) hessGenusEntry {
	if !model.radical || hzDeg(model.g) < 1 {
		return hessGenusEntry{}
	}
	// A pure function of the printed model (it factors the radicand): memoized.
	key := hessExtSignature(ext)
	hessGenusMemo.mu.Lock()
	e, hit := hessGenusMemo.m[key]
	hessGenusMemo.mu.Unlock()
	if hit {
		return e
	}
	e = hessKnownGenusUncached(ext, model)
	hessGenusMemo.mu.Lock()
	if len(hessGenusMemo.m) >= 8*hessZeroCacheCap {
		hessGenusMemo.m = map[string]hessGenusEntry{}
	}
	hessGenusMemo.m[key] = e
	hessGenusMemo.mu.Unlock()
	return e
}

type hessGenusEntry struct {
	g     int
	known bool
	// coprimePlace: some place Q of Q(x) has gcd(v_Q(u), n) = 1 for the radicand u -- a root of
	// multiplicity prime to n, or infinity with gcd(deg u, n) = 1. It is the hypothesis of
	// Stichtenoth Cor 3.7.4 (see hessCertifiedGenus0); known alone rests on gcd(n, all v) = 1.
	coprimePlace bool
}

var hessGenusMemo = struct {
	mu sync.Mutex
	m  map[string]hessGenusEntry
}{m: map[string]hessGenusEntry{}}

func hessKnownGenusUncached(ext *AlgebraicExtension, model *hessModel) hessGenusEntry {
	gPOF := polynomial.NewPolyOverFieldZero()
	for i, c := range hzTrim(model.g) {
		if c.Sign() != 0 {
			gPOF = gPOF.Add(polynomial.NewPolyOverFieldMonomial(ext.BaseVar, polynomial.NewRationalConst(c), i))
		}
	}
	// The PLAIN factorization is sound here, unlike for places (Ferratica-peu9): the
	// formula reads only the degree and the multiplicity of each factor, and is additive over the
	// factors of one squarefree layer -- an under-factored layer of multiplicity v and total degree
	// D contributes D * (n - gcd(n, v)), exactly the sum over its true factors, and gcd(n, all v)
	// is unchanged. FactorUnivariateQ factors each squarefree layer separately, so the
	// multiplicities are exact.
	// The same holds for the Cor 3.7.4 hypothesis (coprimePlace): it reads multiplicities only.
	factors, err := polynomial.FactorUnivariateQ(gPOF)
	if err != nil {
		return hessGenusEntry{}
	}
	mult := map[string]int{}
	degOf := map[string]int{}
	for _, fac := range factors {
		if fac == nil || fac.Degree() < 1 {
			continue
		}
		dense, ok := hessPOFToDense(fac)
		if !ok {
			return hessGenusEntry{}
		}
		key := hzString(hzMonic(dense))
		mult[key]++
		degOf[key] = hzDeg(dense)
	}
	n := model.n
	total := 0
	gAll := n
	coprime := gcdInt(n, hzDeg(model.g)) == 1 // the place at infinity: v_inf(u) = -deg u
	for key, v := range mult {
		gAll = gcdInt(gAll, v)
		total += degOf[key] * (n - gcdInt(n, v))
		if gcdInt(n, v) == 1 {
			coprime = true
		}
	}
	if gAll != 1 {
		return hessGenusEntry{} // reducible over the algebraic closure: the constant field is larger than Q
	}
	total += n - gcdInt(n, hzDeg(model.g))
	twoGm2 := -2*n + total
	if twoGm2%2 != 0 {
		return hessGenusEntry{}
	}
	return hessGenusEntry{g: twoGm2/2 + 1, known: true, coprimePlace: coprime}
}

// hessVerifyOutput re-checks the finished space against the divisor with the local machinery,
// the integrality of A*v_i, and the norm inequality.
func hessVerifyOutput(
	res *hessResult,
	ext *AlgebraicExtension,
	model *hessModel,
	mScale int,
	A hzPoly,
	basis *IntegralBasis,
	fin map[string]*hessFinGroup,
	infSet *hessPlaceSet,
	cInf int,
) error {
	xVar := ext.BaseVar
	n := model.n

	// A*v_i integral over k[x]: the finite lattice is contained in (1/A) o^S. Tested in exact dense
	// arithmetic: the coordinates of A*v_i in the integral basis must be polynomials.
	omegaElems := make([]hessElem, n)
	for j, w := range basis.Elements {
		e, ok := hessElemFromAlg(w, xVar, n)
		if !ok {
			return fmt.Errorf("hessRiemannRochBasis: self-check: integral basis element %d has a coefficient outside Q(x)", j)
		}
		omegaElems[j] = e
	}
	for i := range res.denseVs {
		ev := hessElem{num: append([]hzPoly(nil), res.denseVs[i].num...), den: res.denseVs[i].den}
		for k := range ev.num {
			ev.num[k] = hzMul(ev.num[k], A)
		}
		M0, d, err := hessCoordinateMatrix(omegaElems, []hessElem{ev})
		if err != nil {
			return fmt.Errorf("hessRiemannRochBasis: self-check: coordinates of A*v_%d in the integral basis: %w", i, err)
		}
		for r := 0; r < n; r++ {
			if _, rem, _ := hzDivMod(M0[r][0], d); len(rem) != 0 {
				return fmt.Errorf("hessRiemannRochBasis: self-check failed: A*v_%d is not integral over k[x]", i)
			}
		}
	}

	keys := make([]string, 0, len(fin))
	for k := range fin {
		keys = append(keys, k)
	}
	sort.Strings(keys)

	// Re-resolve the places freshly (independent objects, no shared Hensel caches) and test every
	// element of the space.
	fresh := make(map[string]*hessPlaceSet, len(keys))
	for _, key := range keys {
		g := fin[key]
		ps, why := hessResolveFinitePrime(ext, model, g.q, g.qPOF, g.named)
		if ps == nil {
			return fmt.Errorf("hessRiemannRochBasis: self-check: re-resolution of prime %s failed: %s", key, why)
		}
		fresh[key] = ps
		cp := 0
		for pi, c := range ps.named {
			if c > 0 {
				if v := ceilDivInt(c, ps.places[pi].ramification()); v > cp {
					cp = v
				}
			}
		}
		for si, e := range res.denseSpace {
			for pi, pl := range ps.places {
				d := ps.named[pi]
				if d == 0 && cp == 0 {
					continue
				}
				okv, err := pl.valuationAtLeast(e, -d)
				if err != nil {
					return fmt.Errorf("hessRiemannRochBasis: self-check: valuation test at %s failed: %w", pl.describe(), err)
				}
				if !okv {
					return fmt.Errorf("hessRiemannRochBasis: self-check failed: space element %d violates v_P >= %d at %s", si, -d, pl.describe())
				}
			}
		}
	}
	if infSet != nil && len(infSet.named) > 0 {
		for si, e := range res.denseSpace {
			ei := hessElemToInfinity(e, mScale)
			for pi, pl := range infSet.places {
				d := infSet.named[pi]
				if d == 0 && cInf == 0 {
					continue
				}
				okv, err := pl.valuationAtLeast(ei, -d)
				if err != nil {
					return fmt.Errorf("hessRiemannRochBasis: self-check: valuation test at infinity (%s) failed: %w", pl.describe(), err)
				}
				if !okv {
					return fmt.Errorf("hessRiemannRochBasis: self-check failed: space element %d violates v_P >= %d at infinity (%s)", si, -d, pl.describe())
				}
			}
		}
	}

	// Norm inequalities, from the exact norm det(multiplication by u) over Q[x]. v_i lies in
	// (D^S)^{-1}, so v_p(N(v_i)) >= -sum_{P|p} f(P|p) D_P at every prime p of the support;
	// x^{d_i} v_i = b_i lies in (D_S)^{-1}, so v_inf(N(x^{d_i} v_i)) >= -sum_{P|inf} f_P D_P
	// (d_i may be negative; x^{d_i} is then a division).
	for i := range res.denseVs {
		e := res.denseVs[i]
		det := hessNormNumerator(e.num, model.F)
		if hzIsZero(det) {
			return fmt.Errorf("hessRiemannRochBasis: self-check: N(v_%d) = 0", i)
		}
		for _, key := range keys {
			g := fin[key]
			ps := fresh[key]
			// v_p(N(h)) = sum_{P|p} f(P|p) v_P(h) with f(P|p) the degree of the residue field of
			// P over K_p = k[x]/(p), i.e. the absolute residue degree divided by deg p.
			bound := 0
			for pi, c := range ps.named {
				bound -= c * ps.places[pi].residueDegree() / hzDeg(g.q)
			}
			val := hzVal(det, g.q) - n*hzVal(e.den, g.q)
			if val < bound {
				return fmt.Errorf("hessRiemannRochBasis: self-check failed: v_%s(N(v_%d)) = %d < %d", key, i, val, bound)
			}
		}
		if infSet != nil && len(infSet.named) > 0 {
			// h = x^{d_i} v_i: v_inf(N(h)) = n*deg(den(h)) - deg(det N(h) numerator).
			degNum := hzDeg(det)
			degDen := hzDeg(e.den)
			if d := res.ds[i]; d >= 0 {
				degNum += n * d
			} else {
				degDen += -d
			}
			val := n*degDen - degNum
			bound := 0
			for pi, c := range infSet.named {
				bound -= c * infSet.places[pi].residueDegree()
			}
			if val < bound {
				return fmt.Errorf("hessRiemannRochBasis: self-check failed: v_inf(N(x^{d_%d} v_%d)) = %d < %d", i, i, val, bound)
			}
		}
	}
	return nil
}

// hessZeroSumCache memoizes sum d_i for D = 0 per integral basis. The normal form of D = 0 depends
// only on the two maximal orders, not on D, and costs about as much as a whole computation with
// no local conditions, so a caller that asks about many divisors on one curve pays for it once.
// An IntegralBasis is treated as immutable once built, as everywhere in this package.
var hessZeroSumCache = &hessZeroCacheT{m: map[*IntegralBasis]int{}}

const hessZeroCacheCap = 256

type hessZeroCacheT struct {
	mu sync.Mutex
	m  map[*IntegralBasis]int
}

func (c *hessZeroCacheT) get(b *IntegralBasis) (int, bool) {
	c.mu.Lock()
	defer c.mu.Unlock()
	v, ok := c.m[b]
	return v, ok
}

func (c *hessZeroCacheT) put(b *IntegralBasis, v int) {
	c.mu.Lock()
	defer c.mu.Unlock()
	if len(c.m) >= hessZeroCacheCap {
		c.m = map[*IntegralBasis]int{}
	}
	c.m[b] = v
}

// hessExtSignature is the printed model of an extension: equal for two extension objects that
// present the same function field (same defining polynomial and variable names).
func hessExtSignature(ext *AlgebraicExtension) string {
	return ext.MinimalPoly.String() + "|" + ext.BaseVar + "|" + ext.ExtVar
}

// hessBasisSignature is the printed model together with the printed basis elements.
func hessBasisSignature(b *IntegralBasis) string {
	sig := hessExtSignature(b.Extension)
	for _, e := range b.Elements {
		if e != nil && e.Rep != nil {
			sig += "|" + e.Rep.String()
		}
	}
	return sig
}

type hessSigCacheT struct {
	mu sync.Mutex
	m  map[string]int
}

func (c *hessSigCacheT) get(k string) (int, bool) {
	c.mu.Lock()
	defer c.mu.Unlock()
	v, ok := c.m[k]
	return v, ok
}

func (c *hessSigCacheT) put(k string, v int) {
	c.mu.Lock()
	defer c.mu.Unlock()
	if len(c.m) >= hessZeroCacheCap {
		c.m = map[string]int{}
	}
	c.m[k] = v
}

var hessZeroSumBySig = &hessSigCacheT{m: map[string]int{}}

// hessLocalInfinityBasis is localIntegralBasisAtInfinity memoized per extension: it depends on the
// defining polynomial only, and is the most expensive step of a computation on a cubic or higher
// curve. Only successes are cached.
var hessLocalInfCache = struct {
	mu    sync.Mutex
	m     map[*AlgebraicExtension][]*AlgebraicFunction
	bySig map[string][]*AlgebraicFunction
}{m: map[*AlgebraicExtension][]*AlgebraicFunction{}, bySig: map[string][]*AlgebraicFunction{}}

func hessLocalInfinityBasis(ext *AlgebraicExtension) ([]*AlgebraicFunction, error) {
	hessLocalInfCache.mu.Lock()
	b, ok := hessLocalInfCache.m[ext]
	hessLocalInfCache.mu.Unlock()
	if ok {
		return b, nil
	}
	// An extension object rebuilt for the same model (the pipeline does that) finds the basis by
	// its printed model. The cached functions are bound to the FIRST extension object; every use
	// here is a dense conversion (hessElemFromAlg) or arithmetic among the cached functions
	// themselves, never a mix with functions of the caller's extension, so that is harmless.
	sig := hessExtSignature(ext)
	hessLocalInfCache.mu.Lock()
	b, ok = hessLocalInfCache.bySig[sig]
	hessLocalInfCache.mu.Unlock()
	if !ok {
		var err error
		b, err = localIntegralBasisAtInfinity(ext)
		if err != nil {
			return nil, err
		}
	}
	hessLocalInfCache.mu.Lock()
	if len(hessLocalInfCache.m) >= hessZeroCacheCap {
		hessLocalInfCache.m = map[*AlgebraicExtension][]*AlgebraicFunction{}
	}
	if len(hessLocalInfCache.bySig) >= hessZeroCacheCap {
		hessLocalInfCache.bySig = map[string][]*AlgebraicFunction{}
	}
	hessLocalInfCache.m[ext] = b
	hessLocalInfCache.bySig[sig] = b
	hessLocalInfCache.mu.Unlock()
	return b, nil
}

// hessColumnDegree is the largest degree of an entry of the column (-1 for the zero column).
func hessColumnDegree(col []hzPoly) int {
	d := -1
	for _, p := range col {
		if hzDeg(p) > d {
			d = hzDeg(p)
		}
	}
	return d
}

// hessReduceColumns is Hess's reduction (Lemma 4.1 (i), Cor 4.3): column operations over Q[x]
// on the columns cols[c] (polynomial vectors; the common denominator d of M = M0/d does not
// affect the leading-coefficient test) until the leading-coefficient vectors of the columns are
// linearly independent. While they are dependent, sum_c lambda_c hc_c = 0, the column of largest
// degree among those with lambda_c != 0 is replaced by itself plus sum_{c != j0} (lambda_c /
// lambda_{j0}) x^{deg_{j0} - deg_c} * column_c, which strictly lowers its degree, so the sum of
// the column degrees decreases and (the lattice discriminant being a lower bound) the loop ends.
// When vs is non-nil the same operations are applied, in dense arithmetic, to the elements vs,
// which must share one denominator (the operation adds numerators).
func hessReduceColumns(cols [][]hzPoly, vs []hessElem) ([][]hzPoly, []hessElem, error) {
	n := len(cols)
	cur := make([][]hzPoly, n)
	for c := range cols {
		cur[c] = append([]hzPoly(nil), cols[c]...)
	}
	var curV []hessElem
	if vs != nil {
		curV = make([]hessElem, n)
		for c := range vs {
			curV[c] = hessElem{num: append([]hzPoly(nil), vs[c].num...), den: vs[c].den}
		}
	}
	for iter := 0; ; iter++ {
		if iter > 100000 {
			return nil, nil, fmt.Errorf("hessRiemannRochBasis: reduction did not terminate")
		}
		degs := make([]int, n)
		rows := make([][]*big.Rat, n) // rows[i][c] = coefficient of x^{deg_c} in entry i of column c
		for i := range rows {
			rows[i] = make([]*big.Rat, n)
		}
		for c := 0; c < n; c++ {
			degs[c] = hessColumnDegree(cur[c])
			if degs[c] < 0 {
				return nil, nil, fmt.Errorf("hessRiemannRochBasis: reduction produced a zero column")
			}
			for i := 0; i < n; i++ {
				rows[i][c] = new(big.Rat).Set(hzCoef(cur[c][i], degs[c]))
			}
		}
		null := rationalNullspaceBasis(rows, n)
		if len(null) == 0 {
			return cur, curV, nil
		}
		lam := null[0]
		j0 := -1
		for c := 0; c < n; c++ {
			if lam[c] == nil || lam[c].Sign() == 0 {
				continue
			}
			if j0 < 0 || degs[c] > degs[j0] {
				j0 = c
			}
		}
		if j0 < 0 {
			return nil, nil, fmt.Errorf("hessRiemannRochBasis: internal: zero dependency vector")
		}
		newCol := append([]hzPoly(nil), cur[j0]...)
		for c := 0; c < n; c++ {
			if c == j0 || lam[c] == nil || lam[c].Sign() == 0 {
				continue
			}
			coef := new(big.Rat).Quo(lam[c], lam[j0])
			mult := hzShiftUp(hzConst(coef), degs[j0]-degs[c])
			for i := 0; i < n; i++ {
				newCol[i] = hzAdd(newCol[i], hzMul(mult, cur[c][i]))
			}
			if curV != nil {
				nn := make([]hzPoly, len(curV[j0].num))
				for k := range nn {
					var other hzPoly
					if k < len(curV[c].num) {
						other = curV[c].num[k]
					}
					nn[k] = hzAdd(curV[j0].num[k], hzMul(mult, other))
				}
				curV[j0] = hessElem{num: nn, den: curV[j0].den}
			}
		}
		cur[j0] = newCol
	}
}

// hessElemReduce divides num and den by their common polynomial gcd (dense, exact).
func hessElemReduce(e hessElem) hessElem {
	g := hzTrim(e.den)
	for _, c := range e.num {
		if !hzIsZero(c) {
			g = hzGCD(g, c)
			if hzDeg(g) <= 0 {
				return e
			}
		}
	}
	if hzDeg(g) <= 0 {
		return e
	}
	num := make([]hzPoly, len(e.num))
	for k, c := range e.num {
		if hzIsZero(c) {
			continue
		}
		q, _, _ := hzDivMod(c, g)
		num[k] = q
	}
	den, _, _ := hzDivMod(e.den, g)
	return hessElem{num: num, den: den}
}

// hessAlgFromElem builds the function-field element sum_k num_k/den * y^k directly, one rational
// function per power of y (no polynomial-ring Add, which normalizes after every term).
func hessAlgFromElem(e hessElem, ext *AlgebraicExtension) *AlgebraicFunction {
	xVar := ext.BaseVar
	var head *polynomial.TermOverField
	var tail *polynomial.TermOverField
	constRF := polynomial.NewRationalZero()
	for k := len(e.num) - 1; k >= 0; k-- {
		if hzIsZero(e.num[k]) {
			continue
		}
		rf := hzToRF(e.num[k], e.den, xVar)
		if k == 0 {
			constRF = rf
			continue
		}
		t := &polynomial.TermOverField{Coeff: rf, Exp: k}
		if head == nil {
			head = t
		} else {
			tail.Next = t
		}
		tail = t
	}
	rep := &polynomial.PolyOverField{Var: ext.ExtVar, Head: head, Const: constRF}
	if head == nil && constRF.IsZero() {
		rep = polynomial.NewPolyOverFieldZero()
	}
	return NewAlgebraicFunction(rep, ext)
}

// hessZeroDivisorInvariantSum returns sum d_i for D = 0, from the two maximal orders alone: the
// finite basis omega (o^S) against the local basis omegaInf at infinity (o_S). By Cor 5.5 it is
// 1 - g - n, which is how the genus is read off.
func hessZeroDivisorInvariantSum(omega, omegaInf []hessElem) (int, error) {
	n := len(omega)
	M0, d, err := hessCoordinateMatrix(omegaInf, omega)
	if err != nil {
		return 0, fmt.Errorf("hessRiemannRochBasis: D = 0 normal form: %w", err)
	}
	cols := make([][]hzPoly, n)
	for c := 0; c < n; c++ {
		cols[c] = make([]hzPoly, n)
		for i := 0; i < n; i++ {
			cols[c][i] = M0[i][c]
		}
	}
	red, _, err := hessReduceColumns(cols, nil)
	if err != nil {
		return 0, err
	}
	sum := 0
	for c := 0; c < n; c++ {
		sum += hzDeg(d) - hessColumnDegree(red[c])
	}
	return sum, nil
}

// primeKnownToHaveSeveralPlaces reports whether the monic-able irreducible prime of K[x] is KNOWN
// to have two or more places above it in the function field of ext: at least two unramified
// residue factors, or a factor of multiplicity > 1 next to another place. false means one place or
// "not known" (a model outside hessResolveFinitePrime's reach), never a proof of a single place.
//
// A norm-based divisor (residueDivisorFromIdeal) names its place Place{prime, BranchIdx 0}; that
// is unambiguous only over a prime with a single place, and this is the check that says it is not.
func primeKnownToHaveSeveralPlaces(ext *AlgebraicExtension, prime *polynomial.PolyOverField) bool {
	if ext == nil || ext.MinimalPoly == nil || prime == nil || prime.Degree() < 1 {
		return false
	}
	dense, ok := hessPOFToDense(prime)
	if !ok {
		return false
	}
	q := hzMonic(dense)
	memoKey := hessExtSignature(ext) + "#" + hzString(q)
	hessSeveralPlacesMemo.mu.Lock()
	v, hit := hessSeveralPlacesMemo.m[memoKey]
	hessSeveralPlacesMemo.mu.Unlock()
	if hit {
		return v
	}
	several := false
	if model, _ := hessFiniteModel(ext); model != nil {
		qPOF := makeMonic(prime)
		if hessPrimeIrreducible(qPOF) {
			if ps, _ := hessResolveFinitePrime(ext, model, q, qPOF, nil); ps != nil {
				n := len(ps.places)
				if ps.incomplete {
					n++ // an unresolved lump is at least one more place
				}
				several = n >= 2
			}
		}
	}
	hessSeveralPlacesMemo.mu.Lock()
	if len(hessSeveralPlacesMemo.m) >= 4*hessZeroCacheCap {
		hessSeveralPlacesMemo.m = map[string]bool{}
	}
	hessSeveralPlacesMemo.m[memoKey] = several
	hessSeveralPlacesMemo.mu.Unlock()
	return several
}

var hessSeveralPlacesMemo = struct {
	mu sync.Mutex
	m  map[string]bool
}{m: map[string]bool{}}
