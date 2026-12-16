// riemann_roch_hess_certified_test.go
//
// Tests for the CERTIFIED place-defining factorizations (certified_factorization.go,
// Ferratica-peu9): the residue factors over a linear prime are the cyclotomic factors of
// y^m - c on y^m = x + c; the BranchIdx convention over a linear prime names the RATIONAL places in
// Puiseux order and a place of residue degree > 1 only when it is the single place over its prime
// (any other index declines, consistently with the norm fallback of valuationAtPlaceWithPuiseux);
// the Puiseux enumeration reads its rational roots off certified factorizations and reports itself
// incomplete when it cannot; every place computation declines when a factorization cannot be
// certified.
package algebraic

import (
	"math/big"
	"os"
	"sort"
	"strings"
	"testing"
	"time"

	"ferratica/polynomial"
)

// hessCertYm builds the extension y^m = x - 1 (genus 0: totally ramified over x = 1 and over
// infinity, Riemann-Hurwitz 2g - 2 = -2m + 2(m - 1)).
func hessCertYm(m int) *AlgebraicExtension { return hessCertYmShift(m, -1) }

// hessCertYmShift builds y^m = x + c; over x = 0 the residue polynomial is y^m - c.
func hessCertYmShift(m int, c int64) *AlgebraicExtension {
	xm1 := polynomial.NewPolyMVTerm("x", 1).Add(polynomial.NewPolyConst(big.NewRat(c, 1)))
	minPoly := polynomial.NewPolyOverFieldMonomial("y", polynomial.NewRationalOne(), m).
		Add(polynomial.NewPolyOverFieldConst(polynomial.NewRationalFunc(xm1.Neg(), polynomial.NewPolyConst(big.NewRat(1, 1)))))
	return NewAlgebraicExtension(minPoly, "x", "y")
}

// hessCertPhi is Euler's phi.
func hessCertPhi(n int) int {
	out := n
	for p := 2; p*p <= n; p++ {
		if n%p == 0 {
			for n%p == 0 {
				n /= p
			}
			out -= out / p
		}
	}
	if n > 1 {
		out -= out / n
	}
	return out
}

// hessCertCyclotomicIndices returns the d with Phi_d | y^m + 1 (plus: d | 2m and d does not divide
// m) or Phi_d | y^m - 1 (d | m) (Lang, Algebra, VI §3 Thm 3.1 and p.279), split into the rational
// ones (Phi_1 = y - 1 and Phi_2 = y + 1) and the others.
func hessCertCyclotomicIndices(m int, plus bool) (nonRational []int, rational []int) {
	for d := 1; d <= 2*m; d++ {
		if plus && ((2*m)%d != 0 || m%d == 0) {
			continue
		}
		if !plus && m%d != 0 {
			continue
		}
		if hessCertPhi(d) == 1 {
			rational = append(rational, d)
		} else {
			nonRational = append(nonRational, d)
		}
	}
	return nonRational, rational
}

// hessCertBranchValue is the value b of an unramified constant Puiseux branch y = b + ...
func hessCertBranchValue(t *testing.T, pl *PuiseuxPlace) *big.Rat {
	t.Helper()
	br := pl.PuiseuxBranch
	if br == nil || br.Ramification != 1 || br.InitialExp == nil || br.InitialExp.Sign() != 0 ||
		len(br.Coefficients) == 0 || br.Coefficients[0] == nil {
		t.Fatalf("not an unramified constant branch: %v", br)
	}
	return br.Coefficients[0]
}

// The places over x = 0 of y^m = x + c are the cyclotomic factors of y^m - c. Before
// Ferratica-peu9 FactorUnivariateQ returned y^m - c unfactored for m >= 32, so Hess saw ONE
// place of degree m (y^36: truth three places of degrees 4, 8, 24; y^33: four places of degrees
// 1, 2, 10, 20, one of them rational) and the Puiseux enumeration missed the rational places.
//
// BranchIdx over x = 0 follows the repo's convention (stage A): indices below the number of
// rational places name them in Puiseux order; a non-rational place is nameable only as the single
// place over the prime (y^64 + 1 = Phi_128); every other index DECLINES, and IsPrincipal gives no
// verdict on a divisor naming it (it is ambiguous: the rest of the repo reads Place{x, k} with
// k >= #rational places through the branch-agnostic norm fallback).
func TestHessCyclotomicResiduePlaces(t *testing.T) {
	type tc struct {
		m int
		c int64 // y^m = x + c; the residue over x = 0 is y^m - c
	}
	// y^32 = x + 1: residue y^32 - 1, six places (1, 1, 2, 4, 8, 16) with the rational points
	// (0, 1) and (0, -1); before peu9 Hess saw one place of degree 32 there and the Puiseux list
	// was empty.
	for _, tcase := range []tc{{32, -1}, {33, -1}, {36, -1}, {40, -1}, {64, -1}, {32, 1}} {
		m := tcase.m
		ext := hessCertYmShift(m, tcase.c)
		basis := &IntegralBasis{Extension: ext} // the place resolution reads the extension only
		model, why := hessFiniteModel(ext)
		if model == nil {
			t.Fatalf("m=%d: model: %s", m, why)
		}
		q := hzFromInts(0, 1)
		x := linearPrime("x", 0)
		nonRational, rational := hessCertCyclotomicIndices(m, tcase.c < 0)
		label := "y^" + hessItoa(m) + " = x" + map[bool]string{true: "-1", false: "+1"}[tcase.c < 0]

		// (1) The place set over x = 0 (internal data): residue degrees phi(d), summing to m.
		ps, why := hessResolveFinitePrime(ext, model, q, x, nil)
		if ps == nil || ps.incomplete {
			t.Fatalf("%s: place resolution: ps=%v why=%q", label, ps != nil, why)
		}
		var got, want []int
		total := 0
		for _, pl := range ps.places {
			got = append(got, pl.residueDegree())
			total += pl.ramification() * pl.residueDegree()
		}
		for _, d := range append(append([]int{}, nonRational...), rational...) {
			want = append(want, hessCertPhi(d))
		}
		sort.Ints(got)
		sort.Ints(want)
		if !intSlicesEqual(got, want) || total != m {
			t.Fatalf("%s: residue degrees %v (sum e*f = %d), want the cyclotomic degrees %v", label, got, total, want)
		}
		t.Logf("%s: places over x = 0 have residue degrees %v", label, got)
		if got := primeKnownToHaveSeveralPlaces(ext, x); got != (len(want) >= 2) {
			t.Errorf("%s: primeKnownToHaveSeveralPlaces = %v with %d places over x = 0", label, got, len(want))
		}

		// (2) The Puiseux list over x = 0: the rational places first, read off a CERTIFIED
		// factorization (y^33 + 1 and y^32 - 1 used to come back unfactored, hiding y = -1 / y = ±1),
		// then one branchless place per non-rational cyclotomic factor, of residue degree phi(d)
		// (the Newton-certified list, Ferratica-0y53q.7). The set is complete.
		places, err := ComputePuiseuxPlacesAbove(ext, polynomial.NewRationalConst(big.NewRat(0, 1)))
		if err != nil || places == nil {
			t.Fatalf("%s: ComputePuiseuxPlacesAbove: %v", label, err)
		}
		if places.rootsUncertified {
			t.Errorf("%s: the Puiseux roots are reported uncertified", label)
		}
		if len(places.Places) != len(rational)+len(nonRational) {
			t.Fatalf("%s: %d Puiseux places over x = 0, want %d", label, len(places.Places), len(rational)+len(nonRational))
		}
		wantVals := map[string]bool{}
		for _, d := range rational {
			wantVals[map[int]string{1: "1", 2: "-1"}[d]] = true // Phi_1 = y - 1, Phi_2 = y + 1
		}
		for _, pl := range places.Places[:len(rational)] {
			if v := hessCertBranchValue(t, pl).RatString(); !wantVals[v] {
				t.Errorf("%s: Puiseux place y = %s is not a rational root of the residue", label, v)
			}
		}
		var gotNR, wantNR []int
		for _, pl := range places.Places[len(rational):] {
			if pl.PuiseuxBranch != nil || pl.Ramification != 1 {
				t.Errorf("%s: a non-rational place carries a rational branch or ramifies", label)
			}
			gotNR = append(gotNR, pl.ResidueDegree)
		}
		for _, d := range nonRational {
			wantNR = append(wantNR, hessCertPhi(d))
		}
		sort.Ints(gotNR)
		sort.Ints(wantNR)
		if !intSlicesEqual(gotNR, wantNR) {
			t.Errorf("%s: non-rational residue degrees %v, want %v", label, gotNR, wantNR)
		}
		if !places.IsComplete() {
			t.Errorf("%s: the certified place list is not complete: %v", label, places.RequireComplete())
		}

		// (3) Naming. The rational places by Puiseux index (degree 1).
		inf := Place{Kind: PlaceInfinite, BranchIdx: 0}
		if !hessCertifiedGenus0(ext) {
			t.Fatalf("%s: genus 0 not certified", label)
		}
		for idx := range rational {
			P := hessFinitePlace(x, idx)
			D := mustDivisor(ext, func(d *Divisor) { d.AddPlace(P, 1) })
			if wd, ok := hessWeightedDegree(D, basis); !ok || wd != 1 {
				t.Errorf("%s: hessWeightedDegree(Place{x,%d}) = %d ok=%v, want 1", label, idx, wd, ok)
			}
			// Principality on the certified genus-0 curve (Pic^0 = 0): P - INF is principal
			// (it is div(y - b)), P - 2 INF is not (degree -1).
			good := mustDivisor(ext, func(d *Divisor) { d.AddPlace(P, 1); d.AddPlace(inf, -1) })
			if ok, err := IsPrincipal(good, basis); err != nil || !ok {
				t.Errorf("%s: IsPrincipal(P%d - INF) = %v, %v; want true", label, idx, ok, err)
			}
			bad := mustDivisor(ext, func(d *Divisor) { d.AddPlace(P, 1); d.AddPlace(inf, -2) })
			if ok, err := IsPrincipal(bad, basis); err != nil || ok {
				t.Errorf("%s: IsPrincipal(P%d - 2 INF) = %v, %v; want false", label, idx, ok, err)
			}
		}
		single := len(rational) == 0 && len(nonRational) == 1
		if single {
			// y^64 + 1 = Phi_128: ONE place of degree 64 over x = 0, nameable as BranchIdx 0.
			P := hessFinitePlace(x, 0)
			D := mustDivisor(ext, func(d *Divisor) { d.AddPlace(P, 1) })
			if wd, ok := hessWeightedDegree(D, basis); !ok || wd != m {
				t.Errorf("%s: hessWeightedDegree(single place) = %d ok=%v, want %d", label, wd, ok, m)
			}
			good := mustDivisor(ext, func(d *Divisor) { d.AddPlace(P, 1); d.AddPlace(inf, -m) })
			if ok, err := IsPrincipal(good, basis); err != nil || !ok {
				t.Errorf("%s: IsPrincipal(P0 - %d INF) = %v, %v; want true (it is div(x))", label, m, ok, err)
			}
			bad := mustDivisor(ext, func(d *Divisor) { d.AddPlace(P, 1); d.AddPlace(inf, -1) })
			if ok, err := IsPrincipal(bad, basis); err != nil || ok {
				t.Errorf("%s: IsPrincipal(P0 - INF) = %v, %v; want false", label, ok, err)
			}
			continue
		}
		// The indices past the rational places name the non-rational places of the certified list
		// (Ferratica-0y53q.7): each is a simple residue factor of the model, so Hess
		// resolves it (Kummer) with its own degree phi(d), and the certified degree agrees.
		for idx := len(rational); idx < len(rational)+len(nonRational); idx++ {
			want := places.Places[idx].ResidueDegree
			ps, why := hessResolveFinitePrime(ext, model, q, x, map[int]int{idx: 1})
			if ps == nil || why != "" {
				t.Errorf("%s: BranchIdx %d: ps=%v why=%q, want the named place", label, idx, ps != nil, why)
			}
			D := mustDivisor(ext, func(d *Divisor) { d.AddPlace(hessFinitePlace(x, idx), 1) })
			if wd, ok := hessWeightedDegree(D, basis); !ok || wd != want {
				t.Errorf("%s: hessWeightedDegree(Place{x,%d}) = %d ok=%v, want %d", label, idx, wd, ok, want)
			}
			if wd, ok := certifiedDivisorDegree(D, basis); !ok || wd != want {
				t.Errorf("%s: certifiedDivisorDegree(Place{x,%d}) = %d ok=%v, want %d", label, idx, wd, ok, want)
			}
		}
		// An index past the whole list names nothing and declines.
		past := len(rational) + len(nonRational)
		if ps, why := hessResolveFinitePrime(ext, model, q, x, map[int]int{past: 1}); ps != nil || !strings.Contains(why, "outside the Puiseux place list") {
			t.Errorf("%s: BranchIdx %d: ps=%v why=%q, want a decline", label, past, ps != nil, why)
		}
	}
}

func intSlicesEqual(a, b []int) bool {
	if len(a) != len(b) {
		return false
	}
	for i := range a {
		if a[i] != b[i] {
			return false
		}
	}
	return true
}

// hessResetFactorizationMemos clears every memo that stores the outcome of a place-defining
// factorization, so a test that swaps the certified factorizers sees fresh computations.
func hessResetFactorizationMemos() {
	hessPureMemo.mu.Lock()
	hessPureMemo.factors = map[string]hessFactorsEntry{}
	hessPureMemo.puiseux = map[string]hessPuiseuxEntry{}
	hessPureMemo.irreduc = map[string]hessIrreducEntry{}
	hessPureMemo.mu.Unlock()
	hessComputeMemo.mu.Lock()
	hessComputeMemo.m = map[*IntegralBasis]map[string]hessMemoEntry{}
	hessComputeMemo.mu.Unlock()
	hessSeveralPlacesMemo.mu.Lock()
	hessSeveralPlacesMemo.m = map[string]bool{}
	hessSeveralPlacesMemo.mu.Unlock()
	resetNewtonPointMemo() // the Newton-certified places read the certified factorizer too
}

// hessForceUncertifiedFactorizations makes every certified factorization of degree >= 2 report
// certified = false (the factors themselves are the real ones), as the bounded LLL degrade would
// -- the historic factorization with its flag (read first by the Puiseux root extraction) too.
// It returns the restore function.
func hessForceUncertifiedFactorizations() func() {
	origQ, origK, origH := factorUnivariateQCertifiedFn, factorOverNumberFieldCertifiedFn, factorUnivariateQWithCertificateFn
	uncert := func(orig func(*polynomial.PolyOverField) ([]*polynomial.PolyOverField, bool, error)) func(*polynomial.PolyOverField) ([]*polynomial.PolyOverField, bool, error) {
		return func(f *polynomial.PolyOverField) ([]*polynomial.PolyOverField, bool, error) {
			fs, cert, err := orig(f)
			if f != nil && f.Degree() >= 2 {
				cert = false
			}
			return fs, cert, err
		}
	}
	factorUnivariateQCertifiedFn = uncert(origQ)
	factorUnivariateQWithCertificateFn = uncert(origH)
	factorOverNumberFieldCertifiedFn = func(f, m *polynomial.PolyOverField, a, v string) ([]*polynomial.PolyOverField, bool, error) {
		fs, _, err := origK(f, m, a, v)
		return fs, false, err
	}
	hessResetFactorizationMemos()
	return func() {
		factorUnivariateQCertifiedFn, factorOverNumberFieldCertifiedFn, factorUnivariateQWithCertificateFn = origQ, origK, origH
		hessResetFactorizationMemos()
	}
}

// An uncertified factorization is a DECLINE everywhere it defines places: hessRiemannRochBasis
// declines with factorizationNotCertifiedReason, the weighted degree is unavailable, IsPrincipal
// reports "undecided" (an error) instead of a verdict, and the generator search is undecided.
// The same divisors are decided when the factorizations are certified.
func TestHessUncertifiedFactorizationDeclines(t *testing.T) {
	basis := hessRadicalBasis(t, 3, polyFromCoeffs(map[int]int64{1: 1})) // y^3 = x, genus 0
	ext := basis.Extension
	q2 := quadraticPrime("x", 1) // x^2 + 1: y^6 + 1 = (y^2 + 1)(y^4 - y^2 + 1), places of degree 2 and 4
	branches, err := finitePrimeBranchesFromResidueField(ext, q2)
	if err != nil || len(branches) != 2 {
		t.Fatalf("branches over x^2+1: %v (%d)", err, len(branches))
	}
	big4 := -1
	for i, br := range branches {
		if br.Factor.Degree() == 2 {
			big4 = i // residue degree 2 * 2 = 4
		}
	}
	if big4 < 0 {
		t.Fatalf("no degree-4 place over x^2+1")
	}
	Q0 := hessFinitePlace(linearPrime("x", 0), 0)
	P1 := hessFinitePlace(linearPrime("x", 1), hessRationalBranchIdx(t, ext, 1, 1))
	S4 := hessFinitePlace(q2, big4)
	inf := Place{Kind: PlaceInfinite, BranchIdx: 0}
	principal := mustDivisor(ext, func(d *Divisor) { d.AddPlace(Q0, 1); d.AddPlace(P1, -1) }) // div((y-1)/y) = P1 - Q0
	nonPrincipal := mustDivisor(ext, func(d *Divisor) { d.AddPlace(S4, 1); d.AddPlace(inf, -2) })

	// Baseline: certified factorizations decide everything.
	hessResetFactorizationMemos()
	if _, _, _, ok, err := hessRiemannRochBasis(principal, basis); !ok || err != nil {
		t.Fatalf("baseline: hessRiemannRochBasis declined: %q %v", hessDeclineReason(principal, basis), err)
	}
	if wd, ok := hessWeightedDegree(nonPrincipal, basis); !ok || wd != 2 {
		t.Fatalf("baseline: weighted degree of S4 - 2 INF = %d ok=%v, want 2", wd, ok)
	}
	if ok, err := IsPrincipal(principal, basis); err != nil || !ok {
		t.Fatalf("baseline: IsPrincipal(Q0 - P1) = %v, %v", ok, err)
	}
	if ok, err := IsPrincipal(nonPrincipal, basis); err != nil || ok {
		t.Fatalf("baseline: IsPrincipal(S4 - 2 INF) = %v, %v", ok, err)
	}
	// The generator search answers about the CERTIFIED BALANCE of its input
	// (Ferratica-pso4): deg(S4 - 2 INF) = 2 is certified and INF (totally ramified) has
	// certified degree 1, so it searches S4 - 4 INF, which is principal on this genus-0 curve. (The
	// round-2 balance weighted S4 by the degree of its prime, 2, left the divisor unbalanced, and
	// answered "decided, not principal" about a target of true degree 2.)
	balanced := mustDivisor(ext, func(d *Divisor) { d.AddPlace(S4, 1); d.AddPlace(inf, -4) })
	if gen, found, decided, err := principalDivisorGeneratorExact(basis, nonPrincipal); err != nil || !found || gen == nil || !decided {
		t.Fatalf("baseline: generator search found=%v decided=%v err=%v; want the certified generator of S4 - 4 INF", found, decided, err)
	} else if eq, dec, why := exactGeneratorDivisorCheck(gen, balanced, basis); !dec || !eq {
		t.Fatalf("baseline: the generator %v of the balanced divisor is not confirmed exactly (decided %v, %s)", gen, dec, why)
	}

	restore := hessForceUncertifiedFactorizations()
	defer restore()

	for label, D := range map[string]*Divisor{"Q0 - P1": principal, "S4 - 2 INF": nonPrincipal} {
		space, vs, ds, ok, err := hessRiemannRochBasis(D, basis)
		if ok || err != nil || space != nil || vs != nil || ds != nil {
			t.Errorf("%s: hessRiemannRochBasis ok=%v err=%v, want a clean decline", label, ok, err)
		}
		if reason := hessDeclineReason(D, basis); !strings.Contains(reason, factorizationNotCertifiedReason) {
			t.Errorf("%s: decline reason %q does not mention %q", label, reason, factorizationNotCertifiedReason)
		}
		if wd, ok := hessWeightedDegree(D, basis); ok {
			t.Errorf("%s: hessWeightedDegree = %d with uncertified places", label, wd)
		}
		verdict, err := IsPrincipal(D, basis)
		if err == nil {
			t.Errorf("%s: IsPrincipal returned the verdict %v without an error; want undecided", label, verdict)
		}
		if _, _, ok, _, _ := riemannRochExactSpace(D.Neg(), basis); ok {
			t.Errorf("%s: riemannRochExactSpace claimed an exact space", label)
		}
	}
	if gen, found, decided, err := principalDivisorGeneratorExact(basis, nonPrincipal); found || gen != nil || decided {
		t.Errorf("generator search with uncertified places: found=%v decided=%v err=%v; want undecided", found, decided, err)
	}
	if primeKnownToHaveSeveralPlaces(ext, q2) {
		t.Errorf("primeKnownToHaveSeveralPlaces claimed knowledge from an uncertified factorization")
	}
	if _, cert := hessPrimeIrreducibility(q2); cert {
		t.Errorf("hessPrimeIrreducibility certified x^2+1 under the uncertified hook")
	}
	// A characteristic polynomial at infinity: y^3 = x^3 + 1 has chi = c^3 - 1 at infinity
	// (y/x -> c with c^3 = 1), two places; uncertified, the decomposition declines with the reason.
	cubic := hessRadicalBasis(t, 3, polyFromCoeffs(map[int]int64{3: 1, 0: 1})).Extension
	if _, why := infinitePlaceDetailsAtInfinityReason(cubic); !strings.HasPrefix(why, factorizationNotCertifiedReason) {
		t.Errorf("infinite places of y^3 = x^3+1: reason %q, want %q", why, factorizationNotCertifiedReason)
	}
}

// hessCertPowerBasis is {1, y, ..., y^(m-1)}, the finite maximal order of y^m = x - 1: the
// discriminant is ±m^m (x-1)^(m-1) and y^m - (x - 1) is Eisenstein at x - 1.
func hessCertPowerBasis(ext *AlgebraicExtension, m int) *IntegralBasis {
	els := make([]*AlgebraicFunction, m)
	for j := 0; j < m; j++ {
		rep := polynomial.NewPolyOverFieldMonomial("y", polynomial.NewRationalOne(), j)
		els[j] = NewAlgebraicFunction(rep, ext)
	}
	return &IntegralBasis{Extension: ext, Elements: els, Degree: m}
}

// hessCertInjectInfinityBasis stores {1, y/x, ..., y^(m-1)/x} as the local integral basis at
// infinity of y^m = x - 1. Infinity is ONE totally ramified place (e = m) with v(x) = -m and
// v(y) = -1, so v(y^j/x) = m - j: the elements are integral with valuations {0, 1, ..., m-1}, one
// per residue class modulo m, hence an o_inf-basis of the integral closure. It is supplied in
// closed form because localIntegralBasisAtInfinity (the Trager closure) did not finish within 7
// minutes at m = 32 (measured 2026-10-02); Hess re-certifies it anyway -- the genus of the D = 0
// normal form must equal the Riemann-Hurwitz genus 0 (hessResult.genusIndependent, checked below).
func hessCertInjectInfinityBasis(ext *AlgebraicExtension, m int) {
	invX := polynomial.NewRationalFunc(polynomial.NewPolyConst(big.NewRat(1, 1)), polynomial.NewPolyMVTerm("x", 1))
	els := make([]*AlgebraicFunction, m)
	for j := 0; j < m; j++ {
		var rep *polynomial.PolyOverField
		if j == 0 {
			rep = polynomial.NewPolyOverFieldConst(polynomial.NewRationalOne())
		} else {
			rep = polynomial.NewPolyOverFieldMonomial("y", invX, j)
		}
		els[j] = NewAlgebraicFunction(rep, ext)
	}
	hessLocalInfCache.mu.Lock()
	hessLocalInfCache.m[ext] = els
	hessLocalInfCache.mu.Unlock()
}

// L(D) on y^m = x + c (genus 0, so l(D) = deg D + 1 for deg D >= 0 and 0 below) for divisors
// that do NOT name a non-rational place over x = 0 -- those cannot be named while x = 0 has several
// places (TestHessCyclotomicResiduePlaces) -- but whose computation still imposes the local
// conditions at every place over each support prime, the non-rational ones included, as
// complement places:
//
//   - y^36 = x - 1: D = n INF (no finite support); D at the rational places (2, 1), (2, -1) over
//     x = 2, where y^36 - 1 = prod_{d | 36} Phi_d also has seven non-rational places (degrees 2,
//     2, 2, 6, 4, 6, 12) that receive the complement conditions;
//   - y^33 = x - 1: D at the rational place (0, -1) over x = 0 itself, whose complement places are
//     the non-rational places of degrees 2, 10, 20 (Phi_6, Phi_22, Phi_66). With the old merged
//     factorization the place (0, -1) did not exist for the repo at all.
//
// L(P - INF) is spanned by 1/(y - b): on the y-line (x = y^m - c), y - b has one simple zero, at
// P = (0 or 2, b), and one simple pole, at INF.
//
// Cost (measured 2026-10-02, one process): y^36 1 INF 8.4 s, 3 INF 5.9 s, P(2,1) + P(2,-1) - 3 INF
// 23 s, P(2,1) - INF 2m16s, P(2,-1) - INF 1m51s, 2 P(2,1) 8m28s; y^33 P(0,-1) - INF 39 s, P(0,-1)
// 31 s, P(0,-1) - 2 INF 7.7 s. The default run keeps n INF on y^36 and the complement cases
// P(0,-1) - INF and P(0,-1) - 2 INF on y^33 (about one minute); the rest, and m = 32, 40, 64, run
// with BL_SLOW_TESTS=1.
func TestHessCyclotomicResiduePlacesRiemannRoch(t *testing.T) {
	type rrCase struct {
		label   string
		build   func(d *Divisor)
		wantDeg int
		gen     *big.Rat // non-nil: L(D) = <1/(y - gen)>
		polyY   bool     // L(D) = <1, y, ..., y^wantDeg> (D = n INF)
		slow    bool     // run only with BL_SLOW_TESTS=1
	}
	type curve struct {
		m     int
		cases func(ext *AlgebraicExtension) []rrCase
	}
	inf := Place{Kind: PlaceInfinite, BranchIdx: 0}
	nINF := func(n int) rrCase {
		return rrCase{label: hessItoa(n) + " INF", build: func(d *Divisor) { d.AddPlace(inf, n) }, wantDeg: n, polyY: true}
	}
	curves := []curve{
		{m: 36, cases: func(ext *AlgebraicExtension) []rrCase {
			x2 := linearPrime("x", 2)
			pPlus := hessFinitePlace(x2, hessRationalBranchIdx(t, ext, 2, 1))
			pMinus := hessFinitePlace(x2, hessRationalBranchIdx(t, ext, 2, -1))
			return []rrCase{
				nINF(1), nINF(3),
				{label: "P(2,1) + P(2,-1) - 3 INF", build: func(d *Divisor) { d.AddPlace(pPlus, 1); d.AddPlace(pMinus, 1); d.AddPlace(inf, -3) }, wantDeg: -1, slow: true},
				{label: "P(2,1) - INF", build: func(d *Divisor) { d.AddPlace(pPlus, 1); d.AddPlace(inf, -1) }, wantDeg: 0, gen: big.NewRat(1, 1), slow: true},
				{label: "P(2,-1) - INF", build: func(d *Divisor) { d.AddPlace(pMinus, 1); d.AddPlace(inf, -1) }, wantDeg: 0, gen: big.NewRat(-1, 1), slow: true},
				{label: "2 P(2,1)", build: func(d *Divisor) { d.AddPlace(pPlus, 2) }, wantDeg: 2, slow: true},
			}
		}},
		{m: 33, cases: func(ext *AlgebraicExtension) []rrCase {
			p := hessFinitePlace(linearPrime("x", 0), hessRationalBranchIdx(t, ext, 0, -1))
			return []rrCase{
				{label: "P(0,-1) - INF", build: func(d *Divisor) { d.AddPlace(p, 1); d.AddPlace(inf, -1) }, wantDeg: 0, gen: big.NewRat(-1, 1)},
				{label: "P(0,-1)", build: func(d *Divisor) { d.AddPlace(p, 1) }, wantDeg: 1, slow: true},
				{label: "P(0,-1) - 2 INF", build: func(d *Divisor) { d.AddPlace(p, 1); d.AddPlace(inf, -2) }, wantDeg: -1},
			}
		}},
	}
	slow := os.Getenv("BL_SLOW_TESTS") == "1"
	if slow {
		for _, m := range []int{32, 40, 64} {
			curves = append(curves, curve{m: m, cases: func(ext *AlgebraicExtension) []rrCase {
				pPlus := hessFinitePlace(linearPrime("x", 2), hessRationalBranchIdx(t, ext, 2, 1))
				return []rrCase{nINF(2),
					{label: "P(2,1) - INF", build: func(d *Divisor) { d.AddPlace(pPlus, 1); d.AddPlace(inf, -1) }, wantDeg: 0, gen: big.NewRat(1, 1)}}
			}})
		}
	}
	for _, cv := range curves {
		m := cv.m
		ext := hessCertYm(m)
		basis := hessCertPowerBasis(ext, m)
		hessCertInjectInfinityBasis(ext, m)
		for _, c := range cv.cases(ext) {
			if c.slow && !slow {
				continue
			}
			label := "y^" + hessItoa(m) + " = x - 1, " + c.label
			D := mustDivisor(ext, c.build)
			start := time.Now()
			res, reason, err := hessRiemannRochCompute(D, basis)
			elapsed := time.Since(start)
			if err != nil || res == nil {
				t.Fatalf("%s: reason=%q err=%v", label, reason, err)
			}
			if !res.genusIndependent || res.genus != 0 {
				t.Fatalf("%s: genus %d (independent=%v): the supplied maximal-order bases are not certified", label, res.genus, res.genusIndependent)
			}
			if res.weightedDeg != c.wantDeg {
				t.Errorf("%s: weighted degree %d, want %d", label, res.weightedDeg, c.wantDeg)
			}
			want := c.wantDeg + 1
			if want < 0 {
				want = 0
			}
			if len(res.space) != want {
				t.Errorf("%s: l(D) = %d, want deg D + 1 = %d (genus 0)", label, len(res.space), want)
			}
			if c.gen != nil && len(res.space) == 1 {
				yb := NewAlgebraicFunction(polynomial.NewPolyOverFieldMonomial("y", polynomial.NewRationalOne(), 1).
					Add(polynomial.NewPolyOverFieldConst(polynomial.NewRationalConst(new(big.Rat).Neg(c.gen)))), ext)
				inv, ierr := yb.Inv()
				if ierr != nil {
					t.Fatalf("%s: 1/(y - %s): %v", label, c.gen.RatString(), ierr)
				}
				if !hessSpansEqual(t, res.space, []*AlgebraicFunction{inv}) {
					t.Errorf("%s: L(D) is not spanned by 1/(y - %s)", label, c.gen.RatString())
				}
			}
			if c.polyY {
				// L(n INF) = polynomials in y of degree <= n.
				ys := []*AlgebraicFunction{NewAlgebraicFunction(polynomial.NewPolyOverFieldConst(polynomial.NewRationalOne()), ext)}
				for j := 1; j <= c.wantDeg; j++ {
					ys = append(ys, NewAlgebraicFunction(polynomial.NewPolyOverFieldMonomial("y", polynomial.NewRationalOne(), j), ext))
				}
				if !hessSpansEqual(t, res.space, ys) {
					t.Errorf("%s: L(D) is not spanned by 1, y, ..., y^%d", label, c.wantDeg)
				}
			}
			t.Logf("%s: deg %d, l(D) = %d (%v)", label, res.weightedDeg, len(res.space), elapsed.Round(time.Millisecond))
		}
	}
}

// Places at infinity whose characteristic polynomial is a large unit binomial. On y^32 = x^32 + 1
// the model at t = 1/x is Y^32 = 1 + t^32, one Newton segment of slope 0 with chi = c^32 - 1 =
// Phi_1 Phi_2 Phi_4 Phi_8 Phi_16 Phi_32: SIX unramified places of degrees 1, 1, 2, 4, 8, 16. Before
// Ferratica-peu9 the uncertified factorization returned c^32 - 1 whole (the unit-binomial
// skip fires at degree >= 32 and maxCharPolyDegreeForPlaceSplit declined only above 32): one
// place of degree 32. On y^32 = 1 - x^32, chi = c^32 + 1 = Phi_64 is irreducible: one place.
func TestInfinitePlacesCyclotomicChi(t *testing.T) {
	for _, tc := range []struct {
		name string
		sign int64 // y^32 = sign*x^32 + 1
		want []int
	}{
		{"y^32 = x^32 + 1", 1, []int{1, 1, 2, 4, 8, 16}},
		{"y^32 = 1 - x^32", -1, []int{32}},
	} {
		rad := polynomial.NewPolyMVTerm("x", 32).Mul(polynomial.NewPolyConst(big.NewRat(tc.sign, 1))).
			Add(polynomial.NewPolyConst(big.NewRat(1, 1)))
		minPoly := polynomial.NewPolyOverFieldMonomial("y", polynomial.NewRationalOne(), 32).
			Add(polynomial.NewPolyOverFieldConst(polynomial.NewRationalFunc(rad.Neg(), polynomial.NewPolyConst(big.NewRat(1, 1)))))
		ext := hessExtFromPOF(minPoly)
		basis := &IntegralBasis{Extension: ext}
		details, why := infinitePlaceDetailsAtInfinityReason(ext)
		if why != "" {
			t.Fatalf("%s: places at infinity declined: %s", tc.name, why)
		}
		var got []int
		sum := 0
		for k, d := range details {
			if d.Ramification != 1 {
				t.Errorf("%s: place %d at infinity has e = %d, want 1", tc.name, k, d.Ramification)
			}
			got = append(got, d.ResidueDegree)
			// Hess names the places at infinity in this order, and its degree agrees.
			D := mustDivisor(ext, func(dv *Divisor) { dv.AddPlace(Place{Kind: PlaceInfinite, BranchIdx: k}, 1) })
			if wd, ok := hessWeightedDegree(D, basis); !ok || wd != d.ResidueDegree {
				t.Errorf("%s: hessWeightedDegree(INF_%d) = %d ok=%v, want %d", tc.name, k, wd, ok, d.ResidueDegree)
			}
			sum += d.ResidueDegree
		}
		sort.Ints(got)
		if !intSlicesEqual(got, tc.want) || sum != 32 {
			t.Errorf("%s: residue degrees at infinity %v (sum %d), want %v", tc.name, got, sum, tc.want)
		}
	}
}

// polyOverFieldIrreducibleOverQ is true only for a PROVEN irreducible polynomial: certified
// factorization with a single factor. y^36 + 1 = Phi_8 Phi_24 Phi_72 and y^32 - 1 are reducible
// (the historic factorizer returned both whole); Phi_64 = y^32 + 1 and the Swinnerton-Dyer
// polynomial y^4 - 10y^2 + 1 are irreducible; under a forced uncertified factorization nothing of
// degree >= 2 is proven.
func TestPolyOverFieldIrreducibleOverQCertified(t *testing.T) {
	one := polynomial.NewRationalOne()
	binom := func(n int, c int64) *polynomial.PolyOverField {
		return polynomial.NewPolyOverFieldMonomial("y", one, n).
			Add(polynomial.NewPolyOverFieldConst(polynomial.NewRationalConst(big.NewRat(c, 1))))
	}
	phi64, err := polynomial.CyclotomicPolynomial(64, "y")
	if err != nil {
		t.Fatalf("Phi_64: %v", err)
	}
	sd := polynomial.NewPolyOverFieldMonomial("y", one, 4).
		Add(polynomial.NewPolyOverFieldMonomial("y", polynomial.NewRationalConst(big.NewRat(-10, 1)), 2)).
		Add(polynomial.NewPolyOverFieldConst(one))
	cases := []struct {
		name string
		p    *polynomial.PolyOverField
		irr  bool
	}{
		{"y^36 + 1", binom(36, 1), false},
		{"y^32 - 1", binom(32, -1), false},
		{"Phi_64", phi64, true},
		{"y^32 + 1", binom(32, 1), true},
		{"y^4 - 10y^2 + 1", sd, true},
		{"y - 3", binom(1, -3), true},
	}
	for _, c := range cases {
		irr, cert := polyOverFieldIrreducibilityOverQ(c.p)
		if !cert || irr != c.irr {
			t.Errorf("%s: irreducible=%v certified=%v, want irreducible=%v certified", c.name, irr, cert, c.irr)
		}
		if got := polyOverFieldIrreducibleOverQ(c.p); got != c.irr {
			t.Errorf("%s: polyOverFieldIrreducibleOverQ = %v, want %v", c.name, got, c.irr)
		}
	}
	restore := hessForceUncertifiedFactorizations()
	defer restore()
	for _, c := range cases {
		irr, cert := polyOverFieldIrreducibilityOverQ(c.p)
		if c.p.Degree() >= 2 && (cert || polyOverFieldIrreducibleOverQ(c.p)) {
			t.Errorf("%s under an uncertified factorization: irreducible=%v certified=%v, want neither proven", c.name, irr, cert)
		}
	}
}

// The Puiseux enumeration reads its rational roots off certified factorizations
// (rationalRootsCertified): it finds the rational places a large unit binomial used to hide, keeps
// the historic order of the places it already found, and reports itself INCOMPLETE when a root
// factorization cannot be certified -- even when the places it found happen to account for the
// whole degree.
func TestPuiseuxRationalRootsCertified(t *testing.T) {
	zero := polynomial.NewRationalConst(big.NewRat(0, 1))
	// (1) y^33 = x^2 above x = 0: one Newton edge with chi = c^33 - 1, whose rational root c = 1
	// gives the totally ramified place y = x^(2/33) (e = 33). FactorUnivariateQ left c^33 - 1
	// unfactored, so the enumeration found NO place.
	minPoly := polynomial.NewPolyOverFieldMonomial("y", polynomial.NewRationalOne(), 33).
		Add(polynomial.NewPolyOverFieldConst(hessXPowRF(2, -1)))
	ramified := hessExtFromPOF(minPoly)
	places, err := ComputePuiseuxPlacesAbove(ramified, zero)
	if err != nil || places == nil {
		t.Fatalf("y^33 = x^2: %v", err)
	}
	if len(places.Places) != 1 || places.Places[0].Ramification != 33 || !places.IsComplete() {
		t.Errorf("y^33 = x^2 above x = 0: %d places (e = %v), complete=%v; want one place with e = 33",
			len(places.Places), placeRamifications(places), places.IsComplete())
	}

	// (2) y^3 - y = x above x = 0: three rational places y = 0, 1, -1, complete. Their order is
	// the order of FactorUnivariateQ's linear factors, as before.
	minPoly = polynomial.NewPolyOverFieldMonomial("y", polynomial.NewRationalOne(), 3).
		Add(polynomial.NewPolyOverFieldMonomial("y", hessConstRF(-1), 1)).
		Add(polynomial.NewPolyOverFieldConst(hessXPowRF(1, -1)))
	split := hessExtFromPOF(minPoly)
	places, err = ComputePuiseuxPlacesAbove(split, zero)
	if err != nil || places == nil || len(places.Places) != 3 || !places.IsComplete() {
		t.Fatalf("y^3 - y = x above x = 0: err=%v, want three places, complete", err)
	}
	historic, err := polynomial.FactorUnivariateQ(polynomial.NewPolyOverFieldMonomial("y", polynomial.NewRationalOne(), 3).
		Add(polynomial.NewPolyOverFieldMonomial("y", hessConstRF(-1), 1)))
	if err != nil {
		t.Fatalf("FactorUnivariateQ(y^3 - y): %v", err)
	}
	wantOrder := rationalRootsOfLinearFactors(historic, "x", true)
	for i, pl := range places.Places {
		if got := hessCertBranchValue(t, pl); i >= len(wantOrder) || got.Cmp(wantOrder[i]) != 0 {
			t.Errorf("y^3 - y = x: place %d is y = %s, want the historic order %v", i, got.RatString(), wantOrder)
		}
	}

	// (3) The same with every root factorization forced uncertified: the same places, but the
	// collection must not claim completeness.
	restore := hessForceUncertifiedFactorizations()
	defer restore()
	places, err = ComputePuiseuxPlacesAbove(split, zero)
	if err != nil || places == nil || len(places.Places) != 3 {
		t.Fatalf("uncertified: y^3 - y = x above x = 0: err=%v", err)
	}
	if places.IsComplete() {
		t.Errorf("uncertified: the collection claims completeness")
	}
	if err := places.RequireComplete(); err == nil || !strings.Contains(err.Error(), "not certified complete") {
		t.Errorf("uncertified: RequireComplete = %v, want an incompleteness error naming the factorization", err)
	}
}

func placeRamifications(c *PuiseuxPlaceCollection) []int {
	var out []int
	for _, p := range c.Places {
		out = append(out, p.Ramification)
	}
	return out
}
