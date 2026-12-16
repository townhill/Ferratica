// riemann_roch_hess_callers_test.go
//
// Ferratica-2uww stage B: hessRiemannRochBasis is wired into riemannRochBasisGeneralExact
// and the public certified API, and the callers that consume the exact bit (IsPrincipal,
// FindGenerator, principalDivisorGeneratorExact / the Mazur ladder, IntegrateViaRiemannRoch) are
// re-read under the new semantics:
//
//	exact = true  <=>  the slice spans EXACTLY L(D) (an empty slice proves L(D) = {0})
//	exact = false <=>  heuristic search span; proves nothing
//
// Helpers from riemann_roch_hess_test.go (hessRadicalBasis, hessCubicPlaces, hessSpansEqual, ...)
// and riemann_roch_hyperelliptic_test.go (linearPrime, mustDivisor) are shared.
package algebraic

import (
	"errors"
	"fmt"
	"testing"

	"ferratica/polynomial"
)

// hessCubicClassDivisor builds a divisor on y^3 = x^3 + 1 from the named places of
// hessCubicPlaces (P, Q, R, S, U).
func hessCubicClassDivisor(ext *AlgebraicExtension, places map[string]Place, d map[string]int) *Divisor {
	D := NewDivisor(ext)
	for name, k := range d {
		D.AddPlace(places[name], k)
	}
	return D
}

// invAlg returns 1/f.
func invAlg(t *testing.T, f *AlgebraicFunction) *AlgebraicFunction {
	t.Helper()
	inv, err := f.Inv()
	if err != nil {
		t.Fatalf("Inv: %v", err)
	}
	return inv
}

// ---------------------------------------------------------------------------------------
// IsPrincipal / FindGenerator on y^3 = x (genus 0).
//
// Places: Q0 over x (totally ramified), P1 = (1,1), S over x^2+x+1 (one place of degree 6), inf.
// The OLD IsPrincipal answered genus 0 by the RAW degree: D.Degree() == 0. That is wrong when a
// place has residue degree > 1: S - Q0 has raw degree 0 but weighted degree 6 - 1 = 5, so it is
// not principal, and S - 6 Q0 has raw degree -5 but weighted degree 0, so it is principal. The
// exact route (Hess) returns the weighted degree, and decides both correctly.
// ---------------------------------------------------------------------------------------

func TestIsPrincipalGenus0CubicUsesWeightedDegree(t *testing.T) {
	basis := hessRadicalBasis(t, 3, polyFromCoeffs(map[int]int64{1: 1}))
	ext := basis.Extension
	Q0 := hessFinitePlace(linearPrime("x", 0), 0)
	P1 := hessFinitePlace(linearPrime("x", 1), hessRationalBranchIdx(t, ext, 1, 1))
	S := hessFinitePlace(hessPolyPrime(map[int]int64{2: 1, 1: 1, 0: 1}), 0)
	inf := Place{Kind: PlaceInfinite, BranchIdx: 0}

	cases := []struct {
		name string
		d    map[Place]int
		want bool
	}{
		{"Q0 - P1 (the 2uww counterexample)", map[Place]int{Q0: 1, P1: -1}, true},
		{"P1 - inf = div(y-1)", map[Place]int{P1: 1, inf: -1}, true},
		{"S - 6 Q0 (weighted degree 0, raw degree -5)", map[Place]int{S: 1, Q0: -6}, true},
		{"S - Q0 (raw degree 0, weighted degree 5)", map[Place]int{S: 1, Q0: -1}, false},
		{"P1 - 2 Q0 (degree -1)", map[Place]int{P1: 1, Q0: -2}, false},
		// weighted degree 0 on a genus-0 curve with rational points: every such divisor is principal
		{"Q0 + P1 - 2 inf", map[Place]int{inf: -2, Q0: 1, P1: 1}, true},
	}
	for _, tc := range cases {
		D := NewDivisor(ext)
		for pl, k := range tc.d {
			D.AddPlace(pl, k)
		}
		got, err := IsPrincipal(D, basis)
		if err != nil {
			t.Errorf("%s: IsPrincipal error: %v", tc.name, err)
			continue
		}
		if got != tc.want {
			t.Errorf("%s: IsPrincipal = %v, want %v", tc.name, got, tc.want)
		}
	}

	// FindGenerator on the 2uww counterexample: div(f) = P1 - Q0 for f = (y-1)/y, and Q0 - P1 is
	// the divisor of 1/f.
	D := mustDivisor(ext, func(d *Divisor) {
		d.AddPlace(Q0, 1)
		d.AddPlace(P1, -1)
	})
	gen, ok, err := FindGenerator(D, basis)
	if err != nil || !ok || gen == nil {
		t.Fatalf("FindGenerator(Q0 - P1) = (%v, %v, %v)", gen, ok, err)
	}
	y := polyAlgebraic(ext, [][]int64{nil, {1}})
	yMinus1 := polyAlgebraic(ext, [][]int64{{-1}, {1}})
	want := invAlg(t, yMinus1.Mul(invAlg(t, y))) // y / (y - 1): div = Q0 - P1
	if !hessSpansEqual(t, []*AlgebraicFunction{gen}, []*AlgebraicFunction{want}) {
		t.Errorf("FindGenerator(Q0 - P1) returned %v, want a multiple of y/(y-1)", gen)
	}
}

// ---------------------------------------------------------------------------------------
// y^3 = x^3 + 1 (genus 1): IsPrincipal, the generator search and the Mazur ladder through the real
// callers, on the classes derived by hand in riemann_roch_hess_test.go:
//
//	T = P - R has order exactly 3; P + Q - 2R ~ 0; 2Q ~ S; div(y-1) = 3P - R - R2, div(y-x) = 2R - R2
//
// so 3P - 3R = div((y-1)/(y-x)).
// ---------------------------------------------------------------------------------------

func TestIsPrincipalAndGeneratorSearchGenus1Cubic(t *testing.T) {
	basis := hessRadicalBasis(t, 3, polyFromCoeffs(map[int]int64{3: 1, 0: 1}))
	ext := basis.Extension
	places := hessCubicPlaces(t, ext)

	principal := []map[string]int{
		{"P": 3, "R": -3},
		{"Q": 3, "R": -3},
		{"P": 1, "Q": 1, "R": -2},
		{"P": 3, "Q": -3},
		{"Q": 2, "S": -1}, // raw degree 1, weighted degree 2 - 2 = 0: the old raw-degree test said "not principal"
		{"P": 2, "Q": -1, "R": -1},
	}
	nonPrincipal := []map[string]int{
		{"P": 1, "R": -1}, // the 3-torsion class T itself
		{"Q": 1, "R": -1},
		{"P": 1, "Q": -1},
		{"S": 1, "R": -2},
		{"P": 1, "Q": 1, "R": -1}, // degree 1
	}
	for _, d := range principal {
		D := hessCubicClassDivisor(ext, places, d)
		got, err := IsPrincipal(D, basis)
		if err != nil || !got {
			t.Errorf("IsPrincipal(%v) = (%v, %v), want (true, nil)", d, got, err)
		}
	}
	for _, d := range nonPrincipal {
		D := hessCubicClassDivisor(ext, places, d)
		got, err := IsPrincipal(D, basis)
		if err != nil || got {
			t.Errorf("IsPrincipal(%v) = (%v, %v), want (false, nil)", d, got, err)
		}
	}

	// The generator of 3P - 3R is a multiple of (y-1)/(y-x), found by the log-divisor generator
	// search (principalDivisorGeneratorExact) and by FindGenerator.
	yMinus1 := polyAlgebraic(ext, [][]int64{{-1}, {1}})
	yMinusX := polyAlgebraic(ext, [][]int64{{0, -1}, {1}})
	wantGen := yMinus1.Mul(invAlg(t, yMinusX))

	D3 := hessCubicClassDivisor(ext, places, map[string]int{"P": 3, "R": -3})
	gen, ok, decided, err := principalDivisorGeneratorExact(basis, D3)
	if err != nil || !ok || !decided || gen == nil {
		t.Fatalf("principalDivisorGeneratorExact(3P - 3R) = (%v, ok=%v, decided=%v, %v)", gen, ok, decided, err)
	}
	if !hessSpansEqual(t, []*AlgebraicFunction{gen}, []*AlgebraicFunction{wantGen}) {
		t.Errorf("principalDivisorGeneratorExact(3P - 3R) = %v, want a multiple of (y-1)/(y-x)", gen)
	}
	fg, okF, errF := FindGenerator(D3, basis)
	if errF != nil || !okF || fg == nil || !hessSpansEqual(t, []*AlgebraicFunction{fg}, []*AlgebraicFunction{wantGen}) {
		t.Errorf("FindGenerator(3P - 3R) = (%v, %v, %v), want a multiple of (y-1)/(y-x)", fg, okF, errF)
	}

	// T = P - R is not principal, and the exact empty L(-T) is a PROOF (decided = true).
	DT := hessCubicClassDivisor(ext, places, map[string]int{"P": 1, "R": -1})
	if g, okT, decT, errT := principalDivisorGeneratorExact(basis, DT); errT != nil || okT || g != nil || !decT {
		t.Errorf("principalDivisorGeneratorExact(P - R) = (%v, ok=%v, decided=%v, %v), want (nil, false, true, nil)", g, okT, decT, errT)
	}

	// The Mazur ladder through the real caller: the smallest l with l T = 0 is 3, with the same
	// generator.
	lg, order, okL, errL := principalDivisorGeneratorWithOrder(basis, DT)
	if errL != nil || !okL || order != 3 || lg == nil {
		t.Fatalf("principalDivisorGeneratorWithOrder(P - R) = (%v, order=%d, ok=%v, %v), want order 3", lg, order, okL, errL)
	}
	if !hessSpansEqual(t, []*AlgebraicFunction{lg}, []*AlgebraicFunction{wantGen}) {
		t.Errorf("ladder generator of 3(P - R) = %v, want a multiple of (y-1)/(y-x)", lg)
	}
}

// ---------------------------------------------------------------------------------------
// The old degree >= 3 route can no longer say exact = true.
// ---------------------------------------------------------------------------------------

func TestOldDegree3RouteNeverReportsExact(t *testing.T) {
	basis := hessRadicalBasis(t, 3, polyFromCoeffs(map[int]int64{1: 1}))
	ext := basis.Extension
	Q0 := hessFinitePlace(linearPrime("x", 0), 0)
	P1 := hessFinitePlace(linearPrime("x", 1), hessRationalBranchIdx(t, ext, 1, 1))

	// (1) The candidate-span route itself, on the very inputs of the 2uww counterexample
	// (D = Q0 - P1: allowed denominator x, one required zero at P1): it returned exact = true
	// with dimension 3 for a degree-0 divisor. It must now return exact = false.
	allowed := hessPolyPrime(map[int]int64{1: 1})
	span, exact, err := computeGeneralLDBasis(ext, basis, allowed, 0, 1, []rrZeroCondition{{place: P1, order: 1}})
	if err != nil {
		t.Fatalf("computeGeneralLDBasis: %v", err)
	}
	if exact {
		t.Errorf("computeGeneralLDBasis(y^3 = x, Q0 - P1) reports exact = true (dimension %d); the candidate span is never a certificate", len(span))
	}
	if len(span) <= 1 {
		t.Logf("note: the candidate span is no longer a strict superset here (dimension %d)", len(span))
	}

	// (2) The routing function returns the EXACT space on that divisor: dimension 1, exact = true.
	D := mustDivisor(ext, func(d *Divisor) {
		d.AddPlace(Q0, 1)
		d.AddPlace(P1, -1)
	})
	sp, ex, err := riemannRochBasisGeneralExact(D, basis)
	if err != nil || !ex || len(sp) != 1 {
		t.Errorf("riemannRochBasisGeneralExact(y^3 = x, Q0 - P1) = (dim %d, exact=%v, %v), want (1, true, nil)", len(sp), ex, err)
	}

	// (3) A degree-3 divisor Hess declines (a named place over a RAMIFIED prime of a non-radical
	// model) falls back to the candidate span and must report exact = false.
	minPoly := polynomial.NewPolyOverFieldMonomial("y", polynomial.NewRationalOne(), 3).
		Add(polynomial.NewPolyOverFieldMonomial("y", hessXPowRF(1, 1), 1)).
		Add(polynomial.NewPolyOverFieldConst(hessXPowRF(1, 1)))
	extNR := hessExtFromPOF(minPoly)
	basisNR, err := ComputeIntegralBasisGeneral(extNR)
	if err != nil {
		t.Skipf("no integral basis for y^3+xy+x: %v", err)
	}
	A := hessFinitePlace(linearPrime("x", 0), 0)
	for _, coef := range []int{1, -1, 2} {
		DN := mustDivisor(extNR, func(d *Divisor) { d.AddPlace(A, coef) })
		if reason := hessDeclineReason(DN, basisNR); reason == "" {
			t.Fatalf("expected Hess to decline y^3+xy+x with a place over x = 0 (coefficient %d)", coef)
		}
		_, exactNR, errNR := riemannRochBasisGeneralExact(DN, basisNR)
		if errNR != nil {
			t.Errorf("coefficient %d: riemannRochBasisGeneralExact error: %v", coef, errNR)
		}
		if exactNR {
			t.Errorf("coefficient %d: a declined degree-3 divisor reported exact = true", coef)
		}
		if sp, err := RiemannRochBasisGeneral(DN, basisNR); err == nil || !errors.Is(err, ErrRiemannRochUncertified) || sp != nil {
			t.Errorf("coefficient %d: RiemannRochBasisGeneral = (%v, %v), want (nil, error wrapping ErrRiemannRochUncertified)", coef, sp, err)
		}
	}
}

// A failed Hess self-check surfaces as exact = false plus the fallback span (and an error from the
// certified API), never as exact = true; and IsPrincipal does not turn it into a verdict.
func TestHessSelfCheckFailureIsNeverExact(t *testing.T) {
	basis := hessRadicalBasis(t, 3, polyFromCoeffs(map[int]int64{3: 1, 0: 1}))
	ext := basis.Extension
	places := hessCubicPlaces(t, ext)
	DT := hessCubicClassDivisor(ext, places, map[string]int{"P": 1, "R": -1})

	orig := hessRiemannRochComputeHook
	hessRiemannRochComputeHook = func(D *Divisor, b *IntegralBasis) (*hessResult, string, error) {
		return nil, "", fmt.Errorf("injected self-check failure")
	}
	t.Cleanup(func() { hessRiemannRochComputeHook = orig })

	span, exact, err := riemannRochBasisGeneralExact(DT, basis)
	if err != nil {
		t.Errorf("riemannRochBasisGeneralExact: want the fallback span, got error %v", err)
	}
	if exact {
		t.Errorf("riemannRochBasisGeneralExact reported exact = true after a failed Hess self-check (dimension %d)", len(span))
	}
	if sp, err := RiemannRochBasis(DT, basis); err == nil || !errors.Is(err, ErrRiemannRochUncertified) || sp != nil {
		t.Errorf("RiemannRochBasis = (%v, %v), want (nil, error wrapping ErrRiemannRochUncertified)", sp, err)
	}

	// IsPrincipal of the non-principal class T = P - R: no exact route, so the legacy path runs; an
	// inexact span that verifies no generator is UNDECIDED (an error), never "false".
	got, err := IsPrincipal(DT, basis)
	if err == nil {
		t.Errorf("IsPrincipal(P - R) with Hess failing = (%v, nil): an inexact span must not become a verdict", got)
	}
	// ... and the generator search draws no negative conclusion either.
	if g, ok, decided, err := principalDivisorGeneratorExact(basis, DT); err != nil || ok || decided || g != nil {
		t.Errorf("principalDivisorGeneratorExact(P - R) with Hess failing = (%v, ok=%v, decided=%v, %v), want (nil, false, false, nil)", g, ok, decided, err)
	}
}

// y^3 = x^3 + 1: the exact public API agrees with the internal route on every divisor of the
// cubic table, and the class dimensions are the Riemann-Roch ones (g = 1).
func TestPublicRiemannRochCertifiesDegree3ThroughHess(t *testing.T) {
	basis := hessRadicalBasis(t, 3, polyFromCoeffs(map[int]int64{3: 1, 0: 1}))
	ext := basis.Extension
	places := hessCubicPlaces(t, ext)
	for _, tc := range []struct {
		d    map[string]int
		want int
	}{
		{map[string]int{}, 1},
		{map[string]int{"R": 1}, 1},
		{map[string]int{"P": 1, "Q": 1}, 2},
		{map[string]int{"S": 2}, 4},
		{map[string]int{"P": 1, "R": -1}, 0},
		{map[string]int{"P": 3, "R": -3}, 1},
		{map[string]int{"P": -1}, 0},
	} {
		D := hessCubicClassDivisor(ext, places, tc.d)
		for name, fn := range map[string]func(*Divisor, *IntegralBasis) ([]*AlgebraicFunction, error){
			"RiemannRochBasis":        RiemannRochBasis,
			"RiemannRochBasisGeneral": RiemannRochBasisGeneral,
		} {
			sp, err := fn(D, basis)
			if err != nil {
				t.Errorf("%s(%v): %v", name, tc.d, err)
				continue
			}
			if sp == nil || len(sp) != tc.want {
				t.Errorf("%s(%v): dim %d (nil=%v), want %d (an empty slice is the proof L(D) = {0})", name, tc.d, len(sp), sp == nil, tc.want)
			}
		}
		ib, exact, err := riemannRochBasisGeneralExact(D, basis)
		if err != nil || !exact || len(ib) != tc.want {
			t.Errorf("riemannRochBasisGeneralExact(%v) = (dim %d, exact=%v, %v), want (%d, true, nil)", tc.d, len(ib), exact, err, tc.want)
		}
	}
}

// ---------------------------------------------------------------------------------------
// residueDivisorFromIdeal reads only the NORM, so Place{prime, BranchIdx 0} is unambiguous only
// over a prime with ONE place. Once the Riemann-Roch span became exact (so the generator of the
// guessed single place is found instead of lost), the guess became visible: the log part of
// 1/(x-1) on y^2 = x^3 came back as log(1 - y/x), the logarithm of P+ - inf alone, for an
// integrand whose residue divisor is P+ + P- - 2 inf (TestIntegrateLogPart_DivisorPrincipal).
// A prime KNOWN to have several places is now skipped (a decline); a single-place prime keeps
// BranchIdx 0.
// ---------------------------------------------------------------------------------------

func TestPrimeKnownToHaveSeveralPlaces(t *testing.T) {
	cusp := hessRadicalBasis(t, 2, polyFromCoeffs(map[int]int64{3: 1})).Extension         // y^2 = x^3
	cube := hessRadicalBasis(t, 3, polyFromCoeffs(map[int]int64{1: 1})).Extension         // y^3 = x
	fermat := hessRadicalBasis(t, 3, polyFromCoeffs(map[int]int64{3: 1, 0: 1})).Extension // y^3 = x^3 + 1
	for _, tc := range []struct {
		name  string
		ext   *AlgebraicExtension
		prime *polynomial.PolyOverField
		want  bool
	}{
		{"y^2=x^3 over x-1 (y = +-1)", cusp, linearPrime("x", 1), true},
		{"y^2=x^3 over x (the cusp, one ramified place)", cusp, linearPrime("x", 0), false},
		{"y^3=x over x-1 (rational place and a degree-2 place)", cube, linearPrime("x", 1), true},
		{"y^3=x over x (totally ramified)", cube, linearPrime("x", 0), false},
		{"y^3=x over x^2+x+1 (one place of degree 6)", cube, hessPolyPrime(map[int]int64{2: 1, 1: 1, 0: 1}), false},
		{"y^3=x^3+1 over x (rational place and a degree-2 place)", fermat, linearPrime("x", 0), true},
		{"y^3=x^3+1 over x+1 (totally ramified)", fermat, linearPrime("x", -1), false},
	} {
		if got := primeKnownToHaveSeveralPlaces(tc.ext, tc.prime); got != tc.want {
			t.Errorf("%s: primeKnownToHaveSeveralPlaces = %v, want %v", tc.name, got, tc.want)
		}
	}
}

// ---------------------------------------------------------------------------------------
// The O(1) genus-0 shortcut of IsPrincipal (degree >= 3): certified genus 0 over the exact constant
// field Q plus the WEIGHTED degree. Pic^0 is trivial there (Hess Thm 9.4, l = 1, g = 0), so the
// weighted degree decides. It must agree with the exact lattice route on every divisor, and must
// not fire on a curve whose genus is not certified 0.
// ---------------------------------------------------------------------------------------

func TestCertifiedGenus0(t *testing.T) {
	for _, tc := range []struct {
		name string
		n    int
		f    map[int]int64
		want bool
	}{
		{"y^3=x", 3, map[int]int64{1: 1}, true},
		{"y^4=x", 4, map[int]int64{1: 1}, true},
		{"y^2=x^2+1 (conic)", 2, map[int]int64{2: 1, 0: 1}, true},
		{"y^3=x^3+1 (genus 1)", 3, map[int]int64{3: 1, 0: 1}, false},
		{"y^3=x^4-1 (genus 3)", 3, map[int]int64{4: 1, 0: -1}, false},
	} {
		basis := hessRadicalBasis(t, tc.n, polyFromCoeffs(tc.f))
		if got := hessCertifiedGenus0(basis.Extension); got != tc.want {
			t.Errorf("%s: hessCertifiedGenus0 = %v, want %v", tc.name, got, tc.want)
		}
	}
	// A non-radical model: the genus is not certified, so the shortcut must not apply.
	minPoly := polynomial.NewPolyOverFieldMonomial("y", polynomial.NewRationalOne(), 3).
		Add(polynomial.NewPolyOverFieldMonomial("y", hessXPowRF(1, 1), 1)).
		Add(polynomial.NewPolyOverFieldConst(hessXPowRF(1, 1)))
	if hessCertifiedGenus0(hessExtFromPOF(minPoly)) {
		t.Errorf("a non-radical model must not be certified genus 0")
	}
}

func TestIsPrincipalGenus0ShortcutAgreesWithExactLattice(t *testing.T) {
	for _, n := range []int{3, 4, 5} {
		basis := hessRadicalBasis(t, n, polyFromCoeffs(map[int]int64{1: 1}))
		ext := basis.Extension
		if !hessCertifiedGenus0(ext) {
			t.Fatalf("y^%d = x must be certified genus 0", n)
		}
		ipow := func(b int64) int64 {
			r := int64(1)
			for i := 0; i < n; i++ {
				r *= b
			}
			return r
		}
		places := map[string]Place{
			"Q0":  hessFinitePlace(linearPrime("x", 0), 0),
			"INF": {Kind: PlaceInfinite, BranchIdx: 0},
			"P1":  hessFinitePlace(linearPrime("x", ipow(1)), hessRationalBranchIdx(t, ext, ipow(1), 1)),
			"P2":  hessFinitePlace(linearPrime("x", ipow(2)), hessRationalBranchIdx(t, ext, ipow(2), 2)),
			"S":   hessFinitePlace(hessPolyPrime(map[int]int64{2: 1, 0: -2}), 0),
		}
		weight := map[string]int{"Q0": 1, "INF": 1, "P1": 1, "P2": 1, "S": 2 * n}
		cases := []map[string]int{
			{"Q0": 1, "P1": -1},
			{"Q0": 2 * n, "S": -1},
			{"S": 1, "Q0": -1},
			{"S": 1, "Q0": -2 * n},
			{"P1": 3, "P2": -1, "INF": -2},
			{"P1": 1},
			{"INF": 1, "Q0": -1},
			{"INF": 2, "P2": 1, "P1": -3},
		}
		for _, c := range cases {
			D := NewDivisor(ext)
			wd := 0
			for name, k := range c {
				D.AddPlace(places[name], k)
				wd += k * weight[name]
			}
			// shortcut
			if got, ok := hessWeightedDegree(D, basis); !ok || got != wd {
				t.Errorf("y^%d %v: hessWeightedDegree = (%d, %v), want %d", n, c, got, ok, wd)
			}
			fast, err := IsPrincipal(D, basis)
			if err != nil {
				t.Errorf("y^%d %v: IsPrincipal: %v", n, c, err)
				continue
			}
			if fast != (wd == 0) {
				t.Errorf("y^%d %v: IsPrincipal = %v, want %v (weighted degree %d)", n, c, fast, wd == 0, wd)
			}
			// the exact lattice route must give the same verdict
			slow, decided, err := isPrincipalByExactSpace(D.Neg(), basis)
			if err != nil || !decided {
				t.Errorf("y^%d %v: exact route: decided=%v err=%v", n, c, decided, err)
				continue
			}
			if slow != fast {
				t.Errorf("y^%d %v: shortcut %v but the exact lattice route says %v", n, c, fast, slow)
			}
		}
	}
	// A genus-1 curve never takes the shortcut.
	b1 := hessRadicalBasis(t, 3, polyFromCoeffs(map[int]int64{3: 1, 0: 1}))
	if hessCertifiedGenus0(b1.Extension) {
		t.Errorf("y^3 = x^3+1 must not be certified genus 0")
	}
}

// The memo returns the very same result for the same divisor on the same basis, memoizes a decline,
// and never memoizes across divisors.
func TestHessComputeMemo(t *testing.T) {
	basis := hessRadicalBasis(t, 3, polyFromCoeffs(map[int]int64{3: 1, 0: 1}))
	ext := basis.Extension
	places := hessCubicPlaces(t, ext)
	D1 := hessCubicClassDivisor(ext, places, map[string]int{"P": 3, "R": -3})
	r1, _, err1 := hessRiemannRochCompute(D1, basis)
	r2, _, err2 := hessRiemannRochCompute(D1, basis)
	if err1 != nil || err2 != nil || r1 == nil || r1 != r2 {
		t.Fatalf("repeat call: same result expected (%p %p, %v %v)", r1, r2, err1, err2)
	}
	// A different spelling of the same divisor (scaled prime) hits the same entry.
	scaled := NewDivisor(ext)
	scaled.AddPlace(Place{Kind: PlaceFinite, Prime: hessPolyPrime(map[int]int64{1: 2}), BranchIdx: places["P"].BranchIdx}, 3)
	scaled.AddPlace(places["R"], -3)
	r3, _, _ := hessRiemannRochCompute(scaled, basis)
	if r3 != r1 {
		t.Errorf("a scaled prime must hit the same memo entry")
	}
	D2 := hessCubicClassDivisor(ext, places, map[string]int{"P": 1, "R": -1})
	r4, _, _ := hessRiemannRochCompute(D2, basis)
	if r4 == nil || r4 == r1 || len(r4.space) != 0 || len(r1.space) != 1 {
		t.Errorf("distinct divisors must give distinct results (dims %d, %d)", len(r1.space), len(r4.space))
	}
	// A decline is memoized too.
	bad := mustDivisor(ext, func(d *Divisor) { d.AddPlace(hessFinitePlace(linearPrime("x", 2), 9), 1) })
	_, reason1, _ := hessRiemannRochCompute(bad, basis)
	_, reason2, _ := hessRiemannRochCompute(bad, basis)
	if reason1 == "" || reason1 != reason2 {
		t.Errorf("declines must repeat: %q vs %q", reason1, reason2)
	}
}

// TestDegreeFirstGeneratorSearchAgreesWithExactSpace pins principalDivisorGeneratorExact against the
// EXACT Riemann-Roch space of the divisor it answers about: the CERTIFIED balance
// D_bal = D - deg(D) O of the caller's divisor (certifiedBalance; Ferratica-pso4). The 2uww
// version of this test balanced the way the old search did -- divisorWeightedDegree counts a place
// by the degree of its PRIME, so a place of residue degree > 1 left the target with a nonzero true
// degree -- and pinned the verdicts about that misweighted target ("decided, no generator"), which
// were statements about a divisor the caller never passed: case 0, U - 3 P - 3 Q, has true degree
// 6 - 6 = 0 and was answered from the target U - 3 P - 3 Q + 4 R of degree 4. With the certified
// balance the target has degree 0, the exact space has dimension <= 1, and the search must agree
// with it exactly: found iff L(-D_bal) != {0}, decided, and a found generator is confirmed by the
// exact generator check. Where no certified balance exists (InfinitePlace not of certified degree
// 1), nothing negative may be decided.
func TestDegreeFirstGeneratorSearchAgreesWithExactSpace(t *testing.T) {
	basis := hessRadicalBasis(t, 3, polyFromCoeffs(map[int]int64{3: 1, 0: 1}))
	ext := basis.Extension
	if g := Genus(basis); g != 1 {
		t.Fatalf("Genus = %d, want 1", g)
	}
	places := hessCubicPlaces(t, ext)
	cases := []map[string]int{
		{"U": 1, "P": -3, "Q": -3}, // raw -5, misweighted: balanced target keeps a nonzero true degree
		{"U": 1, "P": -1},          // true degree 5 > 0
		{"P": 1, "Q": 1, "R": -3},  // true degree -1 < 0
		{"S": 2, "P": -1},          // ramified place S of weighted degree 2
		{"U": -1, "P": 2, "Q": 1},  // true degree -3
		{"S": 1, "P": -1, "Q": -1}, // weighted degree 0 and raw -1: balanced raw-wise, true degree 1 afterwards
		{"U": 2, "P": -6, "Q": -6}, // misweighted
		{"U": -2, "P": 3, "Q": 3},  // misweighted, opposite sign
		{"U": 1, "S": 1, "P": -4},  // mixed
		{"R": 2, "P": -1, "Q": -1}, // weighted degree 0: goes to the lattice, not the exit
		{"P": 1, "Q": -1},          // weighted degree 0
		{"S": 1, "R": 1, "P": -1, "Q": -1},
	}
	balancedCases := 0
	for ci, d := range cases {
		D := hessCubicClassDivisor(ext, places, d)
		bal, shift, okB := certifiedBalance(normalizeDivisorPrimes(D), basis)
		gen, found, decided, err := principalDivisorGeneratorExact(basis, D)
		if err != nil {
			t.Fatalf("case %d %v: %v", ci, d, err)
		}
		if !okB {
			if decided && !found {
				t.Errorf("case %d %v: no certified balance, but the search decided 'not principal'", ci, d)
			}
			continue
		}
		balancedCases++
		if wd, ok := certifiedDivisorDegree(bal, basis); !ok || wd != 0 {
			t.Fatalf("case %d %v: balanced target has certified degree %d ok=%v (shift %d)", ci, d, wd, ok, shift)
		}
		space, exact, serr := riemannRochBasisGeneralExact(bal.Neg(), basis)
		if serr != nil || !exact {
			t.Fatalf("case %d %v: exact space unavailable: exact=%v err=%v", ci, d, exact, serr)
		}
		if len(space) > 1 {
			t.Fatalf("case %d %v: dim L(-D_bal) = %d > 1 for a degree-0 divisor", ci, d, len(space))
		}
		truth := len(space) == 1
		if !decided || found != truth {
			t.Errorf("case %d %v: found=%v decided=%v, but dim L(-D_bal) = %d", ci, d, found, decided, len(space))
		}
		if found {
			if eq, dec, why := exactGeneratorDivisorCheck(gen, bal, basis); !dec || !eq {
				t.Errorf("case %d %v: generator not confirmed exactly against D_bal (decided %v, %s)", ci, d, dec, why)
			}
		}
	}
	if balancedCases == 0 {
		t.Fatalf("no case had a certified balance")
	}
}
