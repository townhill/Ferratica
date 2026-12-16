// divisor_class_atoj_test.go
//
// Ferratica-atoj / Ferratica-pso4: every DECIDED principality, zero-class and
// torsion verdict follows from CERTIFIED facts only (principal_certified.go). The certified routes
// are:
//
//	(i)   degree != 0 => not principal (Stichtenoth, Algebraic Function Fields and Codes, 2nd ed.,
//	      Thm 1.4.11, p.19) with a CERTIFIED degree, or certified bounds deg p <= deg P <= n deg p
//	      (Def 3.1.5, p.71, and the Fundamental Equality Thm 3.1.11, p.74) that exclude 0;
//	(ii)  certified genus 0 (Cor 3.7.4, p.123, Thm 3.6.3, p.114) and certified degree 0 =>
//	      principal (Riemann-Roch, Thm 1.5.15, p.30);
//	(iii) an exact Riemann-Roch space (Hess, or the hyperelliptic solver);
//	(iv)  a generator whose divisor is verified EXACTLY at every place.
//
// Each counterexample below was a WRONG decided verdict before; the answer must now be correct or
// undecided, never wrong. The sweeps are exhaustive over small coefficient boxes and assert ZERO
// wrong decided verdicts; their decided/undecided counts are logged.
package algebraic

import (
	"errors"
	"math/big"
	"testing"

	"ferratica/polynomial"
)

// atojModelBasis builds the integral basis of sum_j coeffs[j](x) y^j = 0 (monic in y).
func atojModelBasis(t *testing.T, coeffs map[int]*polynomial.PolyMV) *IntegralBasis {
	t.Helper()
	minPoly := polynomial.NewPolyOverFieldZero()
	for e, c := range coeffs {
		minPoly = minPoly.Add(polynomial.NewPolyOverFieldMonomial("y",
			polynomial.NewRationalFunc(c, polynomial.NewPolyConst(big.NewRat(1, 1))), e))
	}
	ext := NewAlgebraicExtension(minPoly, "x", "y")
	basis, err := ComputeIntegralBasisGeneral(ext)
	if err != nil {
		t.Fatalf("ComputeIntegralBasisGeneral: %v", err)
	}
	return basis
}

func atojConst(c int64) *polynomial.PolyMV { return polynomial.NewPolyConst(big.NewRat(c, 1)) }

func atojDivisor(ext *AlgebraicExtension, places []Place, coeffs []int) *Divisor {
	d := NewDivisor(ext)
	for i, p := range places {
		d.AddPlace(p, coeffs[i])
	}
	return d
}

func atojInf(i int) Place { return Place{Kind: PlaceInfinite, BranchIdx: i} }

// atojSweep runs IsPrincipal over every coefficient vector in [-r, r]^len(places) and compares
// each DECIDED verdict with truth(coeffs) (ok = false: no truth, skipped). It fails on any wrong
// decided verdict and logs the counts.
func atojSweep(t *testing.T, label string, basis *IntegralBasis, places []Place, r int,
	truth func(coeffs []int, D *Divisor) (principal bool, ok bool)) (decided, undecided, wrong, skipped int) {
	t.Helper()
	ext := basis.Extension
	coeffs := make([]int, len(places))
	for i := range coeffs {
		coeffs[i] = -r
	}
	for {
		allZero := true
		for _, c := range coeffs {
			if c != 0 {
				allZero = false
			}
		}
		if !allZero {
			D := atojDivisor(ext, places, coeffs)
			want, haveTruth := truth(coeffs, D)
			got, err := IsPrincipal(D, basis)
			switch {
			case !haveTruth:
				skipped++
			case err != nil:
				undecided++
			case got != want:
				wrong++
				if wrong <= 10 {
					t.Errorf("%s: %v: IsPrincipal = %v, truth %v", label, coeffs, got, want)
				}
			default:
				decided++
			}
		}
		i := 0
		for i < len(coeffs) {
			coeffs[i]++
			if coeffs[i] <= r {
				break
			}
			coeffs[i] = -r
			i++
		}
		if i == len(coeffs) {
			break
		}
	}
	t.Logf("%s: decided %d, undecided %d, WRONG %d, skipped (no truth) %d", label, decided, undecided, wrong, skipped)
	return
}

// weightedTruthGenus0 is the truth on a genus-0 curve over Q: principal iff sum c_i deg P_i = 0.
func weightedTruthGenus0(degs []int) func([]int, *Divisor) (bool, bool) {
	return func(coeffs []int, _ *Divisor) (bool, bool) {
		s := 0
		for i, c := range coeffs {
			s += c * degs[i]
		}
		return s == 0, true
	}
}

// ---------------------------------------------------------------------------------------
// The round-2 counterexamples: each was a decided TRUE for a non-principal divisor.
// ---------------------------------------------------------------------------------------

func TestAtojIsPrincipalCounterexamples(t *testing.T) {
	x := polyFromCoeffs(map[int]int64{1: 1})
	xP := func(a int64) *polynomial.PolyOverField { return linearPrime("x", a) }
	cases := []struct {
		name   string
		basis  *IntegralBasis
		places []Place
		coeffs []int
		// trueDeg is the degree under the reading of every name (Place{x,1} on y^3 = x + 1 is the
		// degree-2 place over x); every case has a nonzero degree, so none is principal.
		trueDeg int
	}{
		// R totally ramified over x (Eisenstein, Prop 3.1.15): deg R = 1.
		{"y^3+xy+x: -3R", atojModelBasis(t, map[int]*polynomial.PolyMV{3: atojConst(1), 1: x, 0: x}),
			[]Place{hessFinitePlace(xP(0), 0)}, []int{-3}, -3},
		{"y^3+xy+x: -6R", atojModelBasis(t, map[int]*polynomial.PolyMV{3: atojConst(1), 1: x, 0: x}),
			[]Place{hessFinitePlace(xP(0), 0)}, []int{-6}, -6},
		{"y^3=x+1: -P1 - 2 Place{x,1}", hessRadicalBasis(t, 3, polyFromCoeffs(map[int]int64{1: 1, 0: 1})),
			[]Place{hessFinitePlace(xP(0), 0), hessFinitePlace(xP(0), 1)}, []int{-1, -2}, -5},
		{"y^2=x^4+x^2: -P+ - P-", buildHyperellipticBasis(t, polyFromCoeffs(map[int]int64{4: 1, 2: 1})),
			[]Place{hessFinitePlace(xP(0), 0), hessFinitePlace(xP(0), 1)}, []int{-1, -1}, -2},
		{"y^2=x^3+x^2: -P0 - P1", buildHyperellipticBasis(t, polyFromCoeffs(map[int]int64{3: 1, 2: 1})),
			[]Place{hessFinitePlace(xP(0), 0), hessFinitePlace(xP(0), 1)}, []int{-1, -1}, -2},
		{"y^3+y^2=x: -2 Place{x,0} - Place{x,1}", atojModelBasis(t, map[int]*polynomial.PolyMV{3: atojConst(1), 2: atojConst(1), 0: x.Neg()}),
			[]Place{hessFinitePlace(xP(0), 0), hessFinitePlace(xP(0), 1)}, []int{-2, -1}, -3},
	}
	for _, c := range cases {
		D := atojDivisor(c.basis.Extension, c.places, c.coeffs)
		got, err := IsPrincipal(D, c.basis)
		if err == nil && got {
			t.Errorf("%s: IsPrincipal = true; the divisor has degree %d", c.name, c.trueDeg)
		}
		t.Logf("%s: IsPrincipal = %v, err = %v", c.name, got, err)
		// FindGenerator and the bound test must not produce a generator either.
		if f, ok, ferr := FindGenerator(D, c.basis); ok {
			t.Errorf("%s: FindGenerator returned %v (err %v)", c.name, f, ferr)
		}
		if f, ok, perr := PrincipalDivisorTestWithBound(D, c.basis); ok {
			t.Errorf("%s: PrincipalDivisorTestWithBound returned %v (err %v)", c.name, f, perr)
		}
	}
}

// The extensions of certifiedPlaceDegree: the generalized Eisenstein place of a non-radical model
// (Stichtenoth Prop 3.1.15 (1), p.76) and the rational places of a complete Puiseux set.
func TestAtojCertifiedPlaceDegreeExtensions(t *testing.T) {
	x := polyFromCoeffs(map[int]int64{1: 1})
	b := atojModelBasis(t, map[int]*polynomial.PolyMV{3: atojConst(1), 1: x, 0: x})
	if d, ok := certifiedPlaceDegree(b, hessFinitePlace(linearPrime("x", 0), 0)); !ok || d != 1 {
		t.Errorf("y^3+xy+x: Eisenstein place over x: degree %d ok=%v, want 1", d, ok)
	}
	if _, ok := certifiedPlaceDegree(b, hessFinitePlace(linearPrime("x", 0), 1)); ok {
		t.Errorf("y^3+xy+x: BranchIdx 1 over an Eisenstein prime (a single place) was certified")
	}
	// y^3 + x^2 y + x^2: v_x(a_0) = 2, gcd(3, 2) = 1, v_x(a_1) = 2 >= 2: Eisenstein, degree 1.
	x2 := polyFromCoeffs(map[int]int64{2: 1})
	b2 := atojModelBasis(t, map[int]*polynomial.PolyMV{3: atojConst(1), 1: x2, 0: x2})
	if d, ok := certifiedPlaceDegree(b2, hessFinitePlace(linearPrime("x", 0), 0)); !ok || d != 1 {
		t.Errorf("y^3+x^2y+x^2: generalized Eisenstein place: degree %d ok=%v, want 1", d, ok)
	}
	// y^3 + x y + x^2: v_x(a_1) = 1 < v_x(a_0) = 2: NOT Eisenstein (the places over x are the
	// branches y ~ -x and y^2 ~ -x, of ramification 1 and 2) -- nothing may be claimed from
	// Prop 3.1.15 there.
	b3 := atojModelBasis(t, map[int]*polynomial.PolyMV{3: atojConst(1), 1: x, 0: x2})
	model3, _ := hessFiniteModel(b3.Extension)
	if hessModelEisensteinAt(model3, hzFromInts(0, 1)) {
		t.Errorf("y^3+xy+x^2 reported Eisenstein at x")
	}
	// Complete Puiseux set over x on y^2 = x^4 + x^2: y = +-x(1 + ...), both rational.
	b4 := buildHyperellipticBasis(t, polyFromCoeffs(map[int]int64{4: 1, 2: 1}))
	for i := 0; i < 2; i++ {
		if d, ok := certifiedPlaceDegree(b4, hessFinitePlace(linearPrime("x", 0), i)); !ok || d != 1 {
			t.Errorf("y^2=x^4+x^2: Place{x,%d}: degree %d ok=%v, want 1", i, d, ok)
		}
	}
	if _, ok := certifiedPlaceDegree(b4, hessFinitePlace(linearPrime("x", 0), 2)); ok {
		t.Errorf("y^2=x^4+x^2: Place{x,2} certified over a prime with two places")
	}
	// y^3 + y^2 = x over x: the historic enumeration found only the ramified branch
	// y ~ x^(1/2) (sum e = 2 < 3) and certified nothing. The Newton polygon of the model certifies
	// both places (Ferratica-0y53q.7): the segment (0,1)-(2,0) with chi = c - 1 (the
	// ramified place, e = 2, kept at its historic index 0) and the horizontal segment with
	// chi = c + 1 (y = -1, appended at index 1), each of degree 1.
	b5 := atojModelBasis(t, map[int]*polynomial.PolyMV{3: atojConst(1), 2: atojConst(1), 0: x.Neg()})
	for i := 0; i < 2; i++ {
		if d, ok := certifiedPlaceDegree(b5, hessFinitePlace(linearPrime("x", 0), i)); !ok || d != 1 {
			t.Errorf("y^3+y^2=x: Place{x,%d}: certified degree %d ok=%v, want 1", i, d, ok)
		}
	}
	if _, ok := certifiedPlaceDegree(b5, hessFinitePlace(linearPrime("x", 0), 2)); ok {
		t.Errorf("y^3+y^2=x: Place{x,2} certified over a prime with two places")
	}
	D := atojDivisor(b5.Extension, []Place{hessFinitePlace(linearPrime("x", 0), 0), hessFinitePlace(linearPrime("x", 0), 1)}, []int{2, 1})
	if lo, hi, ok := certifiedDegreeBounds(D, b5); !ok || lo != 3 || hi != 3 {
		t.Errorf("y^3+y^2=x: bounds of 2 P0 + P1 = [%d, %d] ok=%v, want the certified [3, 3]", lo, hi, ok)
	}
	if !certifiedDegreeNonzero(D, b5) {
		t.Errorf("y^3+y^2=x: 2 P0 + P1 not certified nonzero")
	}
	// An INCOMPLETE place set still certifies nothing, and the bounds fall back to
	// deg p <= deg P <= n deg p: Place{x,0} on (y - x)^2 = x^4 (2 + x), whose residual polynomial
	// (c - 1)^2 is not separated at first order (true degree 2).
	b6 := r4RepeatedEdgeQuadratic(t)
	if d, ok := certifiedPlaceDegree(b6, hessFinitePlace(linearPrime("x", 0), 0)); ok {
		t.Errorf("(y-x)^2=x^4(2+x): Place{x,0} certified (degree %d) from an incomplete place set", d)
	}
	D6 := atojDivisor(b6.Extension, []Place{hessFinitePlace(linearPrime("x", 0), 0)}, []int{2})
	if lo, hi, ok := certifiedDegreeBounds(D6, b6); !ok || lo != 2 || hi != 4 {
		t.Errorf("(y-x)^2=x^4(2+x): bounds of 2 P0 = [%d, %d] ok=%v, want [2, 4]", lo, hi, ok)
	}
	mixed := atojDivisor(b6.Extension, []Place{hessFinitePlace(linearPrime("x", 0), 0), atojInf(0)}, []int{1, -1})
	if certifiedDegreeNonzero(mixed, b6) {
		if d, ok := certifiedDivisorDegree(mixed, b6); !ok || d == 0 {
			t.Errorf("(y-x)^2=x^4(2+x): P0 - INF certified nonzero without a certified degree")
		}
	}
}

// ---------------------------------------------------------------------------------------
// Exhaustive sweeps.
// ---------------------------------------------------------------------------------------

// y^2 = x^4 + x^2 = x^2 (x^2 + 1) has genus 0 (certified: Cor 3.7.4 through the simple factor
// x^2 + 1), so the truth is "degree == 0". Places: P+, P- over x (degree 1), R over x^2 + 1
// (ramified, degree 2), INF0, INF1 (y ~ +-x^2, degree 1). HEAD answered 207 of 2749 wrong, round 2
// 14 of 145 (all TRUE).
func TestAtojPrincipalSweepY2X4PlusX2(t *testing.T) {
	basis := buildHyperellipticBasis(t, polyFromCoeffs(map[int]int64{4: 1, 2: 1}))
	if !hessCertifiedGenus0(basis.Extension) {
		t.Fatalf("y^2 = x^4 + x^2 must be certified genus 0")
	}
	places := []Place{
		hessFinitePlace(linearPrime("x", 0), 0), hessFinitePlace(linearPrime("x", 0), 1),
		hessFinitePlace(quadraticPrime("x", 1), 0), atojInf(0), atojInf(1),
	}
	_, _, wrong, _ := atojSweep(t, "y^2=x^4+x^2", basis, places, 2, weightedTruthGenus0([]int{1, 1, 2, 1, 1}))
	if wrong != 0 {
		t.Fatalf("%d wrong decided verdicts", wrong)
	}
}

// y^2 = x^3 + x^2 = x^2 (x + 1), genus 0: P0, P1 over x (the node's two branches), Q over x + 1,
// INF (one ramified place); every place has degree 1.
func TestAtojPrincipalSweepY2X3PlusX2(t *testing.T) {
	basis := buildHyperellipticBasis(t, polyFromCoeffs(map[int]int64{3: 1, 2: 1}))
	if !hessCertifiedGenus0(basis.Extension) {
		t.Fatalf("y^2 = x^3 + x^2 must be certified genus 0")
	}
	places := []Place{
		hessFinitePlace(linearPrime("x", 0), 0), hessFinitePlace(linearPrime("x", 0), 1),
		hessFinitePlace(linearPrime("x", -1), 0), atojInf(0),
	}
	_, _, wrong, _ := atojSweep(t, "y^2=x^3+x^2", basis, places, 2, weightedTruthGenus0([]int{1, 1, 1, 1}))
	if wrong != 0 {
		t.Fatalf("%d wrong decided verdicts", wrong)
	}
}

// y^3 = x + 1, genus 0: R over x + 1 (totally ramified, degree 1), P1 = Place{x,0} (y = 1,
// degree 1), A = Place{x,1} -- the degree-2 place over x (y^2 + y + 1), a name the repo could not
// resolve until the Newton-certified place sets listed it (Ferratica-0y53q.7), S3 over
// x - 1 (y^3 = 2: inert, degree 3), INF (totally ramified, degree 1).
func TestAtojPrincipalSweepY3XPlus1(t *testing.T) {
	basis := hessRadicalBasis(t, 3, polyFromCoeffs(map[int]int64{1: 1, 0: 1}))
	if !hessCertifiedGenus0(basis.Extension) {
		t.Fatalf("y^3 = x + 1 must be certified genus 0")
	}
	places := []Place{
		hessFinitePlace(linearPrime("x", -1), 0), hessFinitePlace(linearPrime("x", 0), 0),
		hessFinitePlace(linearPrime("x", 0), 1), hessFinitePlace(linearPrime("x", 1), 0), atojInf(0),
	}
	for i, want := range []int{1, 1, 2, 3, 1} {
		d, ok := certifiedPlaceDegree(basis, places[i])
		if !ok || d != want {
			t.Fatalf("place %d: certified degree %d ok=%v, want %d", i, d, ok, want)
		}
	}
	_, _, wrong, _ := atojSweep(t, "y^3=x+1", basis, places, 2, weightedTruthGenus0([]int{1, 1, 2, 3, 1}))
	if wrong != 0 {
		t.Fatalf("%d wrong decided verdicts", wrong)
	}
}

// The Fermat cubic y^3 = 1 - x^3 (genus 1). Places: P1 over x - 1 (totally ramified, degree 1),
// Q3 over x^2 + x + 1 (totally ramified, degree 2), P2 = (0, 1) over x (degree 1), R over x - 2
// (y^3 = -7: inert, degree 3), INF0 (degree 1) and INF1 (degree 2) at infinity. The truth is an
// EXACT Hess L(-D) (riemannRochExactSpace) where Hess supports D; the rest is skipped.
func TestAtojPrincipalSweepFermatHessTruth(t *testing.T) {
	basis := hessRadicalBasis(t, 3, polyFromCoeffs(map[int]int64{3: -1, 0: 1}))
	ext := basis.Extension
	P2 := hessFinitePlace(linearPrime("x", 0), hessRationalBranchIdx(t, ext, 0, 1))
	places := []Place{
		hessFinitePlace(linearPrime("x", 1), 0), hessFinitePlace(hessPolyPrime(map[int]int64{2: 1, 1: 1, 0: 1}), 0),
		P2, hessFinitePlace(linearPrime("x", 2), 0), atojInf(0), atojInf(1),
	}
	for i, want := range []int{1, 2, 1, 3, 1, 2} {
		if d, ok := certifiedPlaceDegree(basis, places[i]); !ok || d != want {
			t.Fatalf("place %d: certified degree %d ok=%v, want %d", i, d, ok, want)
		}
	}
	truth := func(_ []int, D *Divisor) (bool, bool) {
		space, wd, ok, _, err := riemannRochExactSpace(D.Neg(), basis)
		if err != nil || !ok {
			return false, false
		}
		return wd == 0 && len(space) == 1, true
	}
	decided, _, wrong, _ := atojSweep(t, "y^3=1-x^3", basis, places, 1, truth)
	if wrong != 0 {
		t.Fatalf("%d wrong decided verdicts", wrong)
	}
	if decided == 0 {
		t.Fatalf("no decided verdict at all on the Fermat cubic")
	}
}

// ---------------------------------------------------------------------------------------
// Divisor classes: certified normalization (B), and the torsion path.
// ---------------------------------------------------------------------------------------

func atojFermat(t *testing.T) (basis *IntegralBasis, P1, Q3, P2, R Place) {
	t.Helper()
	basis = hessRadicalBasis(t, 3, polyFromCoeffs(map[int]int64{3: -1, 0: 1}))
	P1 = hessFinitePlace(linearPrime("x", 1), 0)
	Q3 = hessFinitePlace(hessPolyPrime(map[int]int64{2: 1, 1: 1, 0: 1}), 0)
	P2 = hessFinitePlace(linearPrime("x", 0), hessRationalBranchIdx(t, basis.Extension, 0, 1))
	R = hessFinitePlace(linearPrime("x", 2), 0)
	return
}

// The round-2 normalization used the raw D.Degree() at InfinitePlace: for these PRINCIPAL divisors
// (raw degree != 0, true degree 0) it built a representative of nonzero true degree and IsZero
// answered a decided false.
func TestAtojDivisorClassNormalization(t *testing.T) {
	basis, P1, Q3, P2, R := atojFermat(t)
	ext := basis.Extension
	b2 := buildHyperellipticBasis(t, polyFromCoeffs(map[int]int64{4: 1, 0: 3}))
	cases := []struct {
		name  string
		basis *IntegralBasis
		D     *Divisor
	}{
		{"y^3=1-x^3: Q3 - 2 P1 = div(y/(x-1))", basis, atojDivisor(ext, []Place{Q3, P1}, []int{1, -2})},
		{"y^3=1-x^3: R - 3 P2 = div((x-2)/(y-1))", basis, atojDivisor(ext, []Place{R, P2}, []int{1, -3})},
		{"y^2=x^4+3: Place{x,0} - INF0 - INF1 = div(x)", b2,
			atojDivisor(b2.Extension, []Place{hessFinitePlace(linearPrime("x", 0), 0), atojInf(0), atojInf(1)}, []int{1, -1, -1})},
	}
	for _, c := range cases {
		dc := NewDivisorClass(c.D, c.basis)
		if !dc.IsNormalized() {
			t.Errorf("%s: class not normalized although its degree (0) is certified", c.name)
		}
		if wd, ok := certifiedDivisorDegree(dc.Representative, c.basis); !ok || wd != 0 {
			t.Errorf("%s: representative has certified degree %d ok=%v, want 0", c.name, wd, ok)
		}
		z, err := dc.IsZero(c.basis)
		if err == nil && !z {
			t.Errorf("%s: IsZero = false (decided) for a principal divisor", c.name)
		}
		t.Logf("%s: IsZero = %v, err = %v", c.name, z, err)
		if ord, oerr := dc.Order(c.basis, 4); oerr == nil && ord != 1 {
			t.Errorf("%s: Order = %d, want 1", c.name, ord)
		}
		if gen, ok, gerr := PrincipalDivisorTestWithBound(c.D, c.basis); gerr == nil && !ok {
			t.Errorf("%s: PrincipalDivisorTestWithBound decided not principal", c.name)
		} else if ok && gen != nil {
			if eq, dec, why := exactGeneratorDivisorCheck(gen, c.D, c.basis); dec && !eq {
				t.Errorf("%s: the returned generator %v is refuted by the exact check (%s)", c.name, gen, why)
			}
		}
	}

	// Balancing with the certified degree onto a certified degree-1 place: Q3 has degree 2, INF0
	// degree 1, so [Q3] is represented by Q3 - 2 INF0 (degree 0).
	dc := NewDivisorClass(atojDivisor(ext, []Place{Q3}, []int{1}), basis)
	if !dc.IsNormalized() || dc.Representative.Coeffs[atojInf(0)] != -2 {
		t.Errorf("[Q3]: representative %v (normalized %v), want Q3 - 2 INF0", dc.Representative, dc.IsNormalized())
	}
	// A place whose degree is NOT certified leaves the class unnormalized; its zero test and its
	// order are then undecided, never false. Place{x,1} (the degree-2 place over x = 0) is
	// certified since Ferratica-0y53q.7; an index past the two places over x = 0 names no
	// certified place.
	amb := hessFinitePlace(linearPrime("x", 0), 2)
	un := NewDivisorClass(atojDivisor(ext, []Place{amb, P1}, []int{1, -1}), basis)
	if un.IsNormalized() {
		t.Fatalf("a class with a place of uncertified degree reported normalized")
	}
	if z, err := un.IsZero(basis); err == nil && !z {
		t.Errorf("unnormalized class: IsZero decided false")
	}
	if ord, err := un.Order(basis, 3); err == nil {
		t.Errorf("unnormalized class: Order = %d with no error", ord)
	}
	// Sums keep the flag honestly: normalized + normalized is normalized without recomputation,
	// normalized + unnormalized stays unnormalized when the sum's degree is still uncertified.
	n1 := NewDivisorClass(atojDivisor(ext, []Place{Q3, P1}, []int{1, -2}), basis)
	if s := n1.Add(n1, basis); !s.IsNormalized() {
		t.Errorf("normalized + normalized is not normalized")
	}
	if s := n1.Add(un, basis); s.IsNormalized() {
		t.Errorf("normalized + unnormalized (uncertified degree) reported normalized")
	}
	if s := un.Neg(); s.IsNormalized() {
		t.Errorf("Neg dropped the unnormalized flag")
	}
}

// A principal divisor through the torsion path: with order-1 reductions the candidate order is 1,
// and 1*[D] = 0 must come out as torsion (or undecided), never as non-torsion -- which
// principalDivisorGeneratorExact turned into a NonElementaryLogPartError (round 2: R - 3 P2 was
// balanced to R - 3 P2 + 2 INF0 with the prime-degree weighting, a class of degree 2).
func TestAtojTorsionPathPrincipal(t *testing.T) {
	basis, P1, Q3, P2, R := atojFermat(t)
	ext := basis.Extension
	reductions := []ReducedDivisorOrder{{Prime: 5, Order: 1}, {Prime: 7, Order: 1}}
	deg2 := hessFinitePlace(linearPrime("x", 0), 1) // the degree-2 place over x = 0 (certified since 0y53q.7)
	amb := hessFinitePlace(linearPrime("x", 0), 2)  // past the place list: no certified degree
	for _, c := range []struct {
		name string
		D    *Divisor
	}{
		{"R - 3 P2", atojDivisor(ext, []Place{R, P2}, []int{1, -3})},
		{"Q3 - 2 P1", atojDivisor(ext, []Place{Q3, P1}, []int{1, -2})},
		{"Place{x,1} + P2 - 3 INF0 (the fibre over x = 0)", atojDivisor(ext, []Place{deg2, P2, atojInf(0)}, []int{1, 1, -3})},
		{"Place{x,2} + P2 - 3 INF0 (uncertified degree)", atojDivisor(ext, []Place{amb, P2, atojInf(0)}, []int{1, 1, -3})},
	} {
		dc := NewDivisorClass(c.D, basis)
		torsion, cand, err := DecideTorsionFromReducedOrders(dc, basis, reductions)
		if err == nil && !torsion {
			t.Errorf("%s: DecideTorsionFromReducedOrders decided NON-torsion (candidate %v)", c.name, cand)
		}
		t.Logf("%s: torsion = %v, candidate = %v, err = %v", c.name, torsion, cand, err)

		withEvidence := c.D.clone()
		withEvidence.ReducedOrders = reductions
		gen, ok, decided, gerr := principalDivisorGeneratorExact(basis, withEvidence)
		var nonElem *NonElementaryLogPartError
		if errors.As(gerr, &nonElem) {
			t.Errorf("%s: principalDivisorGeneratorExact returned a non-elementary verdict: %v", c.name, gerr)
		}
		t.Logf("%s: generator %v ok=%v decided=%v err=%v", c.name, gen, ok, decided, gerr)
	}

	// The linear reduced-order search must stop at an UNDECIDED multiple instead of skipping it
	// (a skipped true order is reported as a multiple of it, and two primes can disagree).
	un := NewDivisorClass(atojDivisor(ext, []Place{amb, P1}, []int{1, -1}), basis)
	if un.IsNormalized() {
		t.Fatalf("Place{x,2} - P1 reported normalized")
	}
	if ord, err := computeReducedOrderLinear(un, basis, 6); err == nil {
		t.Errorf("computeReducedOrderLinear on an undecided class returned order %d", ord)
	}
	// A principal class has order 1 there.
	if ord, err := computeReducedOrderLinear(NewDivisorClass(atojDivisor(ext, []Place{R, P2}, []int{1, -3}), basis), basis, 6); err != nil || ord != 1 {
		t.Errorf("computeReducedOrderLinear(R - 3 P2) = %d, %v; want 1", ord, err)
	}
}

// The generator search answers about the caller's divisor, balanced with the certified degree
// (pso4). Principal inputs must never come back "decided, not principal".
func TestAtojPrincipalDivisorGeneratorContract(t *testing.T) {
	basis, P1, Q3, P2, R := atojFermat(t)
	ext := basis.Extension
	for _, c := range []struct {
		name      string
		D         *Divisor
		principal bool
	}{
		{"R - 3 P2", atojDivisor(ext, []Place{R, P2}, []int{1, -3}), true},
		{"Q3 - 2 P1", atojDivisor(ext, []Place{Q3, P1}, []int{1, -2}), true},
		// Degree 3 = 3 deg(INF0): balanced to R - 3 INF0; principal iff R ~ 3 INF0. The truth
		// comes from the exact space of the balanced divisor.
		{"R (balanced to R - 3 INF0)", atojDivisor(ext, []Place{R}, []int{1}), false},
	} {
		gen, ok, decided, err := principalDivisorGeneratorExact(basis, c.D)
		if err != nil {
			t.Errorf("%s: error %v", c.name, err)
			continue
		}
		bal, _, okB := certifiedBalance(normalizeDivisorPrimes(c.D), basis)
		if !okB {
			t.Fatalf("%s: certified balance unavailable", c.name)
		}
		space, wd, okS, _, serr := riemannRochExactSpace(bal.Neg(), basis)
		if serr != nil || !okS || wd != 0 {
			t.Fatalf("%s: no exact truth for the balanced divisor (ok=%v wd=%d err=%v)", c.name, okS, wd, serr)
		}
		truth := len(space) == 1
		if c.principal && !truth {
			t.Fatalf("%s: the exact space says not principal", c.name)
		}
		if decided && ok != truth {
			t.Errorf("%s: decided ok=%v, exact truth %v", c.name, ok, truth)
		}
		if ok && decided {
			if eq, dec, why := exactGeneratorDivisorCheck(gen, bal, basis); !dec || !eq {
				t.Errorf("%s: certified generator %v not confirmed by the exact check (decided %v, %s)", c.name, gen, dec, why)
			}
		}
		t.Logf("%s: ok=%v decided=%v truth=%v", c.name, ok, decided, truth)
	}
}

// The exact generator check itself: it sees every place, the infinite ones included, which
// divisorMatchesAtPlaces does not (it iterates the target's support only).
func TestAtojExactGeneratorDivisorCheck(t *testing.T) {
	// y^3 = x: div(1/x) = -3 P0 + 3 INF (both places totally ramified).
	b := hessRadicalBasis(t, 3, polyFromCoeffs(map[int]int64{1: 1}))
	ext := b.Extension
	P0 := hessFinitePlace(linearPrime("x", 0), 0)
	invX := NewAlgebraicFunction(polynomial.NewPolyOverFieldConst(polynomial.NewRationalFunc(
		polynomial.NewPolyConst(big.NewRat(1, 1)), polynomial.NewPolyMVTerm("x", 1))), ext)
	right := atojDivisor(ext, []Place{P0, atojInf(0)}, []int{-3, 3})
	wrongD := atojDivisor(ext, []Place{P0}, []int{-3})
	if eq, dec, why := exactGeneratorDivisorCheck(invX, right, b); !dec || !eq {
		t.Errorf("y^3=x: div(1/x) = -3 P0 + 3 INF not confirmed (decided %v, %s)", dec, why)
	}
	if eq, dec, why := exactGeneratorDivisorCheck(invX, wrongD, b); !dec || eq {
		t.Errorf("y^3=x: 1/x accepted for -3 P0 (decided %v, equal %v, %s)", dec, eq, why)
	}
	if ok, err := divisorMatchesAtPlaces(invX, wrongD, b); err == nil && ok {
		t.Logf("y^3=x: divisorMatchesAtPlaces accepts 1/x for -3 P0 (blind to infinity): it may never decide")
	}
	// y = y: div(y) = P0 - INF on y^3 = x; a zero OUTSIDE the target's support is refuted by the norm.
	yF := NewAlgebraicFunction(polynomial.NewPolyOverFieldMonomial("y", polynomial.NewRationalOne(), 1), ext)
	if eq, dec, _ := exactGeneratorDivisorCheck(yF, atojDivisor(ext, []Place{P0, atojInf(0)}, []int{1, -1}), b); !dec || !eq {
		t.Errorf("y^3=x: div(y) = P0 - INF not confirmed")
	}
	xm1 := hessFinitePlace(linearPrime("x", 1), 0) // y^3 = x over x - 1: y = 1 is rational
	if eq, dec, _ := exactGeneratorDivisorCheck(yF, atojDivisor(ext, []Place{xm1, atojInf(0)}, []int{1, -1}), b); !dec || eq {
		t.Errorf("y^3=x: y accepted for Place{x-1} - INF")
	}

	// y^2 = x^4 + 3: INF0, INF1 have no BranchIdx convention, but a target with the SAME
	// coefficient at both needs none. A target that distinguishes them is undecided, never refuted.
	b2 := buildHyperellipticBasis(t, polyFromCoeffs(map[int]int64{4: 1, 0: 3}))
	ext2 := b2.Extension
	xF := NewAlgebraicFunction(polynomial.NewPolyOverFieldConst(polynomial.NewRationalFunc(
		polynomial.NewPolyMVTerm("x", 1), polynomial.NewPolyConst(big.NewRat(1, 1)))), ext2)
	Px := hessFinitePlace(linearPrime("x", 0), 0)
	if eq, dec, why := exactGeneratorDivisorCheck(xF, atojDivisor(ext2, []Place{Px, atojInf(0), atojInf(1)}, []int{1, -1, -1}), b2); !dec || !eq {
		t.Errorf("y^2=x^4+3: div(x) not confirmed (decided %v, %s)", dec, why)
	}
	if eq, dec, _ := exactGeneratorDivisorCheck(xF, atojDivisor(ext2, []Place{Px, atojInf(0)}, []int{1, -2}), b2); dec && eq {
		t.Errorf("y^2=x^4+3: x accepted for Place{x,0} - 2 INF0")
	}
	if eq, dec, _ := exactGeneratorDivisorCheck(xF, atojDivisor(ext2, []Place{Px, atojInf(0), atojInf(1)}, []int{1, -3, 1}), b2); dec && eq {
		t.Errorf("y^2=x^4+3: x accepted for a non-uniform infinite target")
	}
}
