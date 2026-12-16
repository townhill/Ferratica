// divisor_class_atoj_round4_test.go
//
// Ferratica-atoj / peu9 / pso4, round 4: the blockers the round-3 verifiers found inside
// the CERTIFIED routes, each pinned by a test that fails on the round-3 tree.
//
//	B1  certifiedPlaceDegree's Puiseux route certified deg P = 1 from a complete Puiseux COUNT,
//	    while the enumeration repeats repeated edge roots and adds spurious roots c = 0
//	    (finite_places_newton.go now certifies through the Newton polygon of the monic model).
//	B2  the hyperelliptic solver (and Genus, HasGoodReduction, the torsion multiple) read the
//	    radicand of a y^2 + b y + c off c alone, dropping the y-linear term.
//	B3  the Mazur certificate was gated on the uncertified Genus(basis) == 1.
//	B4  pins for round-3 guards that no test exercised.
//	B5  IsFiniteOrder read order == 0 as a decided "infinite order".
package algebraic

import (
	"errors"
	"math/big"
	"sort"
	"testing"

	"ferratica/polynomial"
)

func r4Poly(c map[int]int64) *polynomial.PolyMV { return polyFromCoeffs(c) }

func sortedInts(a []int) []int {
	out := append([]int(nil), a...)
	sort.Ints(out)
	return out
}

// r4RepeatedEdgeQuadratic is (y - x)^2 = x^4 (2 + x): y = x + x^2 w with w^2 = x + 2, so the
// function field is Q(w) (genus 0), the single place over x = 0 has degree 2 (w^2 = 2), and the
// single place at infinity is ramified (y ~ x^(5/2)).
func r4RepeatedEdgeQuadratic(t *testing.T) *IntegralBasis {
	return atojModelBasis(t, map[int]*polynomial.PolyMV{
		2: atojConst(1), 1: r4Poly(map[int]int64{1: -2}), 0: r4Poly(map[int]int64{2: 1, 4: -2, 5: -1})})
}

// r4RepeatedEdgeCubic is (y - x)^3 = x^6 (2 + x): y = x + x^2 w, w^3 = x + 2 (genus 0); one place
// of degree 3 over x = 0 (w^3 = 2), one totally ramified place at infinity.
func r4RepeatedEdgeCubic(t *testing.T) *IntegralBasis {
	return atojModelBasis(t, map[int]*polynomial.PolyMV{
		3: atojConst(1), 2: r4Poly(map[int]int64{1: -3}), 1: r4Poly(map[int]int64{2: 3}),
		0: r4Poly(map[int]int64{3: -1, 6: -2, 7: -1})})
}

// ---------------------------------------------------------------------------------------
// B1: the Puiseux route of certifiedPlaceDegree.
// ---------------------------------------------------------------------------------------

func TestAtojPuiseuxRouteRepeatedEdgeRoot(t *testing.T) {
	xP0 := hessFinitePlace(linearPrime("x", 0), 0)
	cases := []struct {
		name    string
		basis   *IntegralBasis
		trueDeg int
		infCoef int // div(x) = Place{x,0} - infCoef INF0
	}{
		// The edge polynomial is (c - 1)^2: characteristicRootsCertified returned [1, 1].
		{"(y-x)^2 = x^4(2+x)", r4RepeatedEdgeQuadratic(t), 2, 2},
		// (c - 1)^3: rationalRootsCertified(simpleOnly = false) returned [1, 1, 1].
		{"(y-x)^3 = x^6(2+x)", r4RepeatedEdgeCubic(t), 3, 3},
		// Another repeated edge root, at slope 2: y = x^2 + x^3 w, w^2 = x + 2.
		{"(y-x^2)^2 = x^6(2+x)", atojModelBasis(t, map[int]*polynomial.PolyMV{
			2: atojConst(1), 1: r4Poly(map[int]int64{2: -2}), 0: r4Poly(map[int]int64{4: 1, 6: -2, 7: -1})}), 2, 2},
		// And with an inert constant: y = x + x^2 w, w^2 = 3(1 + x).
		{"(y-x)^2 = 3x^4(1+x)", atojModelBasis(t, map[int]*polynomial.PolyMV{
			2: atojConst(1), 1: r4Poly(map[int]int64{1: -2}), 0: r4Poly(map[int]int64{2: 1, 4: -3, 5: -3})}), 2, 2},
	}
	for _, c := range cases {
		// Ferratica-0y53q.7 removed the false completeness at its source: the residual
		// polynomial of the segment is (c - 1)^2 (a repeated factor, branches not separated at
		// first order), so the Newton certificate declines and the collection reports itself
		// INCOMPLETE. Every check below must hold either way.
		places, err := ComputePuiseuxPlacesAbove(c.basis.Extension, polynomial.NewRationalConst(new(big.Rat)))
		if err != nil || places == nil {
			t.Fatalf("%s: ComputePuiseuxPlacesAbove: %v", c.name, err)
		}
		if places.IsComplete() {
			t.Errorf("%s: a collection over a repeated residual factor reported complete", c.name)
		}
		if d, ok := certifiedPlaceDegree(c.basis, xP0); ok && d != c.trueDeg {
			t.Errorf("%s: Place{x,0} certified degree %d, true degree %d", c.name, d, c.trueDeg)
		}
		model, _ := hessFiniteModel(c.basis.Extension)
		if pls, why := finiteLinearRationalPlaces(model, new(big.Rat)); why == "" {
			t.Errorf("%s: the Newton polygon certified %d rational places over x", c.name, len(pls))
		}
		// div(x) = Place{x,0} - infCoef INF0: principal.
		D := atojDivisor(c.basis.Extension, []Place{xP0, atojInf(0)}, []int{1, -c.infCoef})
		if got, err := IsPrincipal(D, c.basis); err == nil && !got {
			t.Errorf("%s: IsPrincipal(div(x) = Place{x,0} - %d INF0) decided false", c.name, c.infCoef)
		}
		xF := NewAlgebraicFunction(polynomial.NewPolyOverFieldConst(polynomial.NewRationalFunc(
			polynomial.NewPolyMVTerm("x", 1), polynomial.NewPolyConst(big.NewRat(1, 1)))), c.basis.Extension)
		if eq, dec, why := exactGeneratorDivisorCheck(xF, D, c.basis); dec && !eq {
			t.Errorf("%s: the exact check refutes div(x) = Place{x,0} - %d INF0 (%s)", c.name, c.infCoef, why)
		}
	}

	// Spurious roots c = 0: y^4 + x^2 y^2 - x^6 has three places over x = 0 (y ~ +-x^2, and the
	// degree-2 place y ~ c x, c^2 = -1). The edge from y^4 to x^2 y^2 has its lower end at
	// y-exponent 2, so the absolute polynomial c^4 + c^2 = c^2 (c^2 + 1) gave two branches c = 0,
	// and the four "places" summed to n = 4. Since Ferratica-0y53q.7 the collection is
	// certified by the RELATIVE residual polynomials (Z^2 - 1 and Z^2 + 1): the spurious branches
	// are dropped and the degree-2 place is listed, so the set is exactly the three places.
	b := atojModelBasis(t, map[int]*polynomial.PolyMV{4: atojConst(1), 2: r4Poly(map[int]int64{2: 1}), 0: r4Poly(map[int]int64{6: -1})})
	places, err := ComputePuiseuxPlacesAbove(b.Extension, polynomial.NewRationalConst(new(big.Rat)))
	if err != nil || places == nil || !places.IsComplete() || len(places.Places) != 3 {
		t.Fatalf("y^4+x^2y^2-x^6: want the complete three-place collection: %v (%v)", err, places)
	}
	var degs []int
	for i, pl := range places.Places {
		br := pl.PuiseuxBranch
		if br != nil && len(br.Coefficients) > 0 && br.Coefficients[0].Sign() == 0 && br.InitialExp.Sign() > 0 {
			t.Errorf("y^4+x^2y^2-x^6: a spurious branch %d (c = 0) survived", i)
		}
		d, ok := certifiedPlaceDegree(b, hessFinitePlace(linearPrime("x", 0), i))
		if !ok || d != pl.residueDegreeOrOne() {
			t.Errorf("y^4+x^2y^2-x^6: Place{x,%d}: certified degree %d ok=%v, want %d", i, d, ok, pl.residueDegreeOrOne())
		}
		degs = append(degs, d)
	}
	if !intSlicesEqual(sortedInts(degs), []int{1, 1, 2}) {
		t.Errorf("y^4+x^2y^2-x^6: place degrees %v, want [1 1 2]", degs)
	}
	model, _ := hessFiniteModel(b.Extension)
	if pls, why := finiteLinearRationalPlaces(model, new(big.Rat)); why == "" {
		t.Errorf("y^4+x^2y^2-x^6: %d rational places certified over x, but one place has degree 2", len(pls))
	}

	// Positive controls: the routes still certify where the places are genuinely distinct and
	// rational. y^2 = x^4 + x^2 over x: the segment (0,2)-(2,0) has chi = c^2 - 1, two places
	// y = +-x(1 + ...). y^2 + x^2 y - x over x: Eisenstein (one place, e = 2).
	b4 := buildHyperellipticBasis(t, polyFromCoeffs(map[int]int64{4: 1, 2: 1}))
	model4, _ := hessFiniteModel(b4.Extension)
	if pls, why := finiteLinearRationalPlaces(model4, new(big.Rat)); why != "" || len(pls) != 2 {
		t.Errorf("y^2=x^4+x^2: Newton certificate over x: %d places, %q; want 2 rational places", len(pls), why)
	}
	for i := 0; i < 2; i++ {
		if d, ok := certifiedPlaceDegree(b4, hessFinitePlace(linearPrime("x", 0), i)); !ok || d != 1 {
			t.Errorf("y^2=x^4+x^2: Place{x,%d}: degree %d ok=%v, want 1", i, d, ok)
		}
	}
	// y^2 = x^3 + x^2 (a node at the origin): chi = c^2 - 1 on the horizontal-free segment, two
	// rational places.
	bn := buildHyperellipticBasis(t, polyFromCoeffs(map[int]int64{3: 1, 2: 1}))
	for i := 0; i < 2; i++ {
		if d, ok := certifiedPlaceDegree(bn, hessFinitePlace(linearPrime("x", 0), i)); !ok || d != 1 {
			t.Errorf("y^2=x^3+x^2: Place{x,%d}: degree %d ok=%v, want 1", i, d, ok)
		}
	}
}

// genus-0 sweeps over the two B1 curves: the truth is "true degree == 0" (both are rational
// function fields over Q, Q(w)).
func TestAtojPrincipalSweepRepeatedEdgeQuadratic(t *testing.T) {
	basis := r4RepeatedEdgeQuadratic(t)
	ext := basis.Extension
	// P0 over x (degree 2), INF0 (degree 1, ramified), R over x + 2 (w = 0: ramified, degree 1),
	// S over x - 1 (w^2 = 3: inert, degree 2), T over x - 2 with y = 2 + 4*2 = 10 (degree 1).
	places := []Place{
		hessFinitePlace(linearPrime("x", 0), 0), atojInf(0), hessFinitePlace(linearPrime("x", -2), 0),
		hessFinitePlace(linearPrime("x", 1), 0), hessFinitePlace(linearPrime("x", 2), hessRationalBranchIdx(t, ext, 2, 10)),
	}
	_, _, wrong, _ := atojSweep(t, "(y-x)^2=x^4(2+x)", basis, places, 2, weightedTruthGenus0([]int{2, 1, 1, 2, 1}))
	if wrong != 0 {
		t.Fatalf("%d wrong decided verdicts", wrong)
	}
}

func TestAtojPrincipalSweepRepeatedEdgeCubic(t *testing.T) {
	basis := r4RepeatedEdgeCubic(t)
	ext := basis.Extension
	// P0 over x (degree 3), INF0 (degree 1, totally ramified), R over x + 2 (w = 0: totally
	// ramified, degree 1), S over x - 1 (w^3 = 3: inert, degree 3), T over x - 6 with w = 2,
	// y = 6 + 36*2 = 78 (degree 1).
	places := []Place{
		hessFinitePlace(linearPrime("x", 0), 0), atojInf(0), hessFinitePlace(linearPrime("x", -2), 0),
		hessFinitePlace(linearPrime("x", 1), 0), hessFinitePlace(linearPrime("x", 6), hessRationalBranchIdx(t, ext, 6, 78)),
	}
	_, _, wrong, _ := atojSweep(t, "(y-x)^3=x^6(2+x)", basis, places, 2, weightedTruthGenus0([]int{3, 1, 1, 3, 1}))
	if wrong != 0 {
		t.Fatalf("%d wrong decided verdicts", wrong)
	}
}

// ---------------------------------------------------------------------------------------
// B2: quadratic models with a y-linear term.
// ---------------------------------------------------------------------------------------

// r4YLinearElliptic is y^2 + x^2 y - x = 0. Y = 2y + x^2 gives Y^2 = x^4 + 4x = x (x^3 + 4),
// squarefree of degree 4: genus 1. With u = 1/x, W = Y/x^2 it is W^2 = 1 + 4u^3, and
// U = 4u, V = 4W give V^2 = U^3 + 16 (the curve 27a3, E(Q) = Z/3 = {O, (0, 4), (0, -4)}):
// the place P0 over x = 0 is O, the two places at infinity are (0, +-4), points of order 3 with
// sum O, and the degree-3 place over x^3 + 4 is the three 2-torsion points, the zeros of V
// (div V = Q - 3 O). So D = c0 P0 + c1 INF0 + c2 INF1 + c3 Q is principal iff
// c0 + c1 + c2 + 3 c3 = 0 and c1 = c2 mod 3, whichever infinite place INF0 names.
func r4YLinearElliptic(t *testing.T) *IntegralBasis {
	return atojModelBasis(t, map[int]*polynomial.PolyMV{
		2: atojConst(1), 1: r4Poly(map[int]int64{2: 1}), 0: r4Poly(map[int]int64{1: -1})})
}

// r4X113 is X_1(13), y^2 = f = x^6 - 2x^5 + x^4 - 2x^3 + 6x^2 - 4x + 1 (genus 2, J_1(13)(Q) = Z/19,
// generated by differences of its six rational cusps), written in Y = y - h:
// Y^2 + 2h Y + (h^2 - f) = 0.
func r4X113(t *testing.T, h map[int]int64) *IntegralBasis {
	f := r4Poly(map[int]int64{6: 1, 5: -2, 4: 1, 3: -2, 2: 6, 1: -4, 0: 1})
	hp := r4Poly(h)
	two := polynomial.NewPolyConst(big.NewRat(2, 1))
	return atojModelBasis(t, map[int]*polynomial.PolyMV{
		2: atojConst(1), 1: hp.Mul(two), 0: hp.Mul(hp).Sub(f)})
}

func TestAtojHyperellipticYLinearModels(t *testing.T) {
	cases := []struct {
		name   string
		basis  *IntegralBasis
		genus  int
		badAt  int64 // a prime of bad reduction that the constant term alone misses
		goodAt int64
	}{
		// -c = x would be the genus-0 curve y^2 = x.
		{"y^2 + x^2 y - x", r4YLinearElliptic(t), 1, 3, 5},
		// X_1(13) with h = x^3 - x^2: -c = -2x^3 + 6x^2 - 4x + 1, a genus-1 cubic. Conductor 169:
		// 13 is a bad prime.
		{"X_1(13), h = x^3 - x^2", r4X113(t, map[int]int64{3: 1, 2: -1}), 2, 13, 3},
		// X_1(13) with h = x^3 - x^2 + x: -c = -2x^4 + 5x^2 - 4x + 1 (Genus used to say 1).
		{"X_1(13), h = x^3 - x^2 + x", r4X113(t, map[int]int64{3: 1, 2: -1, 1: 1}), 2, 13, 3},
		// Another genus-2 curve read as genus 1: y^2 = x^6 + 1 with h = x^3 + x.
		{"y^2 = x^6 + 1, h = x^3 + x", atojModelBasis(t, map[int]*polynomial.PolyMV{
			2: atojConst(1), 1: r4Poly(map[int]int64{3: 2, 1: 2}), 0: r4Poly(map[int]int64{4: 2, 2: 1, 0: -1})}), 2, 0, 0},
		// Another y-linear genus-1 quadratic: y^2 + x y = x^3 + 1, Y^2 = 4x^3 + x^2 + 4.
		{"y^2 + x y - x^3 - 1", atojModelBasis(t, map[int]*polynomial.PolyMV{
			2: atojConst(1), 1: r4Poly(map[int]int64{1: 1}), 0: r4Poly(map[int]int64{3: -1, 0: -1})}), 1, 0, 0},
	}
	for _, c := range cases {
		mp := c.basis.Extension.MinimalPoly
		if f := extractQuadraticMinPolyCoeffs(mp, "x"); f != nil {
			t.Errorf("%s: extractQuadraticMinPolyCoeffs returned %v for a model with a y-linear term", c.name, f)
		}
		D := atojDivisor(c.basis.Extension, []Place{hessFinitePlace(linearPrime("x", 0), 0), atojInf(0)}, []int{1, -1})
		if _, _, sup, _ := hyperellipticRiemannRochExact(D.Neg(), c.basis); sup {
			t.Errorf("%s: the hyperelliptic solver reported supported = true", c.name)
		}
		if g := Genus(c.basis); g != c.genus {
			t.Errorf("%s: Genus = %d, want %d", c.name, g, c.genus)
		}
		if g, ok := certifiedGenus(c.basis.Extension); !ok || g != c.genus {
			t.Errorf("%s: certifiedGenus = %d ok=%v, want %d", c.name, g, ok, c.genus)
		}
		if c.badAt != 0 {
			if good, err := HasGoodReduction(c.basis, c.badAt); err == nil && good {
				t.Errorf("%s: HasGoodReduction(%d) = true at a prime of bad reduction", c.name, c.badAt)
			}
			if good, err := HasGoodReduction(c.basis, c.goodAt); err != nil || !good {
				t.Errorf("%s: HasGoodReduction(%d) = %v, %v; want good", c.name, c.goodAt, good, err)
			}
		}
		if good, _ := HasGoodReduction(c.basis, 2); good {
			t.Errorf("%s: good reduction claimed at p = 2 through a completed square", c.name)
		}
	}

	// y^2 + x^2 y - x: P0 - INF0 is not principal (two distinct points of a genus-1 curve). The
	// solver used to read it on y^2 = x and answered TRUE.
	b := r4YLinearElliptic(t)
	D := atojDivisor(b.Extension, []Place{hessFinitePlace(linearPrime("x", 0), 0), atojInf(0)}, []int{1, -1})
	if got, err := IsPrincipal(D, b); err == nil && got {
		t.Errorf("y^2 + x^2 y - x: IsPrincipal(P0 - INF0) = true")
	}

	// The torsion multiple of X_1(13) must be a multiple of 19 (J_1(13)(Q) = Z/19). Round 3 read
	// the h = x^3 - x^2 + x model as genus 1 and returned Mazur's 12.
	bx := r4X113(t, map[int]int64{3: 1, 2: -1, 1: 1})
	if bound, err := ClassGroupBound(bx); err == nil && bound%19 != 0 {
		t.Errorf("X_1(13): ClassGroupBound = %d, not a multiple of the order 19 of J_1(13)(Q)", bound)
	} else {
		t.Logf("X_1(13): ClassGroupBound = %d, err = %v", bound, err)
	}
}

// X_1(13) with a y-linear term: P = (0, 1), Q = (0, -1) in y (Y = y - h with h(0) = 0, so Y = +-1
// too); P - Q has order exactly 19 in J_1(13)(Q) = Z/19 (it is nonzero: a genus-2 curve has no
// function of degree 1).
func TestAtojX113YLinearTorsion(t *testing.T) {
	basis := r4X113(t, map[int]int64{3: 1, 2: -1})
	ext := basis.Extension
	P := hessFinitePlace(linearPrime("x", 0), hessRationalBranchIdx(t, ext, 0, 1))
	Q := hessFinitePlace(linearPrime("x", 0), hessRationalBranchIdx(t, ext, 0, -1))
	PQ := atojDivisor(ext, []Place{P, Q}, []int{1, -1})

	D19 := atojDivisor(ext, []Place{P, Q}, []int{19, -19})
	got, err := IsPrincipal(D19, basis)
	if err == nil && !got {
		t.Errorf("X_1(13): IsPrincipal(19(P - Q)) decided false; 19(P - Q) is principal")
	}
	t.Logf("X_1(13): IsPrincipal(19(P - Q)) = %v, err = %v", got, err)
	for _, k := range []int{1, 2, 3, 6, 9, 12, 18} {
		Dk := atojDivisor(ext, []Place{P, Q}, []int{k, -k})
		if got, err := IsPrincipal(Dk, basis); err == nil && got {
			t.Errorf("X_1(13): IsPrincipal(%d(P - Q)) = true; P - Q has order 19", k)
		}
	}

	dc := NewDivisorClass(PQ, basis)
	reductions := []ReducedDivisorOrder{{Prime: 3, Order: 19}, {Prime: 5, Order: 19}}
	torsion, cand, derr := DecideTorsionFromReducedOrders(dc, basis, reductions)
	if derr == nil && !torsion {
		t.Errorf("X_1(13): DecideTorsionFromReducedOrders decided NON-torsion (candidate %v)", cand)
	}
	withEvidence := PQ.clone()
	withEvidence.ReducedOrders = reductions
	_, _, _, gerr := principalDivisorGeneratorExact(basis, withEvidence)
	var nonElem *NonElementaryLogPartError
	if errors.As(gerr, &nonElem) {
		t.Errorf("X_1(13): principalDivisorGeneratorExact returned a non-elementary verdict: %v", gerr)
	}
}

// The y^2 + x^2 y - x sweeps. (a) P0, INF0, INF1 and Q (over x^3 + 4) with the group truth of
// r4YLinearElliptic. (b) Places of degree 4 with the truth from Hess's exact L(-D).
func TestAtojPrincipalSweepYLinearElliptic(t *testing.T) {
	basis := r4YLinearElliptic(t)
	places := []Place{
		hessFinitePlace(linearPrime("x", 0), 0), atojInf(0), atojInf(1),
		hessFinitePlace(hessPolyPrime(map[int]int64{3: 1, 0: 4}), 0),
	}
	groupTruth := func(c []int, _ *Divisor) (bool, bool) {
		if c[0]+c[1]+c[2]+3*c[3] != 0 {
			return false, true
		}
		return ((c[1]-c[2])%3+3)%3 == 0, true
	}
	_, _, wrong, _ := atojSweep(t, "y^2+x^2y-x (group truth)", basis, places, 2, groupTruth)
	if wrong != 0 {
		t.Fatalf("%d wrong decided verdicts (group truth)", wrong)
	}

	// The places over x^2 + 1, x^2 - 2 and x^2 + x + 1 (each a single place of degree 4: the
	// model stays irreducible over the residue field). Hess resolves them through the residue-field
	// factors; over a LINEAR prime x - a (a != 0) it declines, because the Puiseux enumeration there
	// contains a spurious branch y ~ (x - a)^(-1) from the positive-slope edge of the shifted model.
	inert := []Place{
		hessFinitePlace(hessPolyPrime(map[int]int64{2: 1, 0: 1}), 0),
		hessFinitePlace(hessPolyPrime(map[int]int64{2: 1, 0: -2}), 0),
		hessFinitePlace(hessPolyPrime(map[int]int64{2: 1, 1: 1, 0: 1}), 0),
	}
	hessTruth := func(_ []int, D *Divisor) (bool, bool) {
		space, wd, ok, _, err := riemannRochExactSpace(D.Neg(), basis)
		if err != nil || !ok {
			return false, false
		}
		return wd == 0 && len(space) == 1, true
	}
	decided, _, wrong2, _ := atojSweep(t, "y^2+x^2y-x (Hess truth)", basis, inert, 2, hessTruth)
	if wrong2 != 0 {
		t.Fatalf("%d wrong decided verdicts (Hess truth)", wrong2)
	}
	if decided == 0 {
		t.Fatalf("no decided verdict on the inert places")
	}
}

// ---------------------------------------------------------------------------------------
// B3: the Mazur certificate needs a CERTIFIED genus 1 and a rational place.
// ---------------------------------------------------------------------------------------

func TestAtojMazurCertificateNeedsCertifiedGenus(t *testing.T) {
	// X_1(13) with h = x^3 - x^2 + x: Genus used to read 1 off -c = -2x^4 + 5x^2 - 4x + 1, the
	// ladder found no order <= 12 (Hess decides every rung) and the certificate declared the
	// class non-torsion. Its order is 19.
	basis := r4X113(t, map[int]int64{3: 1, 2: -1, 1: 1})
	ext := basis.Extension
	P := hessFinitePlace(linearPrime("x", 0), hessRationalBranchIdx(t, ext, 0, 1))
	Q := hessFinitePlace(linearPrime("x", 0), hessRationalBranchIdx(t, ext, 0, -1))
	D := atojDivisor(ext, []Place{P, Q}, []int{1, -1})
	D.Descent = DivisorDescentQ
	_, _, _, err := principalDivisorGeneratorWithOrder(basis, D)
	var nonElem *NonElementaryLogPartError
	if errors.As(err, &nonElem) {
		t.Errorf("X_1(13): Mazur certificate on a genus-2 curve: %v", err)
	}

	// A genus-1 curve with NO rational place: y^2 = -x^4 - 1 (no real point; infinity is one
	// place of degree 2). Mazur's theorem is about an elliptic curve E/Q, which needs a rational
	// point; without a certified degree-1 place no certificate is issued.
	b2 := buildHyperellipticBasis(t, polyFromCoeffs(map[int]int64{4: -1, 0: -1}))
	if g, ok := certifiedGenus(b2.Extension); !ok || g != 1 {
		t.Fatalf("y^2 = -x^4 - 1: certifiedGenus = %d ok=%v, want 1", g, ok)
	}
	S1 := hessFinitePlace(linearPrime("x", 1), 0)
	S2 := hessFinitePlace(linearPrime("x", 2), 0)
	D2 := atojDivisor(b2.Extension, []Place{S1, S2}, []int{1, -1})
	D2.Descent = DivisorDescentQ
	if certifiedRationalPlaceExists(b2, D2) {
		t.Fatalf("y^2 = -x^4 - 1: a rational place was certified")
	}
	if _, _, _, err := principalDivisorGeneratorWithOrder(b2, D2); errors.As(err, &nonElem) {
		t.Errorf("y^2 = -x^4 - 1: Mazur certificate without a rational place: %v", err)
	}
}

func TestAtojCertifiedGenus(t *testing.T) {
	x := polyFromCoeffs(map[int]int64{1: 1})
	cases := []struct {
		name string
		ext  *AlgebraicExtension
		g    int
		ok   bool
	}{
		{"y^2 = x^3 + 1", buildHyperellipticBasis(t, polyFromCoeffs(map[int]int64{3: 1, 0: 1})).Extension, 1, true},
		{"y^2 = x^5 - x", buildHyperellipticBasis(t, polyFromCoeffs(map[int]int64{5: 1, 1: -1})).Extension, 2, true},
		// Genus(basis) says 1 (degree 4); the double root makes it genus 0.
		{"y^2 = x^2 (x - 1)(x - 2)", buildHyperellipticBasis(t, polyFromCoeffs(map[int]int64{4: 1, 3: -3, 2: 2})).Extension, 0, true},
		// Constant field Q(sqrt 2): no certificate.
		{"y^2 = 2 (x^2 + 1)^2", buildHyperellipticBasis(t, polyFromCoeffs(map[int]int64{4: 2, 2: 4, 0: 2})).Extension, 0, false},
		{"y^3 = 1 - x^3", hessRadicalBasis(t, 3, polyFromCoeffs(map[int]int64{3: -1, 0: 1})).Extension, 1, true},
		{"y^2 + x^2 y - x", r4YLinearElliptic(t).Extension, 1, true},
		{"X_1(13), h = x^3 - x^2 + x", r4X113(t, map[int]int64{3: 1, 2: -1, 1: 1}).Extension, 2, true},
		// Non-radical, not quadratic: no certificate.
		{"y^3 + x y + x", atojModelBasis(t, map[int]*polynomial.PolyMV{3: atojConst(1), 1: x, 0: x}).Extension, 0, false},
	}
	for _, c := range cases {
		g, ok := certifiedGenus(c.ext)
		if ok != c.ok || (ok && g != c.g) {
			t.Errorf("%s: certifiedGenus = %d ok=%v, want %d ok=%v", c.name, g, ok, c.g, c.ok)
		}
	}
}

// ---------------------------------------------------------------------------------------
// B4: pins for round-3 guards.
// ---------------------------------------------------------------------------------------

// (a) DivisorClass.IsZero on an UNNORMALIZED class whose representative is not principal must be
// undecided. The round-4 pin used Place{x,1} + P2 on y^3 = 1 - x^3, whose degree-2 place over
// x = 0 had no certified degree; since Ferratica-0y53q.7 that place is certified (the
// Newton polygon names it, f = 2), the class is normalized and decided, and the guard is
// exercised on a place whose degree is STILL uncertified: Place{x,0} on (y - x)^2 = x^4 (2 + x)
// (genus 0), the single place over x = 0, of degree 2, whose residual polynomial (c - 1)^2 is
// not separated at first order. Its class [Place{x,0} - 2 INF0] is ZERO (div(x)), while the
// representative Place{x,0} has positive degree (bounds [1, 2]) and IsPrincipal answers a
// decided false. Reading that false as "class nonzero" turned the order-1 reduced evidence into
// a NonElementaryLogPartError.
func TestAtojIsZeroUnnormalizedGuard(t *testing.T) {
	basis := r4RepeatedEdgeQuadratic(t)
	ext := basis.Extension
	amb := hessFinitePlace(linearPrime("x", 0), 0)
	D := atojDivisor(ext, []Place{amb}, []int{1})
	if lo, hi, ok := certifiedDegreeBounds(D, basis); !ok || lo != 1 || hi != 2 {
		t.Fatalf("premise: bounds of Place{x,0} = [%d, %d] ok=%v, want [1, 2]", lo, hi, ok)
	}
	if got, err := IsPrincipal(D, basis); err != nil || got {
		t.Fatalf("premise: IsPrincipal(Place{x,0}) = %v, %v; want a decided false", got, err)
	}
	dc := NewDivisorClass(D, basis)
	if dc.IsNormalized() {
		t.Fatalf("premise: the class is normalized")
	}
	if z, err := dc.IsZero(basis); err == nil && !z {
		t.Errorf("IsZero decided false for the zero class [Place{x,0}]")
	}
	// The Fermat pin, now decided: [Place{x,1} + P2 - 3 INF0] is zero (the fibre over x = 0).
	fb, _, _, P2, _ := atojFermat(t)
	fD := atojDivisor(fb.Extension, []Place{hessFinitePlace(linearPrime("x", 0), 1), P2}, []int{1, 1})
	if lo, hi, ok := certifiedDegreeBounds(fD, fb); !ok || lo != 3 || hi != 3 {
		t.Errorf("Fermat: bounds of Place{x,1} + P2 = [%d, %d] ok=%v, want the certified [3, 3]", lo, hi, ok)
	}
	if fdc := NewDivisorClass(fD, fb); !fdc.IsNormalized() {
		t.Errorf("Fermat: [Place{x,1} + P2] not normalized although its degree is certified")
	} else if z, err := fdc.IsZero(fb); err == nil && !z {
		t.Errorf("Fermat: IsZero decided false for the zero class [Place{x,1} + P2]")
	}
	reductions := []ReducedDivisorOrder{{Prime: 5, Order: 1}, {Prime: 7, Order: 1}}
	if torsion, cand, err := DecideTorsionFromReducedOrders(dc, basis, reductions); err == nil && !torsion {
		t.Errorf("DecideTorsionFromReducedOrders decided NON-torsion for a zero class (candidate %v)", cand)
	}
	withEvidence := D.clone()
	withEvidence.ReducedOrders = reductions
	_, _, _, gerr := principalDivisorGeneratorExact(basis, withEvidence)
	var nonElem *NonElementaryLogPartError
	if errors.As(gerr, &nonElem) {
		t.Errorf("principalDivisorGeneratorExact: non-elementary verdict for a zero class: %v", gerr)
	}
}

// (b) The norm discharge of the exact generator check: a zero OUTSIDE the target's support and
// outside the denominator is seen only through the norm. On y^3 = x, div(y) = P0 - INF; for the
// target -INF every place the check visits place by place (none finite, INF) agrees with y.
func TestAtojExactCheckNormDischarge(t *testing.T) {
	b := hessRadicalBasis(t, 3, polyFromCoeffs(map[int]int64{1: 1}))
	ext := b.Extension
	yF := NewAlgebraicFunction(polynomial.NewPolyOverFieldMonomial("y", polynomial.NewRationalOne(), 1), ext)
	if eq, dec, why := exactGeneratorDivisorCheck(yF, atojDivisor(ext, []Place{atojInf(0)}, []int{-1}), b); !dec || eq {
		t.Errorf("y^3=x: y accepted (or undecided) as a generator of -INF (decided %v, equal %v, %s)", dec, eq, why)
	}
	// y - 1: a zero at (1, 1) over x - 1, the pole of order 1 at INF.
	ym1 := yF.Add(NewAlgebraicFunction(polynomial.NewPolyOverFieldConst(polynomial.NewRationalConst(big.NewRat(-1, 1))), ext))
	if eq, dec, why := exactGeneratorDivisorCheck(ym1, atojDivisor(ext, []Place{atojInf(0)}, []int{-1}), b); !dec || eq {
		t.Errorf("y^3=x: y - 1 accepted (or undecided) as a generator of -INF (decided %v, equal %v, %s)", dec, eq, why)
	}
	// Positive control: div(y) = P0 - INF.
	P0 := hessFinitePlace(linearPrime("x", 0), 0)
	if eq, dec, why := exactGeneratorDivisorCheck(yF, atojDivisor(ext, []Place{P0, atojInf(0)}, []int{1, -1}), b); !dec || !eq {
		t.Errorf("y^3=x: div(y) = P0 - INF not confirmed (decided %v, %s)", dec, why)
	}
}

// (c) IsPrincipal's route (iv) on the round-2 counterexamples: the legacy span contains 1/x, which
// divisorMatchesAtPlaces accepts as a generator of -3R on y^3 + x y + x = 0 and of -P+ - P- on
// y^2 = x^4 + x^2 (divisors of degree -3 and -2). The certified degree of route (i) now decides
// both first, so the route is called directly: it must never answer TRUE.
func TestAtojIsPrincipalRouteIV(t *testing.T) {
	x := polyFromCoeffs(map[int]int64{1: 1})
	b := atojModelBasis(t, map[int]*polynomial.PolyMV{3: atojConst(1), 1: x, 0: x})
	b4 := buildHyperellipticBasis(t, polyFromCoeffs(map[int]int64{4: 1, 2: 1}))
	cases := []struct {
		name  string
		basis *IntegralBasis
		D     *Divisor
	}{
		{"y^3+xy+x: -3R", b, atojDivisor(b.Extension, []Place{hessFinitePlace(linearPrime("x", 0), 0)}, []int{-3})},
		{"y^2=x^4+x^2: -P+ - P-", b4, atojDivisor(b4.Extension,
			[]Place{hessFinitePlace(linearPrime("x", 0), 0), hessFinitePlace(linearPrime("x", 0), 1)}, []int{-1, -1})},
	}
	invX := func(ext *AlgebraicExtension) *AlgebraicFunction {
		return NewAlgebraicFunction(polynomial.NewPolyOverFieldConst(polynomial.NewRationalFunc(
			polynomial.NewPolyConst(big.NewRat(1, 1)), polynomial.NewPolyMVTerm("x", 1))), ext)
	}
	for _, c := range cases {
		// Premise: the heuristic comparison accepts 1/x.
		if ok, err := divisorMatchesAtPlaces(invX(c.basis.Extension), c.D, c.basis); err != nil || !ok {
			t.Logf("%s: premise changed: divisorMatchesAtPlaces(1/x) = %v, %v", c.name, ok, err)
		}
		if got, err := isPrincipalByVerifiedGenerator(c.D, c.basis); err == nil && got {
			t.Errorf("%s: route (iv) answered TRUE for a divisor of nonzero degree", c.name)
		}
	}
	// Positive control: div(x) = Place{x,0} - INF0 - INF1 on y^2 = x^4 + 3 (an even-degree
	// quadratic: no exact space names INF0, INF1, but the exact check needs no names for a target
	// constant on the places at infinity).
	b2 := buildHyperellipticBasis(t, polyFromCoeffs(map[int]int64{4: 1, 0: 3}))
	D := atojDivisor(b2.Extension, []Place{hessFinitePlace(linearPrime("x", 0), 0), atojInf(0), atojInf(1)}, []int{1, -1, -1})
	if got, err := isPrincipalByVerifiedGenerator(D, b2); err != nil || !got {
		t.Errorf("y^2=x^4+3: route (iv) on div(x): %v, %v; want a verified TRUE", got, err)
	}
}

// (d) computeReducedOrderLinear must stop at an UNDECIDED multiple even when a later multiple is
// decided. On y^3 = 1 - x^3 (E(Q) = Z/3 with O = INF0), [P2 - INF0] has order 3. A failed Hess
// self-check is injected for the first multiple only: 1[D] is then undecided, 2[D] decided nonzero
// and 3[D] decided zero, so skipping the undecided multiple would report 3 without knowing that
// 1[D] != 0.
func TestAtojReducedOrderLinearSingleUndecided(t *testing.T) {
	basis, _, _, P2, _ := atojFermat(t)
	ext := basis.Extension
	dc := NewDivisorClass(atojDivisor(ext, []Place{P2, atojInf(0)}, []int{1, -1}), basis)
	if !dc.IsNormalized() {
		t.Fatalf("premise: [P2 - INF0] not normalized")
	}
	if ord, err := computeReducedOrderLinear(dc, basis, 6); err != nil || ord != 3 {
		t.Fatalf("premise: order of [P2 - INF0] = %d, %v; want 3", ord, err)
	}

	orig := hessRiemannRochComputeHook
	hessRiemannRochComputeHook = func(D *Divisor, b *IntegralBasis) (*hessResult, string, error) {
		// -(1[D]) = INF0 - P2 exactly.
		if len(D.Coeffs) == 2 && D.Coeffs[P2] == -1 && D.Coeffs[atojInf(0)] == 1 {
			return nil, "", errors.New("injected Hess self-check failure (test)")
		}
		return orig(D, b)
	}
	t.Cleanup(func() { hessRiemannRochComputeHook = orig })

	if _, err := isDivisorClassMultipleZero(dc, basis, 1); err == nil {
		t.Fatalf("premise: 1[D] is decided with the injected failure")
	}
	if z, err := isDivisorClassMultipleZero(dc, basis, 2); err != nil || z {
		t.Fatalf("premise: 2[D] = %v, %v; want decided nonzero", z, err)
	}
	if z, err := isDivisorClassMultipleZero(dc, basis, 3); err != nil || !z {
		t.Fatalf("premise: 3[D] = %v, %v; want decided zero", z, err)
	}
	if ord, err := computeReducedOrderLinear(dc, basis, 6); err == nil {
		t.Errorf("computeReducedOrderLinear skipped the undecided multiple 1 and returned order %d", ord)
	}
}

// ---------------------------------------------------------------------------------------
// B5: IsFiniteOrder.
// ---------------------------------------------------------------------------------------

// y^2 = x^3 - 2 and P = (3, 5), a point of infinite order: every multiple up to the bound is
// decided nonzero, so the order search returns 0. That is not a decided "infinite order" here.
func TestAtojIsFiniteOrderZeroIsUndecided(t *testing.T) {
	basis := buildHyperellipticBasis(t, polyFromCoeffs(map[int]int64{3: 1, 0: -2}))
	ext := basis.Extension
	P := hessFinitePlace(linearPrime("x", 3), hessRationalBranchIdx(t, ext, 3, 5))
	dc := NewDivisorClass(atojDivisor(ext, []Place{P, atojInf(0)}, []int{1, -1}), basis)
	order, oerr := OrderWithBound(dc, basis)
	if oerr != nil || order != 0 {
		t.Fatalf("premise: OrderWithBound = %d, %v; want 0 with every multiple decided", order, oerr)
	}
	finite, ord, err := IsFiniteOrder(dc, basis)
	if err == nil {
		t.Errorf("IsFiniteOrder decided finite=%v order=%d from a failed order search", finite, ord)
	}
	// A torsion class still decides: (-1, 0) on y^2 = x^3 + 1 has order 2.
	b2 := buildHyperellipticBasis(t, polyFromCoeffs(map[int]int64{3: 1, 0: 1}))
	T := hessFinitePlace(linearPrime("x", -1), 0)
	dc2 := NewDivisorClass(atojDivisor(b2.Extension, []Place{T, atojInf(0)}, []int{1, -1}), b2)
	if finite, ord, err := IsFiniteOrder(dc2, b2); err != nil || !finite || ord != 2 {
		t.Errorf("y^2=x^3+1: IsFiniteOrder([(-1,0) - INF]) = %v, %d, %v; want true, 2", finite, ord, err)
	}
}
