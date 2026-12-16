// riemann_roch_hyperelliptic_test.go
//
// Regression coverage for Ferratica-3lho: hyperellipticRiemannRochExact computes L(D)
// for quadratic extensions y^2 = f(x) directly from local order conditions (Trager Ch.6 §6.1),
// instead of delegating to the heuristic RiemannRochBasis / computeHyperellipticLDBasis, which
// ignored required zeros (negative finite coefficients of D) and measured the pole order at
// infinity in raw x-degree rather than accounting for the e=2 ramification there. On
// y^2 = x^5-x, L(inf - (0,0)) came back as {1,x} under the old code when the true space is {0},
// which made IsPrincipal wrongly report a class of exact order 2 as principal.
//
// Uses buildHyperellipticBasis and polyFromCoeffs from class_group_bounds_reduction_test.go
// (same package).
package algebraic

import (
	"math/big"
	"testing"

	"ferratica/polynomial"
)

// linearPrime builds the PolyOverField v - a for an integer a.
func linearPrime(v string, a int64) *polynomial.PolyOverField {
	x := polynomial.NewPolyOverFieldMonomial(v, polynomial.NewRationalOne(), 1)
	if a == 0 {
		return x
	}
	return x.Sub(polynomial.NewPolyOverFieldConst(polynomial.NewRationalConst(big.NewRat(a, 1))))
}

// quadraticPrime builds the PolyOverField v^2 + c for an integer c.
func quadraticPrime(v string, c int64) *polynomial.PolyOverField {
	x2 := polynomial.NewPolyOverFieldMonomial(v, polynomial.NewRationalOne(), 2)
	return x2.Add(polynomial.NewPolyOverFieldConst(polynomial.NewRationalConst(big.NewRat(c, 1))))
}

// splitBranchIndices determines, for a split linear prime x-a, which ComputePuiseuxPlacesAbove
// branch index carries y = +sqrt(f(a)) and which carries y = -sqrt(f(a)), matching the
// convention hyperellipticRiemannRochExact and divisorMatchesAtPlaces both use:
// Place{Prime: x-a, BranchIdx: i} <-> Places[i].
func splitBranchIndices(t *testing.T, ext *AlgebraicExtension, a int64) (plusIdx, minusIdx int) {
	t.Helper()
	aBig := big.NewRat(a, 1)
	aRF := polynomial.NewRationalConst(new(big.Rat).Set(aBig))
	places, err := ComputePuiseuxPlacesAbove(ext, aRF)
	if err != nil || places == nil || len(places.Places) != 2 {
		t.Fatalf("ComputePuiseuxPlacesAbove(x=%d) failed or did not split: err=%v places=%v", a, err, places)
	}
	yFunc := NewAlgebraicFunction(polynomial.NewPolyOverFieldMonomial(ext.ExtVar, polynomial.NewRationalOne(), 1), ext)
	c0, ok0 := places.Places[0].constantBranchSeriesCoeffs(yFunc, aBig, 1)
	if !ok0 || len(c0) < 1 || c0[0] == nil || c0[0].Sign() == 0 {
		t.Fatalf("constantBranchSeriesCoeffs failed for branch 0 at x=%d", a)
	}
	if c0[0].Sign() > 0 {
		return 0, 1
	}
	return 1, 0
}

func mustDivisor(ext *AlgebraicExtension, build func(d *Divisor)) *Divisor {
	d := NewDivisor(ext)
	build(d)
	return d
}

// ---------------------------------------------------------------------------------------
// A. y^2 = x^5 - x (g=2). P0, P1, Pm1 are the ramified places over x, x-1, x+1.
// ---------------------------------------------------------------------------------------

func TestHyperellipticRiemannRochExact_X5MinusX(t *testing.T) {
	f := polyFromCoeffs(map[int]int64{5: 1, 1: -1})
	basis := buildHyperellipticBasis(t, f)
	ext := basis.Extension
	inf := InfinitePlace(ext)

	P0 := Place{Kind: PlaceFinite, Prime: linearPrime("x", 0), BranchIdx: 0}
	P1 := Place{Kind: PlaceFinite, Prime: linearPrime("x", 1), BranchIdx: 0}
	Pm1 := Place{Kind: PlaceFinite, Prime: linearPrime("x", -1), BranchIdx: 0}

	// L(inf - P0) is empty and supported/exact. The old heuristic code returns {1, x}.
	dInfMinusP0 := mustDivisor(ext, func(d *Divisor) {
		d.AddPlace(inf, 1)
		d.AddPlace(P0, -1)
	})
	space, _, supported, err := hyperellipticRiemannRochExact(dInfMinusP0, basis)
	if err != nil {
		t.Fatalf("hyperellipticRiemannRochExact(inf-P0): unexpected error: %v", err)
	}
	if !supported {
		t.Fatalf("hyperellipticRiemannRochExact(inf-P0): expected supported=true")
	}
	if len(space) != 0 {
		t.Errorf("dim L(inf-P0) = %d, want 0 (old code returns {1,x})", len(space))
	}

	// IsPrincipal(P0 - inf) == false.
	dP0MinusInf := mustDivisor(ext, func(d *Divisor) {
		d.AddPlace(P0, 1)
		d.AddPlace(inf, -1)
	})
	if ok, ierr := IsPrincipal(dP0MinusInf, basis); ierr != nil || ok {
		t.Errorf("IsPrincipal(P0-inf) = (%v, %v), want (false, nil)", ok, ierr)
	}

	// L(2inf - 2P0) has dimension 1; div(x) = 2P0 - 2inf, so IsPrincipal(2P0-2inf) == true.
	d2InfMinus2P0 := mustDivisor(ext, func(d *Divisor) {
		d.AddPlace(inf, 2)
		d.AddPlace(P0, -2)
	})
	space2, _, supported2, err2 := hyperellipticRiemannRochExact(d2InfMinus2P0, basis)
	if err2 != nil || !supported2 {
		t.Fatalf("hyperellipticRiemannRochExact(2inf-2P0): supported=%v err=%v", supported2, err2)
	}
	if len(space2) != 1 {
		t.Errorf("dim L(2inf-2P0) = %d, want 1", len(space2))
	}

	d2P0Minus2Inf := mustDivisor(ext, func(d *Divisor) {
		d.AddPlace(P0, 2)
		d.AddPlace(inf, -2)
	})
	if ok, ierr := IsPrincipal(d2P0Minus2Inf, basis); ierr != nil || !ok {
		t.Errorf("IsPrincipal(2P0-2inf) = (%v, %v), want (true, nil)", ok, ierr)
	}

	// dim L(k*inf) for k=0..8 is 1,1,2,2,3,4,5,6,7 (gaps at 1,3: ord_inf(x)=-2, ord_inf(y)=-5).
	wantDims := []int{1, 1, 2, 2, 3, 4, 5, 6, 7}
	for k, want := range wantDims {
		dk := mustDivisor(ext, func(d *Divisor) {
			if k > 0 {
				d.AddPlace(inf, k)
			}
		})
		spaceK, _, supportedK, errK := hyperellipticRiemannRochExact(dk, basis)
		if errK != nil || !supportedK {
			t.Fatalf("k=%d: supported=%v err=%v", k, supportedK, errK)
		}
		if len(spaceK) != want {
			t.Errorf("dim L(%d*inf) = %d, want %d", k, len(spaceK), want)
		}
	}

	// OrderWithBound (ClassGroupBound = 8 for this curve) returns 2 for each class.
	mkClass := func(build func(d *Divisor)) *DivisorClass {
		return NewDivisorClass(mustDivisor(ext, build), basis)
	}
	orderCases := []struct {
		name  string
		class *DivisorClass
	}{
		{"P0-inf", mkClass(func(d *Divisor) { d.AddPlace(P0, 1); d.AddPlace(inf, -1) })},
		{"P1-inf", mkClass(func(d *Divisor) { d.AddPlace(P1, 1); d.AddPlace(inf, -1) })},
		{"Pm1-inf", mkClass(func(d *Divisor) { d.AddPlace(Pm1, 1); d.AddPlace(inf, -1) })},
		{"P0-P1", mkClass(func(d *Divisor) { d.AddPlace(P0, 1); d.AddPlace(P1, -1) })},
		{"P0+P1-2inf", mkClass(func(d *Divisor) { d.AddPlace(P0, 1); d.AddPlace(P1, 1); d.AddPlace(inf, -2) })},
	}
	for _, tc := range orderCases {
		order, oerr := OrderWithBound(tc.class, basis)
		if oerr != nil {
			t.Errorf("%s: OrderWithBound error: %v", tc.name, oerr)
			continue
		}
		if order != 2 {
			t.Errorf("%s: OrderWithBound = %d, want 2", tc.name, order)
		}
	}
}

// ---------------------------------------------------------------------------------------
// B. y^2 = x^5 + 1 (g=2). Qp=(0,1), Qm=(0,-1) split over x; R ramified over x+1;
//    I2 inert over x-2 (f(2)=33, not a square: degree-2 residue field place).
// ---------------------------------------------------------------------------------------

func TestHyperellipticRiemannRochExact_X5Plus1(t *testing.T) {
	f := polyFromCoeffs(map[int]int64{5: 1, 0: 1})
	basis := buildHyperellipticBasis(t, f)
	ext := basis.Extension
	inf := InfinitePlace(ext)

	plusIdx, minusIdx := splitBranchIndices(t, ext, 0)
	xPrime0 := linearPrime("x", 0)
	Qp := Place{Kind: PlaceFinite, Prime: xPrime0, BranchIdx: plusIdx}
	Qm := Place{Kind: PlaceFinite, Prime: xPrime0, BranchIdx: minusIdx}
	R := Place{Kind: PlaceFinite, Prime: linearPrime("x", -1), BranchIdx: 0}
	I2 := Place{Kind: PlaceFinite, Prime: linearPrime("x", 2), BranchIdx: 0}

	mkClass := func(build func(d *Divisor)) *DivisorClass {
		return NewDivisorClass(mustDivisor(ext, build), basis)
	}
	orderCases := []struct {
		name  string
		class *DivisorClass
		want  int
	}{
		{"Qp-inf", mkClass(func(d *Divisor) { d.AddPlace(Qp, 1); d.AddPlace(inf, -1) }), 5},
		{"Qm-inf", mkClass(func(d *Divisor) { d.AddPlace(Qm, 1); d.AddPlace(inf, -1) }), 5},
		{"R-inf", mkClass(func(d *Divisor) { d.AddPlace(R, 1); d.AddPlace(inf, -1) }), 2},
		{"Qp-R", mkClass(func(d *Divisor) { d.AddPlace(Qp, 1); d.AddPlace(R, -1) }), 10},
	}
	for _, tc := range orderCases {
		order, oerr := OrderWithBound(tc.class, basis)
		if oerr != nil {
			t.Errorf("%s: OrderWithBound error: %v", tc.name, oerr)
			continue
		}
		if order != tc.want {
			t.Errorf("%s: OrderWithBound = %d, want %d", tc.name, order, tc.want)
		}
	}

	// IsPrincipal(Qp+Qm-2inf) == true (div(x) = Qp + Qm - 2inf).
	dQpQmMinus2Inf := mustDivisor(ext, func(d *Divisor) {
		d.AddPlace(Qp, 1)
		d.AddPlace(Qm, 1)
		d.AddPlace(inf, -2)
	})
	if ok, ierr := IsPrincipal(dQpQmMinus2Inf, basis); ierr != nil || !ok {
		t.Errorf("IsPrincipal(Qp+Qm-2inf) = (%v, %v), want (true, nil)", ok, ierr)
	}

	// IsPrincipal(I2 - 2inf) == true (div(x-2) = I2 - 2inf). Raw D.Degree() is -1 here (an
	// inert place has residue degree 2, which raw Degree() does not see) -- this is exactly
	// the case the weighted-degree route in IsPrincipal exists for.
	dI2Minus2Inf := mustDivisor(ext, func(d *Divisor) {
		d.AddPlace(I2, 1)
		d.AddPlace(inf, -2)
	})
	if ok, ierr := IsPrincipal(dI2Minus2Inf, basis); ierr != nil || !ok {
		t.Errorf("IsPrincipal(I2-2inf) = (%v, %v), want (true, nil)", ok, ierr)
	}

	// Riemann-Roch dimension checks: l(D) = deg D - g + 1 whenever deg D >= 2g-1 = 3.
	dimCases := []struct {
		name  string
		build func(d *Divisor)
		want  int
	}{
		{"3inf", func(d *Divisor) { d.AddPlace(inf, 3) }, 2},
		{"2inf+Qp", func(d *Divisor) { d.AddPlace(inf, 2); d.AddPlace(Qp, 1) }, 2},
		{"4inf-Qp", func(d *Divisor) { d.AddPlace(inf, 4); d.AddPlace(Qp, -1) }, 2},
		{"Qp+Qm+R", func(d *Divisor) { d.AddPlace(Qp, 1); d.AddPlace(Qm, 1); d.AddPlace(R, 1) }, 2},
		{"6inf-I2", func(d *Divisor) { d.AddPlace(inf, 6); d.AddPlace(I2, -1) }, 3},
		{"5inf-2Qp", func(d *Divisor) { d.AddPlace(inf, 5); d.AddPlace(Qp, -2) }, 2},
	}
	for _, tc := range dimCases {
		d := mustDivisor(ext, tc.build)
		space, _, supported, derr := hyperellipticRiemannRochExact(d, basis)
		if derr != nil || !supported {
			t.Fatalf("%s: supported=%v err=%v", tc.name, supported, derr)
		}
		if len(space) != tc.want {
			t.Errorf("dim L(%s) = %d, want %d", tc.name, len(space), tc.want)
		}
	}

	// D = inf - Qp - Qm (degree -1) -> dim 0.
	dNeg := mustDivisor(ext, func(d *Divisor) {
		d.AddPlace(inf, 1)
		d.AddPlace(Qp, -1)
		d.AddPlace(Qm, -1)
	})
	spaceNeg, _, supportedNeg, errNeg := hyperellipticRiemannRochExact(dNeg, basis)
	if errNeg != nil || !supportedNeg {
		t.Fatalf("inf-Qp-Qm: supported=%v err=%v", supportedNeg, errNeg)
	}
	if len(spaceNeg) != 0 {
		t.Errorf("dim L(inf-Qp-Qm) = %d, want 0", len(spaceNeg))
	}
}

// ---------------------------------------------------------------------------------------
// C. y^2 = x*(x^2+1)*(x^2+3) = x^5 + 4x^3 + 3x (g=2). R2, R3 ramified over the degree-2
//    factors x^2+1, x^2+3 -- exercises ramified primes of degree > 1.
// ---------------------------------------------------------------------------------------

func TestHyperellipticRiemannRochExact_XTimesQuadraticFactors(t *testing.T) {
	f := polyFromCoeffs(map[int]int64{5: 1, 3: 4, 1: 3})
	basis := buildHyperellipticBasis(t, f)
	ext := basis.Extension
	inf := InfinitePlace(ext)

	R2 := Place{Kind: PlaceFinite, Prime: quadraticPrime("x", 1), BranchIdx: 0}
	R3 := Place{Kind: PlaceFinite, Prime: quadraticPrime("x", 3), BranchIdx: 0}

	dimCases := []struct {
		name  string
		build func(d *Divisor)
		want  int
	}{
		{"5inf-R2", func(d *Divisor) { d.AddPlace(inf, 5); d.AddPlace(R2, -1) }, 2},
		{"2R2", func(d *Divisor) { d.AddPlace(R2, 2) }, 3},
		{"R2+R3-inf", func(d *Divisor) { d.AddPlace(R2, 1); d.AddPlace(R3, 1); d.AddPlace(inf, -1) }, 2},
	}
	for _, tc := range dimCases {
		d := mustDivisor(ext, tc.build)
		space, _, supported, derr := hyperellipticRiemannRochExact(d, basis)
		if derr != nil || !supported {
			t.Fatalf("%s: supported=%v err=%v", tc.name, supported, derr)
		}
		if len(space) != tc.want {
			t.Errorf("dim L(%s) = %d, want %d", tc.name, len(space), tc.want)
		}
	}

	// IsPrincipal(R2-2inf) == false: div(x^2+1) = 2R2-4inf, so R2-2inf is 2-torsion; it would
	// be principal only if some F in L(2inf) = <1,x> vanished at R2, impossible for a linear
	// x-c on the degree-2 place over x^2+1.
	dR2Minus2Inf := mustDivisor(ext, func(d *Divisor) {
		d.AddPlace(R2, 1)
		d.AddPlace(inf, -2)
	})
	if ok, ierr := IsPrincipal(dR2Minus2Inf, basis); ierr != nil {
		t.Errorf("IsPrincipal(R2-2inf) error: %v", ierr)
	} else if ok {
		t.Errorf("IsPrincipal(R2-2inf) = true, want false")
	}

	// IsPrincipal(2R2-4inf) == true (div(x^2+1) = 2R2-4inf).
	d2R2Minus4Inf := mustDivisor(ext, func(d *Divisor) {
		d.AddPlace(R2, 2)
		d.AddPlace(inf, -4)
	})
	if ok, ierr := IsPrincipal(d2R2Minus4Inf, basis); ierr != nil || !ok {
		t.Errorf("IsPrincipal(2R2-4inf) = (%v, %v), want (true, nil)", ok, ierr)
	}
}

// ---------------------------------------------------------------------------------------
// D. Unsupported shapes fall back to the old heuristic behaviour rather than claiming an
//    exact (and possibly wrong) answer.
// ---------------------------------------------------------------------------------------

func TestHyperellipticRiemannRochExact_UnsupportedShapesFallBack(t *testing.T) {
	// y^2 = x^6+1: even-degree radicand -> two places at infinity, outside this file's scope.
	f := polyFromCoeffs(map[int]int64{6: 1, 0: 1})
	basis := buildHyperellipticBasis(t, f)
	ext := basis.Extension

	d := mustDivisor(ext, func(d *Divisor) {
		d.AddPlace(InfinitePlace(ext), 1)
	})
	_, _, supported, err := hyperellipticRiemannRochExact(d, basis)
	if err != nil {
		t.Fatalf("hyperellipticRiemannRochExact: unexpected error: %v", err)
	}
	if supported {
		t.Errorf("hyperellipticRiemannRochExact: expected supported=false for an even-degree radicand")
	}

	// inf_0 - inf_1 (BranchIdx 0 minus BranchIdx 1 at infinity) is a class of order 3
	// (div(y-x^3) = 3*inf_+ - 3*inf_-), hence not itself principal. Regardless of exactness,
	// IsPrincipal must not claim (true, nil) for it.
	inf0 := Place{Kind: PlaceInfinite, Prime: nil, BranchIdx: 0}
	inf1 := Place{Kind: PlaceInfinite, Prime: nil, BranchIdx: 1}
	dInf01 := mustDivisor(ext, func(d *Divisor) {
		d.AddPlace(inf0, 1)
		d.AddPlace(inf1, -1)
	})
	if ok, ierr := IsPrincipal(dInf01, basis); ok && ierr == nil {
		t.Errorf("IsPrincipal(inf_0-inf_1) = (true, nil), want (false, _) or a non-nil error")
	}

	// A reducible "prime" dividing f is several ramified places, not one: x^2-1 on y^2 = x^5-x
	// is the two places over x = 1 and x = -1. It must be declined, not read as one degree-2
	// place (which would impose the wrong vanishing conditions and weight it with degree 2).
	oddBasis := buildHyperellipticBasis(t, polyFromCoeffs(map[int]int64{5: 1, 1: -1}))
	oddExt := oddBasis.Extension
	reducible := mustDivisor(oddExt, func(d *Divisor) {
		d.AddPlace(Place{Kind: PlaceFinite, Prime: quadraticPrime("x", -1), BranchIdx: 0}, -1)
		d.AddPlace(InfinitePlace(oddExt), 2)
	})
	if _, _, supported, rerr := hyperellipticRiemannRochExact(reducible, oddBasis); rerr != nil || supported {
		t.Errorf("reducible prime x^2-1: supported=%v err=%v, want supported=false and no error", supported, rerr)
	}
}
