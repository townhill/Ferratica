package algebraic

import (
	"math/big"
	"testing"

	"ferratica/polynomial"
)

// Ferratica-lk3l / 42lj: a ramified edge is ONE place per cycle, and the residue there
// carries the ramification factor r.
//
// Schultz (pdf/done/IntegrationOnCurves.md:54): an expansion of ramification r "gives r solutions
// for y", and it is the cycles, not the solutions, "whose values of r total n". Emitting one place
// per characteristic root duplicated every even-ramification place, so sums over places doubled.
// Independently, the finite residue polynomial implemented eq (4.10) with r = 1, so residues at
// those places were short by the same factor. The two errors cancelled; both are fixed here.

func lk3lRadicalCurve(t *testing.T, deg int, g *polynomial.PolyOverField) *AlgebraicExtension {
	t.Helper()
	minPoly := polynomial.NewPolyOverFieldMonomial("y", polynomial.NewRationalOne(), deg)
	minPoly = minPoly.Add(polynomial.NewPolyOverFieldConst(
		polynomial.NewRationalFunc(g.Neg().ToPolyMV(), polynomial.NewPolyConst(big.NewRat(1, 1)))))
	return NewAlgebraicExtension(minPoly, "x", "y")
}

// TestRamifiedEdgeYieldsOneCyclePerPlace pins the place counts and sum(e_P) = deg_y(F).
func TestRamifiedEdgeYieldsOneCyclePerPlace(t *testing.T) {
	x := polynomial.NewPolyOverFieldVar("x")

	cases := []struct {
		name       string
		deg        int
		g          *polynomial.PolyOverField
		wantPlaces int
		wantE      int
	}{
		// y^2 = x: the field is Q(y) with x = y^2; exactly ONE place over x = 0, e = 2.
		{"y^2=x", 2, x, 1, 2},
		// y^2 = x^3 (cusp): exp 3/2, roots +/-1 are one cycle.
		{"y^2=x^3", 2, polynomial.PolyPow(x, 3), 1, 2},
		// y^3 = x^2: odd ramification, only the rational root c = 1; already one place.
		{"y^3=x^2", 3, x.Mul(x), 1, 3},
	}
	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			ext := lk3lRadicalCurve(t, tc.deg, tc.g)
			places, err := ComputePuiseuxPlacesAbove(ext, polynomial.NewRationalZero())
			if err != nil || places == nil {
				t.Fatalf("ComputePuiseuxPlacesAbove: %v", err)
			}
			if len(places.Places) != tc.wantPlaces {
				got := make([]string, 0, len(places.Places))
				for _, p := range places.Places {
					got = append(got, p.PuiseuxBranch.Coefficients[0].RatString())
				}
				t.Fatalf("got %d places (leading coeffs %v), want %d: the r determinations of a "+
					"ramified expansion are ONE cycle", len(places.Places), got, tc.wantPlaces)
			}
			if e := places.Places[0].Ramification; e != tc.wantE {
				t.Fatalf("ramification %d, want %d", e, tc.wantE)
			}
			if !places.IsComplete() {
				t.Fatalf("sum(e_P)=%d must equal deg_y=%d",
					places.TotalRamification, places.ExpectedDegree)
			}
		})
	}
}

// TestUnramifiedPlacesAreNotCollapsed guards the other direction: distinct constant branches are
// genuinely distinct places and must NOT be merged by the sign-deduplication. On y^2 = 1 - x^2
// above x = 0 the roots +/-1 sit on UNRAMIFIED branches, so they are two places.
func TestUnramifiedPlacesAreNotCollapsed(t *testing.T) {
	x := polynomial.NewPolyOverFieldVar("x")
	one := polynomial.NewPolyOverFieldConst(polynomial.NewRationalOne())

	ext := lk3lRadicalCurve(t, 2, one.Sub(x.Mul(x)))
	places, err := ComputePuiseuxPlacesAbove(ext, polynomial.NewRationalZero())
	if err != nil || places == nil {
		t.Fatalf("ComputePuiseuxPlacesAbove: %v", err)
	}
	if len(places.Places) != 2 {
		t.Fatalf("y^2=1-x^2 above x=0 must keep TWO unramified places, got %d", len(places.Places))
	}
	for i, p := range places.Places {
		if p.Ramification != 1 {
			t.Fatalf("place %d ramification %d, want 1", i, p.Ramification)
		}
	}
	if !places.IsComplete() {
		t.Fatalf("sum(e_P)=%d must equal deg_y=%d",
			places.TotalRamification, places.ExpectedDegree)
	}
}

// TestRamifiedResidueSumMatchesHandComputation is the value-level oracle.
//
// On y^2 = x the function field is Q(y) with x = y^2, so f = 1/x = 1/y^2 and dx = 2y dy give
// f dx = 2 dy/y, whose residue at the place over x = 0 is 2 (and -2 at infinity, summing to zero
// as the residue theorem requires). The Puiseux formula agrees: e = 2, t = y, res = e*[t^-e]f = 2.
//
// Before the cycle fix the two duplicated places each reported 2 and the sum was 4 -- exactly
// double, which is how an over-counted place set corrupts a residue sum.
func TestRamifiedResidueSumMatchesHandComputation(t *testing.T) {
	x := polynomial.NewPolyOverFieldVar("x")
	ext := lk3lRadicalCurve(t, 2, x)

	places, err := ComputePuiseuxPlacesAbove(ext, polynomial.NewRationalZero())
	if err != nil || places == nil || len(places.Places) == 0 {
		t.Fatalf("ComputePuiseuxPlacesAbove: %v", err)
	}

	coeff := polynomial.NewRationalFunc(
		polynomial.NewPolyVar("x"), polynomial.NewPolyConst(big.NewRat(1, 1))).Inv()
	f := NewAlgebraicFunction(polynomial.NewPolyOverFieldConst(coeff), ext) // f = 1/x

	sum := new(big.Rat)
	for i, p := range places.Places {
		res, rerr := computePuiseuxResidue(f, p, nil)
		if rerr != nil {
			t.Fatalf("residue at place %d: %v", i, rerr)
		}
		r, ok := ratFromConstRationalFunc(res)
		if !ok {
			t.Fatalf("residue at place %d is not a rational constant: %v", i, res)
		}
		sum.Add(sum, r)
	}

	want := big.NewRat(2, 1)
	if sum.Cmp(want) != 0 {
		extra := ""
		if sum.Cmp(new(big.Rat).Mul(want, big.NewRat(2, 1))) == 0 {
			extra = " (exactly double: the place set is over-counted)"
		}
		t.Fatalf("sum of residues of dx/x over places above x=0 = %v, want %v%s", sum, want, extra)
	}
}

// TestResiduePolynomialAgreesWithPuiseuxResidueAtRamifiedPlace is the 42lj oracle: the two
// residue computations in the codebase must AGREE.
//
// On y^2 = x^3 with f = 1/x the place over x = 0 has e = 2 and the residue is 2 (normalize
// x = t^2, y = t^3, then f dx = 2 dt/t). computePuiseuxResidue always reported 2; the residue
// polynomial R(z) reported 1, because it implemented Schultz eq (4.10) with r = 1 -- Trager's
// assumption that branch places carry no poles, violated precisely here. R(z) must now be
// (z-2)^2, i.e. the residue 2.
func TestResiduePolynomialAgreesWithPuiseuxResidueAtRamifiedPlace(t *testing.T) {
	x := polynomial.NewPolyOverFieldVar("x")
	ext := lk3lRadicalCurve(t, 2, polynomial.PolyPow(x, 3))
	basis, err := ComputeIntegralBasis(ext)
	if err != nil {
		t.Fatalf("ComputeIntegralBasis: %v", err)
	}

	// f = 1/x, written as A/denom with A = 1 and denom = x.
	A := NewAlgebraicFunction(polynomial.NewPolyOverFieldConst(polynomial.NewRationalOne()), ext)
	denom := polynomial.NewPolyOverFieldVar("x")

	_, Rz, _, err := computeResiduePolynomialWithRamification(A, denom, basis, nil, nil)
	if err != nil {
		t.Fatalf("computeResiduePolynomialWithRamification: %v", err)
	}
	if Rz == nil || Rz.IsZero() {
		t.Fatalf("empty residue polynomial")
	}

	// R(2) must vanish and R(1) must not: the residue is 2, not the r = 1 value 1.
	at := func(v int64) *polynomial.RationalFunc {
		out, evalErr := evalPolyOverFieldAtRat(Rz, "z", big.NewRat(v, 1))
		if evalErr != nil {
			t.Fatalf("evaluating R(z) at %d: %v", v, evalErr)
		}
		return out
	}
	if r2 := at(2); r2 == nil || !r2.IsZero() {
		t.Fatalf("R(2) = %v, want 0: the residue at the ramified place is 2 (f dx = 2 dt/t); "+
			"R(z) = %v", r2, Rz)
	}
	if r1 := at(1); r1 != nil && r1.IsZero() {
		t.Fatalf("R(1) = 0, i.e. R(z) still carries the r=1 residue that omits the "+
			"ramification factor; R(z) = %v", Rz)
	}

	// And the Puiseux side must report the same 2.
	places, err := ComputePuiseuxPlacesAbove(ext, polynomial.NewRationalZero())
	if err != nil || places == nil || len(places.Places) != 1 {
		t.Fatalf("expected one place above x=0 on the cusp: %v", err)
	}
	coeff := polynomial.NewRationalFunc(
		polynomial.NewPolyVar("x"), polynomial.NewPolyConst(big.NewRat(1, 1))).Inv()
	f := NewAlgebraicFunction(polynomial.NewPolyOverFieldConst(coeff), ext)
	res, err := computePuiseuxResidue(f, places.Places[0], nil)
	if err != nil {
		t.Fatalf("computePuiseuxResidue: %v", err)
	}
	got, ok := ratFromConstRationalFunc(res)
	if !ok || got.Cmp(big.NewRat(2, 1)) != 0 {
		t.Fatalf("Puiseux residue = %v, want 2 -- the two residue paths must agree", res)
	}
}
