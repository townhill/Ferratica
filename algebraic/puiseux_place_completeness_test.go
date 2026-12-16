package algebraic

import (
	"math/big"
	"sort"
	"testing"

	"ferratica/polynomial"
)

// Ferratica-lk3l: the permanent replacement for the throwaway place-set audit.
//
// The fundamental identity for the places above a point x = a of a degree-n plane model is
//
//	sum_P e_P = n,
//
// counted over the CYCLES of the Puiseux expansion (Schultz, pdf/done/IntegrationOnCurves.md:54:
// an expansion of ramification r "gives r solutions for y", and it is the cycles "whose values of
// r total n"). Emitting one place per characteristic root broke this in exactly the ramified
// cases -- y^2 = x above x = 0 reported TWO places of e = 2, so the total was 4 instead of 2 --
// and every consumer that sums over places (residue divisors, residue sums, Trager formula (7))
// silently doubled.
//
// SCOPE. The cases below are hand-derived and all lie inside the represented coefficient field:
// either the radicand VANISHES at the point (one totally ramified place, e = n), or n = 2 and
// the value is a perfect square (two unramified places). Points whose branches need an algebraic
// leading Puiseux coefficient -- y^2 = x above x = 2 (y = +/-sqrt 2), or ANY unramified point of
// a degree >= 3 model, where the conjugate roots are complex -- return an INCOMPLETE place set
// today. That is the separate silent-incompleteness gap tracked as Ferratica-q4zy, not
// something this fix introduces or repairs, so it is deliberately outside this table. Concrete
// excluded shapes, for the record: y^2 = 1-x^2 above x = +/-1 (leading coefficient sqrt 2),
// y^3 = x^3-1 above x = 1 (cube root of 3), and every degree >= 3 model at a point where the
// radicand does not vanish.
func TestPuiseuxPlaceSetsAreComplete(t *testing.T) {
	x := polynomial.NewPolyOverFieldVar("x")
	one := polynomial.NewPolyOverFieldConst(polynomial.NewRationalOne())
	konst := func(n int64) *polynomial.PolyOverField {
		return polynomial.NewPolyOverFieldConst(polynomial.NewRationalConst(big.NewRat(n, 1)))
	}

	cases := []struct {
		name       string
		deg        int
		g          *polynomial.PolyOverField // curve is y^deg = g(x)
		at         *big.Rat
		wantPlaces int
		wantE      []int // ramification of each place, in any order
	}{
		// Radicand vanishes: one totally ramified place, e = deg.
		{"y^2=x @0", 2, x, big.NewRat(0, 1), 1, []int{2}},
		{"y^2=x^3 @0", 2, polynomial.PolyPow(x, 3), big.NewRat(0, 1), 1, []int{2}},
		{"y^2=x^3+x @0", 2, polynomial.PolyPow(x, 3).Add(x), big.NewRat(0, 1), 1, []int{2}},
		{"y^3=x^2 @0", 3, x.Mul(x), big.NewRat(0, 1), 1, []int{3}},
		{"y^3=x^4 @0", 3, polynomial.PolyPow(x, 4), big.NewRat(0, 1), 1, []int{3}},
		{"y^4=x @0", 4, x, big.NewRat(0, 1), 1, []int{4}},
		{"y^4=x^3 @0", 4, polynomial.PolyPow(x, 3), big.NewRat(0, 1), 1, []int{4}},

		// Degree 2, value a perfect square: two unramified places.
		{"y^2=x @1", 2, x, big.NewRat(1, 1), 2, []int{1, 1}},
		{"y^2=x @4", 2, x, big.NewRat(4, 1), 2, []int{1, 1}},
		{"y^2=x^3 @1", 2, polynomial.PolyPow(x, 3), big.NewRat(1, 1), 2, []int{1, 1}},
		{"y^2=1-x^2 @0", 2, one.Sub(x.Mul(x)), big.NewRat(0, 1), 2, []int{1, 1}},
		// x = 9/4 makes x^2-2 = 49/16 = (7/4)^2, so both branches are rational.
		{"y^2=x^2-2 @9/4", 2, x.Mul(x).Sub(konst(2)), big.NewRat(9, 4), 2, []int{1, 1}},
	}

	for _, tc := range cases {
		tc := tc
		t.Run(tc.name, func(t *testing.T) {
			minPoly := polynomial.NewPolyOverFieldMonomial("y", polynomial.NewRationalOne(), tc.deg).
				Add(polynomial.NewPolyOverFieldConst(polynomial.NewRationalFunc(
					tc.g.Neg().ToPolyMV(), polynomial.NewPolyConst(big.NewRat(1, 1)))))
			ext := NewAlgebraicExtension(minPoly, "x", "y")

			places, err := ComputePuiseuxPlacesAbove(ext, polynomial.NewRationalConst(tc.at))
			if err != nil || places == nil {
				t.Fatalf("ComputePuiseuxPlacesAbove: %v", err)
			}
			if len(places.Places) != tc.wantPlaces {
				t.Fatalf("%d places, want %d", len(places.Places), tc.wantPlaces)
			}
			sum := 0
			gotE := make([]int, 0, len(places.Places))
			for _, p := range places.Places {
				sum += p.Ramification
				gotE = append(gotE, p.Ramification)
			}
			sort.Ints(gotE)
			wantE := append([]int(nil), tc.wantE...)
			sort.Ints(wantE)
			if len(gotE) != len(wantE) {
				t.Fatalf("ramifications %v, want %v", gotE, wantE)
			}
			for i := range gotE {
				if gotE[i] != wantE[i] {
					t.Fatalf("ramifications %v, want %v", gotE, wantE)
				}
			}
			if sum != tc.deg {
				t.Fatalf("sum(e_P) = %d, want deg_y = %d", sum, tc.deg)
			}
			if !places.IsComplete() {
				t.Fatalf("IsComplete() false with total %d and expected degree %d",
					places.TotalRamification, places.ExpectedDegree)
			}
		})
	}
}
