package algebraic

import (
	"errors"
	"math/big"
	"testing"

	"ferratica/polynomial"
)

// Ferratica-76gu: places above a point must account for the whole degree.
//
// Above every point the cycles' ramification indices total n = deg_y(F)
// (Schultz, pdf/done/IntegrationOnCurves.md:54). Nothing used to check that, and the branch
// producers are rational-only and silently drop what they cannot represent, so a place set
// could come back partial with no error and every sum over places would be short.

// curveAbove builds the extension for y^d - g(x) and returns the places above x = a.
func curveAbove(t *testing.T, deg int, g *polynomial.PolyOverField, a *big.Rat) *PuiseuxPlaceCollection {
	t.Helper()
	minPoly := polynomial.NewPolyOverFieldMonomial("y", polynomial.NewRationalOne(), deg)
	minPoly = minPoly.Add(polynomial.NewPolyOverFieldConst(
		polynomial.NewRationalFunc(g.Neg().ToPolyMV(), polynomial.NewPolyConst(big.NewRat(1, 1)))))
	ext := NewAlgebraicExtension(minPoly, "x", "y")
	places, err := ComputePuiseuxPlacesAbove(ext, polynomial.NewRationalConst(a))
	if err != nil {
		t.Fatalf("ComputePuiseuxPlacesAbove: %v", err)
	}
	if places == nil {
		t.Fatalf("nil place collection")
	}
	return places
}

// TestPlaceCollectionAccountingIsConsistent checks the bookkeeping itself: the recorded totals
// must agree with the returned places and with deg_y(F). This holds regardless of whether the
// set is complete, so it stays valid as the two known causes of incompleteness are fixed.
func TestPlaceCollectionAccountingIsConsistent(t *testing.T) {
	x := polynomial.NewPolyOverFieldVar("x")
	one := polynomial.NewPolyOverFieldConst(polynomial.NewRationalOne())

	cases := []struct {
		name string
		deg  int
		g    *polynomial.PolyOverField
		a    *big.Rat
	}{
		{"y^2=1-x^2 at 0", 2, one.Sub(x.Mul(x)), new(big.Rat)},
		{"y^2=1-x^2 at 1", 2, one.Sub(x.Mul(x)), big.NewRat(1, 1)},
		{"y^2=x at 0", 2, x, new(big.Rat)},
		{"y^3=x at 1", 3, x, big.NewRat(1, 1)},
		{"y^3=x^2+1 at 1", 3, x.Mul(x).Add(one), big.NewRat(1, 1)},
	}
	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			places := curveAbove(t, tc.deg, tc.g, tc.a)
			// TotalRamification is sum(e_P f_P) (Ferratica-0y53q.7: places of residue
			// degree > 1 are listed now, so sum(e_P) alone no longer measures the degree).
			sum := 0
			for _, p := range places.Places {
				e := p.Ramification
				if e <= 0 {
					e = 1
				}
				sum += e * p.residueDegreeOrOne()
			}
			if places.TotalRamification != sum {
				t.Fatalf("TotalRamification = %d but the places sum to %d",
					places.TotalRamification, sum)
			}
			if places.ExpectedDegree != tc.deg {
				t.Fatalf("ExpectedDegree = %d, want deg_y = %d", places.ExpectedDegree, tc.deg)
			}
			// IsComplete implies the Fundamental Equality, and every fixture here is certified.
			if places.IsComplete() && sum != tc.deg {
				t.Fatalf("IsComplete() with sum(e_P f_P)=%d, deg_y=%d", sum, tc.deg)
			}
			if !places.IsComplete() {
				t.Fatalf("%s is not certified complete: %v", tc.name, places.RequireComplete())
			}
			// RequireComplete must agree with IsComplete, and wrap the sentinel when it fails.
			err := places.RequireComplete()
			if places.IsComplete() != (err == nil) {
				t.Fatalf("RequireComplete() = %v disagrees with IsComplete() = %v",
					err, places.IsComplete())
			}
			if err != nil && !errors.Is(err, ErrIncompletePlaceSet) {
				t.Fatalf("RequireComplete() = %v, want it to wrap ErrIncompletePlaceSet", err)
			}
		})
	}
}

// TestPlaceCollectionCompleteCase pins a curve whose place set IS complete, so the check cannot
// be satisfied by always reporting incomplete.
func TestPlaceCollectionCompleteCase(t *testing.T) {
	x := polynomial.NewPolyOverFieldVar("x")
	one := polynomial.NewPolyOverFieldConst(polynomial.NewRationalOne())

	// y^2 = 1 - x^2 above x = 0: two unramified places (y = +/-1), sum(e_P) = 2 = deg_y.
	places := curveAbove(t, 2, one.Sub(x.Mul(x)), new(big.Rat))
	if len(places.Places) != 2 {
		t.Fatalf("expected 2 places above x=0, got %d", len(places.Places))
	}
	if !places.IsComplete() {
		t.Fatalf("y^2=1-x^2 above x=0 must be complete: sum(e_P)=%d deg_y=%d",
			places.TotalRamification, places.ExpectedDegree)
	}
	if err := places.RequireComplete(); err != nil {
		t.Fatalf("RequireComplete() = %v, want nil", err)
	}
}

// TestPlaceCollectionDetectsMissingPlaces pins the under-count that motivated this check.
//
// y^3 = x^2 + 1 above x = 1 needs y = 2^(1/3); the rational-only producers returned NO places at
// all there. Since Ferratica-0y53q.7 the Newton-certified list holds its one place, of
// residue degree 3 (y^3 - 2 is irreducible), and the set is complete. A set that still cannot be
// certified must be REPORTED: (y - x)^2 = x^3 above x = 0, whose residual polynomial (c - 1)^2 has
// a repeated factor (the branches are not separated at first order).
func TestPlaceCollectionDetectsMissingPlaces(t *testing.T) {
	x := polynomial.NewPolyOverFieldVar("x")
	one := polynomial.NewPolyOverFieldConst(polynomial.NewRationalOne())

	cubic := curveAbove(t, 3, x.Mul(x).Add(one), big.NewRat(1, 1))
	if !cubic.IsComplete() || len(cubic.Places) != 1 || cubic.Places[0].ResidueDegree != 3 {
		t.Fatalf("y^3=x^2+1 above x=1: want one complete place of residue degree 3, got %d places, %v",
			len(cubic.Places), cubic.RequireComplete())
	}

	// (y - x)^2 - x^3 = y^2 - 2x y + x^2 - x^3.
	minPoly := polynomial.NewPolyOverFieldMonomial("y", polynomial.NewRationalOne(), 2).
		Add(polynomial.NewPolyOverFieldMonomial("y", polynomial.NewRationalFunc(x.Neg().Add(x.Neg()).ToPolyMV(), polynomial.NewPolyConst(big.NewRat(1, 1))), 1)).
		Add(polynomial.NewPolyOverFieldConst(polynomial.NewRationalFunc(x.Mul(x).Sub(x.Mul(x).Mul(x)).ToPolyMV(), polynomial.NewPolyConst(big.NewRat(1, 1)))))
	places, perr := ComputePuiseuxPlacesAbove(NewAlgebraicExtension(minPoly, "x", "y"), polynomial.NewRationalConst(new(big.Rat)))
	if perr != nil || places == nil {
		t.Fatalf("ComputePuiseuxPlacesAbove: %v", perr)
	}
	if places.IsComplete() {
		t.Fatalf("(y-x)^2=x^3 above x=0 cannot be certified at first order: sum=%d deg_y=%d places=%d",
			places.TotalRamification, places.ExpectedDegree, len(places.Places))
	}
	err := places.RequireComplete()
	if err == nil {
		t.Fatalf("RequireComplete() = nil for a place set missing every place")
	}
	if !errors.Is(err, ErrIncompletePlaceSet) {
		t.Fatalf("RequireComplete() = %v, want it to wrap ErrIncompletePlaceSet", err)
	}
}

// TestPlaceCollectionNilAndDegenerate: a missing collection or an undetermined degree must be
// reported as incomplete, never as vacuously complete.
func TestPlaceCollectionNilAndDegenerate(t *testing.T) {
	var nilColl *PuiseuxPlaceCollection
	if nilColl.IsComplete() {
		t.Fatalf("nil collection reported complete")
	}
	if err := nilColl.RequireComplete(); err == nil || !errors.Is(err, ErrIncompletePlaceSet) {
		t.Fatalf("nil collection RequireComplete() = %v", err)
	}
	// ExpectedDegree = 0 means the degree was never determined: 0 == 0 must NOT read as complete.
	degenerate := &PuiseuxPlaceCollection{}
	if degenerate.IsComplete() {
		t.Fatalf("collection with undetermined degree reported complete")
	}
	if err := degenerate.RequireComplete(); err == nil {
		t.Fatalf("collection with undetermined degree RequireComplete() = nil")
	}
}
