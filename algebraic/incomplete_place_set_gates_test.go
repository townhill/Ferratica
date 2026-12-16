package algebraic

import (
	"math/big"
	"testing"

	"ferratica/polynomial"
)

// Ferratica-q4zy: the branch producers are rational-only, so a place whose leading
// Puiseux coefficient is irrational is dropped SILENTLY, and a place of residue degree > 1 is
// never enumerated at all. Any conclusion drawn from the ABSENCE of a property across all places
// above a point is therefore unfounded on such a set.
//
// computeResiduePolynomialAtInfinity had exactly that shape: it suppressed the infinity residue
// polynomial when no visible place carried a residue. The missing place may be the one that
// does, and suppressing then drops a genuine logarithmic term, so the shortcut now requires
// IsComplete(). The gate can only cost work, never an answer.

// TestIncompletePlaceSetsStillOccur pins that the hazard is live, so the gate is not vacuous.
//
// The three shapes this test used to pin -- y^2 = 1-x^2 above 1 (sqrt 2), y^3 = x above 1 (a
// degree-2 residue field) and y^2 = x^3+1 above -1 (sqrt 3) -- are COMPLETE since
// Ferratica-0y53q.7 (the Newton-certified place list; finite_point_places_test.go pins
// them). What remains unrepresentable is a residual polynomial with a REPEATED factor, where the
// branches are not separated at first order and the place structure needs a second Newton
// polygon: (y - x)^2 = x^3 and (y - x)^2 = x^4 (2 + x) above x = 0.
func TestIncompletePlaceSetsStillOccur(t *testing.T) {
	x := polynomial.NewPolyOverFieldVar("x")
	cst := func(n int64) *polynomial.PolyOverField {
		return polynomial.NewPolyOverFieldConst(polynomial.NewRationalConst(big.NewRat(n, 1)))
	}
	// (y - x)^2 = r(x):  y^2 - 2x y + (x^2 - r).
	model := func(r *polynomial.PolyOverField) *AlgebraicExtension {
		lin := x.Mul(cst(-2))
		c0 := x.Mul(x).Sub(r)
		minPoly := polynomial.NewPolyOverFieldMonomial("y", polynomial.NewRationalOne(), 2).
			Add(polynomial.NewPolyOverFieldMonomial("y", polynomial.NewRationalFunc(lin.ToPolyMV(), polynomial.NewPolyConst(big.NewRat(1, 1))), 1)).
			Add(polynomial.NewPolyOverFieldConst(polynomial.NewRationalFunc(c0.ToPolyMV(), polynomial.NewPolyConst(big.NewRat(1, 1)))))
		return NewAlgebraicExtension(minPoly, "x", "y")
	}
	cases := []struct {
		name string
		ext  *AlgebraicExtension
	}{
		{"(y-x)^2=x^3 @0", model(polynomial.PolyPow(x, 3))},
		{"(y-x)^2=x^4(2+x) @0", model(polynomial.PolyPow(x, 4).Mul(x.Add(cst(2))))},
	}
	for _, tc := range cases {
		tc := tc
		t.Run(tc.name, func(t *testing.T) {
			places, err := ComputePuiseuxPlacesAbove(tc.ext, polynomial.NewRationalConst(new(big.Rat)))
			if err != nil {
				t.Fatalf("ComputePuiseuxPlacesAbove: %v", err)
			}
			if places.IsComplete() {
				t.Fatalf("%s is now complete (total %d of %d) -- the repeated residual factor is "+
					"resolved; re-point or retire this test", tc.name, places.TotalRamification, places.ExpectedDegree)
			}
			if err := places.RequireComplete(); err == nil {
				t.Fatalf("RequireComplete must report the partial set")
			}
		})
	}
}

// TestResidueAtInfinitySuppressionNeedsCompletePlaceSet pins the gate itself: on a curve whose
// infinite place set is incomplete, the "no visible residue, emit nothing" shortcut must not
// fire. The observable consequence is that the residue polynomial at infinity is CONSTRUCTED
// rather than suppressed, so its absence can no longer be an artefact of a partial place set.
func TestResidueAtInfinitySuppressionNeedsCompletePlaceSet(t *testing.T) {
	// (y−x)²=x. With t=1/x, the integral reciprocal model is
	// (Y−t)²=t³, a repeated initial root. The old y³=x+1 fixture
	// has a complete place set and no longer exercises this guard.
	x := polynomial.NewRationalFunc(polynomial.NewPolyVar("x"), polynomial.NewPolyConst(big.NewRat(1, 1)))
	one := polynomial.NewRationalOne()
	m := polynomial.NewPolyOverFieldMonomial("y", one, 2).
		Sub(polynomial.NewPolyOverFieldMonomial("y", x.Add(x), 1)).
		Add(polynomial.NewPolyOverFieldConst(x.Mul(x).Sub(x)))
	ext := NewAlgebraicExtension(m, "x", "y")
	rec, err := reciprocalExtension(ext)
	if err != nil {
		t.Fatal(err)
	}
	rec, _, _, err = integralGeneratorModel(rec)
	if err != nil {
		t.Fatal(err)
	}
	places, err := ComputePuiseuxPlacesAbove(rec, polynomial.NewRationalZero())
	if err != nil || places == nil {
		t.Fatalf("reciprocal places: %v", err)
	}
	if places.IsComplete() || places.RequireComplete() == nil {
		t.Fatalf("expected unresolved repeated root in %v, got %d/%d", rec.MinimalPoly, places.TotalRamification, places.ExpectedDegree)
	}
	// dx/x has nonzero residue above infinity. Check the actual
	// computation as well as the completeness predicate.
	basis, err := ComputeIntegralBasis(ext)
	if err != nil {
		t.Fatal(err)
	}
	field := polynomial.NewDifferentialField("x")
	f := NewAlgebraicFunction(polynomial.NewPolyOverFieldConst(x.Inv()), ext)
	r, err := computeResiduePolynomialAtInfinity(f, basis, field.DerivOp, field)
	if err != nil || r == nil || r.Degree() < 1 || r.Const == nil || r.Const.IsZero() {
		t.Fatalf("suppressed the nonzero infinity residue: %v, %v", r, err)
	}
}
