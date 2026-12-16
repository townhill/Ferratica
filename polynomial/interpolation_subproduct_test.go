package polynomial

import (
	"math/big"
	"testing"
)

func mustEvalPolyAtRat(t *testing.T, p *PolyOverField, x *big.Rat) *big.Rat {
	t.Helper()
	v, ok := primitiveCancellationEvalAtRat(p, x)
	if !ok {
		t.Fatalf("failed to evaluate polynomial %s at x=%s", p.String(), x.RatString())
	}
	return v
}

func TestSubproductEvaluateMatchesDirect(t *testing.T) {
	p := polyFromIntCoeffs("z", 5, -11, 0, 7, -9, 0, 0, 3) // 3z^7 -9z^4 + 7z^3 -11z + 5
	xs := []*big.Rat{
		big.NewRat(-5, 2),
		big.NewRat(-1, 1),
		big.NewRat(-2, 3),
		big.NewRat(0, 1),
		big.NewRat(1, 2),
		big.NewRat(2, 1),
		big.NewRat(7, 3),
		big.NewRat(11, 4),
	}

	got, err := evaluatePolyAtPointsSubproduct(p, xs, "z")
	if err != nil {
		t.Fatalf("evaluatePolyAtPointsSubproduct failed: %v", err)
	}
	if len(got) != len(xs) {
		t.Fatalf("wrong result length: got %d want %d", len(got), len(xs))
	}
	for i, x := range xs {
		want := mustEvalPolyAtRat(t, p, x)
		if got[i].Cmp(want) != 0 {
			t.Fatalf("value mismatch at x=%s: got %s want %s", x.RatString(), got[i].RatString(), want.RatString())
		}
	}
}

func TestInterpolateSubproductMatchesLagrange(t *testing.T) {
	orig := polyFromIntCoeffs("z", -3, 9, 0, -4, 7, 0, 2, -1, 1)
	points := map[*big.Rat]*big.Rat{
		big.NewRat(-5, 2): mustEvalPolyAtRat(t, orig, big.NewRat(-5, 2)),
		big.NewRat(-2, 1): mustEvalPolyAtRat(t, orig, big.NewRat(-2, 1)),
		big.NewRat(-1, 2): mustEvalPolyAtRat(t, orig, big.NewRat(-1, 2)),
		big.NewRat(0, 1):  mustEvalPolyAtRat(t, orig, big.NewRat(0, 1)),
		big.NewRat(1, 3):  mustEvalPolyAtRat(t, orig, big.NewRat(1, 3)),
		big.NewRat(1, 1):  mustEvalPolyAtRat(t, orig, big.NewRat(1, 1)),
		big.NewRat(3, 2):  mustEvalPolyAtRat(t, orig, big.NewRat(3, 2)),
		big.NewRat(2, 1):  mustEvalPolyAtRat(t, orig, big.NewRat(2, 1)),
		big.NewRat(5, 2):  mustEvalPolyAtRat(t, orig, big.NewRat(5, 2)),
	}

	norm, err := normalizeRatInterpolationPoints(points)
	if err != nil {
		t.Fatalf("normalizeRatInterpolationPoints failed: %v", err)
	}
	lagrange, err := interpolateRatPointsLagrange(norm, "z")
	if err != nil {
		t.Fatalf("interpolateRatPointsLagrange failed: %v", err)
	}
	subprod, err := interpolateRatPointsSubproduct(norm, "z")
	if err != nil {
		t.Fatalf("interpolateRatPointsSubproduct failed: %v", err)
	}
	if !lagrange.Sub(subprod).IsZero() {
		t.Fatalf("subproduct interpolation mismatch\nlagrange: %s\nsubprod:  %s", lagrange.String(), subprod.String())
	}

	// API path should pick subproduct backend for this size.
	apiPoly, err := InterpolatePolyOverField(points, "z")
	if err != nil {
		t.Fatalf("InterpolatePolyOverField failed: %v", err)
	}
	if !apiPoly.Sub(subprod).IsZero() {
		t.Fatalf("API interpolation mismatch\napi:     %s\nsubprod: %s", apiPoly.String(), subprod.String())
	}
}

func TestInterpolatePolyOverFieldRational_SubproductConsistency(t *testing.T) {
	u := NewRationalFunc(NewPolyVar("u"), polyOne)
	points := map[*big.Rat]*RationalFunc{
		big.NewRat(-3, 1): u.Add(NewRationalConst(big.NewRat(1, 1))),
		big.NewRat(-2, 1): u.Sub(NewRationalConst(big.NewRat(2, 1))),
		big.NewRat(-1, 1): u.Add(NewRationalConst(big.NewRat(3, 2))),
		big.NewRat(0, 1):  u.Div(u.Add(NewRationalConst(big.NewRat(1, 1)))).Simplify(),
		big.NewRat(1, 1):  u.Add(NewRationalConst(big.NewRat(5, 3))).Div(u.Sub(NewRationalConst(big.NewRat(1, 2)))).Simplify(),
		big.NewRat(2, 1):  u.Sub(NewRationalConst(big.NewRat(7, 4))).Div(u.Add(NewRationalConst(big.NewRat(2, 1)))).Simplify(),
		big.NewRat(3, 1):  u.Add(NewRationalConst(big.NewRat(9, 5))),
		big.NewRat(4, 1):  u.Sub(NewRationalConst(big.NewRat(11, 6))),
	}

	norm, err := normalizeRFInterpolationPoints(points)
	if err != nil {
		t.Fatalf("normalizeRFInterpolationPoints failed: %v", err)
	}
	lagrange, err := interpolateRFPointsLagrange(norm, "z")
	if err != nil {
		t.Fatalf("interpolateRFPointsLagrange failed: %v", err)
	}
	subprod, err := interpolateRFPointsSubproduct(norm, "z")
	if err != nil {
		t.Fatalf("interpolateRFPointsSubproduct failed: %v", err)
	}
	if !lagrange.Sub(subprod).IsZero() {
		t.Fatalf("rational subproduct mismatch\nlagrange: %s\nsubprod:  %s", lagrange.String(), subprod.String())
	}
	apiPoly, err := InterpolatePolyOverFieldRational(points, "z")
	if err != nil {
		t.Fatalf("InterpolatePolyOverFieldRational failed: %v", err)
	}
	if !apiPoly.Sub(subprod).IsZero() {
		t.Fatalf("rational API mismatch\napi:     %s\nsubprod: %s", apiPoly.String(), subprod.String())
	}
}
