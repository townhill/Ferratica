package polynomial

import (
	"math/big"
	"testing"
)

func TestComputeSubstitution_NonMonicMinimalPolynomial(t *testing.T) {
	// minPoly = 2*t^2 + 3*t + 5
	minPoly := NewPolyOverFieldMonomial("t", NewRationalConst(big.NewRat(2, 1)), 2).
		Add(NewPolyOverFieldMonomial("t", NewRationalConst(big.NewRat(3, 1)), 1)).
		Add(NewPolyOverFieldConst(NewRationalConst(big.NewRat(5, 1))))

	// t^2 = -(3*t + 5)/2 = -3/2*t - 5/2
	want := NewPolyOverFieldMonomial("t", NewRationalConst(big.NewRat(-3, 2)), 1).
		Add(NewPolyOverFieldConst(NewRationalConst(big.NewRat(-5, 2))))

	got := computeSubstitution(minPoly, "t")
	diff := got.Sub(want)
	if !diff.IsZero() {
		t.Fatalf("non-monic substitution mismatch:\n got: %v\nwant: %v", got, want)
	}
}

func TestReduceModMinPoly_UsesNonMonicLeadingCoeff(t *testing.T) {
	// minPoly = 2*t^2 + 3*t + 5  =>  t^2 = -3/2*t - 5/2
	minPoly := NewPolyOverFieldMonomial("t", NewRationalConst(big.NewRat(2, 1)), 2).
		Add(NewPolyOverFieldMonomial("t", NewRationalConst(big.NewRat(3, 1)), 1)).
		Add(NewPolyOverFieldConst(NewRationalConst(big.NewRat(5, 1))))

	f := NewPolyOverFieldMonomial("t", rationalOne, 2) // t^2
	want := NewPolyOverFieldMonomial("t", NewRationalConst(big.NewRat(-3, 2)), 1).
		Add(NewPolyOverFieldConst(NewRationalConst(big.NewRat(-5, 2))))

	got := reduceModMinPoly(f, minPoly, "t")
	diff := got.Sub(want)
	if !diff.IsZero() {
		t.Fatalf("reduceModMinPoly non-monic mismatch:\n got: %v\nwant: %v", got, want)
	}
}
