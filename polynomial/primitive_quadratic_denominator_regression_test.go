package polynomial

import (
	"math/big"
	"testing"
)

func TestReducePolyByQuadratic_UsesFullRadicandRational(t *testing.T) {
	x := NewPolyVar("x")
	y := NewPolyVar("y")
	y4 := y.Mul(y).Mul(y).Mul(y)

	// S = (1 - x^2)/2
	oneMinusX2 := polyOne.Sub(x.Mul(x))
	S := NewRationalFunc(oneMinusX2, NewPolyConst(big.NewRat(2, 1)))

	got := reducePolyByQuadratic(NewRationalFunc(y4, polyOne), "y", S)
	want := powRationalFunc(S, 2).Simplify()

	if got == nil || !got.Sub(want).Simplify().IsZero() {
		t.Fatalf("expected substitution y^4 -> S^2 with full denominator; got %v want %v", got, want)
	}
}

func TestReducePolyByQuadratic_RationalFractionInY_UsesFullRadicand(t *testing.T) {
	x := NewPolyVar("x")
	y := NewPolyVar("y")
	y2 := y.Mul(y)

	oneMinusX2 := polyOne.Sub(x.Mul(x))
	S := NewRationalFunc(oneMinusX2, NewPolyConst(big.NewRat(2, 1)))

	r := NewRationalFunc(y2.Add(polyOne), y2.Sub(polyOne))
	got := reducePolyByQuadratic(r, "y", S)
	want := S.Add(rationalOne).Div(S.Sub(rationalOne)).Simplify()

	if got == nil || !got.Sub(want).Simplify().IsZero() {
		t.Fatalf("expected (y^2+1)/(y^2-1) -> (S+1)/(S-1); got %v want %v", got, want)
	}
}
