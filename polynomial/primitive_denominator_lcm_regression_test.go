package polynomial

import (
	"math/big"
	"testing"
)

func TestPolyOverFieldToRationalFuncMultivariate_UsesLCMNotProduct(t *testing.T) {
	xPlus1 := NewPolyVar("x").Add(NewPolyConst(big.NewRat(1, 1)))
	xPlus1Sq := xPlus1.Mul(xPlus1)

	// p(t) = t/(x+1) + t^2/(x+1)^2
	c1 := NewRationalFunc(polyOne, xPlus1)
	c2 := NewRationalFunc(polyOne, xPlus1Sq)
	p := NewPolyOverFieldMonomial("t", c1, 1).Add(NewPolyOverFieldMonomial("t", c2, 2))

	got, err := polyOverFieldToRationalFuncMultivariate(p)
	if err != nil {
		t.Fatalf("conversion failed: %v", err)
	}
	if got == nil || got.IsZero() {
		t.Fatalf("unexpected zero conversion result")
	}

	// With true LCM clearing, denominator should be (x+1)^2 (not (x+1)^3).
	if got.Den == nil || got.Den.Sub(xPlus1Sq).IsZero() == false {
		t.Fatalf("unexpected denominator: got=%v want=%v", got.Den, xPlus1Sq)
	}

	denByX, err := polyMVToPolyOverFieldByVar(got.Den, "x")
	if err != nil {
		t.Fatalf("polyMVToPolyOverFieldByVar failed: %v", err)
	}
	if denByX.Degree() != 2 {
		t.Fatalf("expected denominator degree 2 in x, got %d", denByX.Degree())
	}

	t1 := NewRationalFunc(NewPolyMVTerm("t", 1), polyOne)
	t2 := NewRationalFunc(NewPolyMVTerm("t", 2), polyOne)
	want := c1.Mul(t1).Add(c2.Mul(t2)).Simplify()

	if !got.Sub(want).Simplify().IsZero() {
		t.Fatalf("converted rational function mismatch: got=%v want=%v", got, want)
	}
}
