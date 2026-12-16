package polynomial

import (
	"math/big"
	"testing"
)

func TestRationalFuncAddPreservesEqualDenominator(t *testing.T) {
	x := NewPolyVar("x")
	den := x.Add(NewPolyConst(big.NewRat(1, 1)))
	a := NewRationalFunc(x, den)
	b := NewRationalFunc(NewPolyConst(big.NewRat(2, 1)), den)

	got := a.Add(b)
	if !polyMVEqual(got.Den, den) {
		t.Fatalf("equal-denominator sum squared its denominator: got %s, want %s", got.Den, den)
	}
	wantNum := x.Add(NewPolyConst(big.NewRat(2, 1)))
	if !polyMVEqual(got.Num, wantNum) {
		t.Fatalf("unexpected numerator: got %s, want %s", got.Num, wantNum)
	}
}

func TestPolyOverFieldMulPreservesSharedProductDenominator(t *testing.T) {
	x := NewPolyVar("x")
	q := x.Add(NewPolyConst(big.NewRat(1, 1)))
	c := NewRationalFunc(NewPolyConst(big.NewRat(1, 1)), q)
	p := NewPolyOverFieldMonomial("y", c, 1).Add(NewPolyOverFieldConst(c))

	got := p.Mul(p)
	middle := rationalZero
	for term := got.Head; term != nil; term = term.Next {
		if term.Exp == 1 {
			middle = term.Coeff
			break
		}
	}
	if middle == nil || middle.IsZero() {
		t.Fatal("missing degree-one coefficient")
	}
	wantDen := q.Mul(q)
	if !polyMVEqual(middle.Den, wantDen) {
		t.Fatalf("shared product denominator grew during coefficient addition: got %s, want %s",
			middle.Den, wantDen)
	}
}
