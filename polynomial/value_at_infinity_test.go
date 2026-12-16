package polynomial

import (
	"math/big"
	"testing"
)

func TestValueAtInfinityRationalFunc(t *testing.T) {
	x := NewPolyVar("x")
	x2 := x.Mul(x)

	two := NewPolyConst(big.NewRat(2, 1))
	three := NewPolyConst(big.NewRat(3, 1))
	one := NewPolyConst(big.NewRat(1, 1))
	five := NewPolyConst(big.NewRat(5, 1))

	num := two.Mul(x2).Add(one)    // 2*x^2 + 1
	den := three.Mul(x2).Sub(five) // 3*x^2 - 5
	got, err := ValueAtInfinity(NewRationalFunc(num, den))
	if err != nil {
		t.Fatalf("ValueAtInfinity failed: %v", err)
	}

	want := NewRationalConst(big.NewRat(2, 3))
	if !got.Sub(want).Simplify().IsZero() {
		t.Fatalf("expected %v, got %v", want, got)
	}
}

func TestValueAtInfinityProperAndZero(t *testing.T) {
	x := NewPolyVar("x")
	x2 := x.Mul(x)
	one := NewPolyConst(big.NewRat(1, 1))

	proper := NewRationalFunc(x, x2.Add(one)) // x/(x^2+1), value at infinity = 0
	gotProper, err := ValueAtInfinity(proper)
	if err != nil {
		t.Fatalf("ValueAtInfinity(proper) failed: %v", err)
	}
	if !gotProper.IsZero() {
		t.Fatalf("expected 0 for proper rational, got %v", gotProper)
	}

	gotZero, err := ValueAtInfinity(rationalZero)
	if err != nil {
		t.Fatalf("ValueAtInfinity(0) failed: %v", err)
	}
	if !gotZero.IsZero() {
		t.Fatalf("expected 0 for zero function, got %v", gotZero)
	}
}

func TestValueAtInfinityPolyOverField(t *testing.T) {
	tVar := NewPolyOverFieldVar("t")
	t2 := tVar.Mul(tVar)

	two := NewRationalConst(big.NewRat(2, 1))
	three := NewRationalConst(big.NewRat(3, 1))
	one := NewRationalConst(big.NewRat(1, 1))
	five := NewRationalConst(big.NewRat(5, 1))

	num := NewPolyOverFieldMonomial("t", two, 2).Add(NewPolyOverFieldConst(one))
	den := NewPolyOverFieldMonomial("t", three, 2).Sub(NewPolyOverFieldConst(five))

	got, err := ValueAtInfinityPolyOverField(num, den)
	if err != nil {
		t.Fatalf("ValueAtInfinityPolyOverField failed: %v", err)
	}

	want := NewRationalConst(big.NewRat(2, 3))
	if !got.Sub(want).Simplify().IsZero() {
		t.Fatalf("expected %v, got %v", want, got)
	}

	// Proper case: t/(t^2+1) -> 0.
	gotProper, err := ValueAtInfinityPolyOverField(tVar, t2.Add(NewPolyOverFieldConst(one)))
	if err != nil {
		t.Fatalf("ValueAtInfinityPolyOverField(proper) failed: %v", err)
	}
	if !gotProper.IsZero() {
		t.Fatalf("expected 0 for proper rational, got %v", gotProper)
	}
}
