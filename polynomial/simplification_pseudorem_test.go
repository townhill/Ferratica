package polynomial

import (
	"math/big"
	"testing"
)

func TestPseudoRem_HighDegreeMonicLinear(t *testing.T) {
	// A = x^150 + 1, B = x + 1.
	// For monic B, pseudo-remainder equals ordinary remainder: A(-1) = 2.
	a := NewPolyMVTerm("x", 150).Add(NewPolyConst(big.NewRat(1, 1)))
	b := NewPolyMVTerm("x", 1).Add(NewPolyConst(big.NewRat(1, 1)))

	_, r, err := a.PseudoRem(b)
	if err != nil {
		t.Fatalf("PseudoRem returned error: %v", err)
	}
	if r == nil {
		t.Fatalf("PseudoRem returned nil remainder")
	}
	if !r.IsConstant() {
		t.Fatalf("expected constant remainder, got: %s", r)
	}
	want := big.NewRat(2, 1)
	if r.Const == nil || r.Const.Cmp(want) != 0 {
		t.Fatalf("expected remainder 2, got: %s", r)
	}
}

func TestPseudoRem_HighDegreeMonicQuadratic(t *testing.T) {
	// A = x^205 + x + 1, B = x^2 + 1 (monic).
	// For monic B, pseudo-remainder equals ordinary remainder.
	// x^205 mod (x^2+1) = x, so rem = x + x + 1 = 2x + 1.
	a := NewPolyMVTerm("x", 205).Add(NewPolyMVTerm("x", 1)).Add(NewPolyConst(big.NewRat(1, 1)))
	b := NewPolyMVTerm("x", 2).Add(NewPolyConst(big.NewRat(1, 1)))

	_, r, err := a.PseudoRem(b)
	if err != nil {
		t.Fatalf("PseudoRem returned error: %v", err)
	}
	if r == nil {
		t.Fatalf("PseudoRem returned nil remainder")
	}
	if r.Var != "x" || r.Degree() != 1 {
		t.Fatalf("expected linear remainder in x, got: %s", r)
	}

	want := NewPolyMVTerm("x", 1).Mul(NewPolyConst(big.NewRat(2, 1))).Add(NewPolyConst(big.NewRat(1, 1)))
	if !r.Sub(want).IsZero() {
		t.Fatalf("expected remainder %s, got %s", want, r)
	}
}
