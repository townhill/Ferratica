package polynomial

import (
	"math/big"
	"testing"
)

func TestFindRootsModP_FullySplit(t *testing.T) {
	p := big.NewInt(5)
	xMinus1 := NewPolyModP([]*big.Int{big.NewInt(4), big.NewInt(1)}, p)
	xMinus3 := NewPolyModP([]*big.Int{big.NewInt(2), big.NewInt(1)}, p)
	xMinus4 := NewPolyModP([]*big.Int{big.NewInt(1), big.NewInt(1)}, p)
	prod, _ := xMinus1.Mul(xMinus3)
	prod, _ = prod.Mul(xMinus4)

	roots, err := FindRootsModP(prod)
	if err != nil {
		t.Fatalf("FindRootsModP failed: %v", err)
	}
	if len(roots) != 3 {
		t.Fatalf("expected 3 roots, got %d", len(roots))
	}
	want := []int64{1, 3, 4}
	for i, w := range want {
		if roots[i].Cmp(big.NewInt(w)) != 0 {
			t.Fatalf("root[%d] mismatch: want %d got %s", i, w, roots[i].String())
		}
	}
}

func TestFindRootsModP_RejectsNonSplit(t *testing.T) {
	p := big.NewInt(7)
	f := NewPolyModP([]*big.Int{big.NewInt(1), big.NewInt(0), big.NewInt(1)}, p) // x^2 + 1
	if _, err := FindRootsModP(f); err == nil {
		t.Fatalf("expected non-split error for x^2+1 over F_7")
	}
}

func TestIsIrreducibleModP(t *testing.T) {
	p := big.NewInt(2)
	irr := NewPolyModP([]*big.Int{big.NewInt(1), big.NewInt(1), big.NewInt(1)}, p) // x^2+x+1
	ok, err := IsIrreducibleModP(irr)
	if err != nil {
		t.Fatalf("IsIrreducibleModP failed: %v", err)
	}
	if !ok {
		t.Fatalf("expected irreducible polynomial")
	}

	red := NewPolyModP([]*big.Int{big.NewInt(1), big.NewInt(0), big.NewInt(1)}, p) // x^2+1=(x+1)^2
	ok, err = IsIrreducibleModP(red)
	if err != nil {
		t.Fatalf("IsIrreducibleModP failed: %v", err)
	}
	if ok {
		t.Fatalf("expected reducible polynomial")
	}
}

func TestGenerateIrreducibleModP(t *testing.T) {
	p := big.NewInt(3)
	f, err := GenerateIrreducibleModP(p, 3)
	if err != nil {
		t.Fatalf("GenerateIrreducibleModP failed: %v", err)
	}
	if f.Degree() != 3 {
		t.Fatalf("expected degree 3, got %d", f.Degree())
	}
	if f.LeadingCoeff().Cmp(big.NewInt(1)) != 0 {
		t.Fatalf("expected monic polynomial")
	}
	ok, err := IsIrreducibleModP(f)
	if err != nil {
		t.Fatalf("IsIrreducibleModP failed: %v", err)
	}
	if !ok {
		t.Fatalf("generated polynomial is not irreducible: %v", f)
	}
}
