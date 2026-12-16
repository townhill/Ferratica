package polynomial

import (
	"math/big"
	"sort"
	"testing"
)

func TestBerlekampFactorizationModP_Basic(t *testing.T) {
	p := big.NewInt(5)
	f := buildFiniteFieldTestPoly(p)
	factors, err := BerlekampFactorizationModP(f)
	if err != nil {
		t.Fatalf("BerlekampFactorizationModP failed: %v", err)
	}
	assertFiniteFieldFactorization(t, f, factors)
	assertDegreeMultiset(t, factors, []int{1, 1, 2})
}

func TestKaltofenLoboFactorizationModP_Basic(t *testing.T) {
	p := big.NewInt(5)
	f := buildFiniteFieldTestPoly(p)
	factors, err := KaltofenLoboFactorizationModP(f)
	if err != nil {
		t.Fatalf("KaltofenLoboFactorizationModP failed: %v", err)
	}
	assertFiniteFieldFactorization(t, f, factors)
	assertDegreeMultiset(t, factors, []int{1, 1, 2})
}

func TestFactorModPWithMethod_Unknown(t *testing.T) {
	p := big.NewInt(5)
	f := buildFiniteFieldTestPoly(p)
	if _, err := FactorModPWithMethod(f, "unknown"); err == nil {
		t.Fatalf("expected unknown-method error")
	}
}

func buildFiniteFieldTestPoly(p *big.Int) *PolyModP {
	xPlus1 := NewPolyModP([]*big.Int{big.NewInt(1), big.NewInt(1)}, p)
	xPlus2 := NewPolyModP([]*big.Int{big.NewInt(2), big.NewInt(1)}, p)
	x2Plus2 := NewPolyModP([]*big.Int{big.NewInt(2), big.NewInt(0), big.NewInt(1)}, p)
	f, _ := xPlus1.Mul(xPlus2)
	f, _ = f.Mul(x2Plus2)
	return f.Monic()
}

func assertFiniteFieldFactorization(t *testing.T, original *PolyModP, factors []*PolyModP) {
	t.Helper()
	if len(factors) == 0 {
		t.Fatalf("expected non-empty factors")
	}
	prod := NewPolyModP([]*big.Int{big.NewInt(1)}, original.P)
	for _, fac := range factors {
		if fac == nil || fac.IsZero() {
			t.Fatalf("invalid factor in output")
		}
		prod, _ = prod.Mul(fac)
		irr, err := IsIrreducibleModP(fac)
		if err != nil {
			t.Fatalf("IsIrreducibleModP failed: %v", err)
		}
		if !irr {
			t.Fatalf("factor is not irreducible: %v", fac)
		}
	}
	if !functionalPolyModPEqual(prod.Monic(), original.Monic()) {
		t.Fatalf("factorization product mismatch: got %v want %v", prod, original)
	}
}

func assertDegreeMultiset(t *testing.T, factors []*PolyModP, want []int) {
	t.Helper()
	got := make([]int, 0, len(factors))
	for _, fac := range factors {
		got = append(got, fac.Degree())
	}
	sort.Ints(got)
	sort.Ints(want)
	if len(got) != len(want) {
		t.Fatalf("degree count mismatch: got %v want %v", got, want)
	}
	for i := range want {
		if got[i] != want[i] {
			t.Fatalf("degree multiset mismatch: got %v want %v", got, want)
		}
	}
}
