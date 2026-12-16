package polynomial

import (
	"math/big"
	"testing"
)

func TestPolyGCDBivariateModularSmallPrimes_Basic(t *testing.T) {
	x := NewPolyVar("x")
	y := NewPolyVar("y")
	one := NewPolyConst(big.NewRat(1, 1))
	two := NewPolyConst(big.NewRat(2, 1))

	gMV := x.Add(y).Add(one) // x + y + 1
	f1 := x.Add(one)         // x + 1
	f2 := x.Mul(x).Add(two)  // x^2 + 2
	aMV := gMV.Mul(f1)       // (x+y+1)(x+1)
	bMV := gMV.Mul(f2)       // (x+y+1)(x^2+2)
	gWantMV := gMV           // expected gcd up to associates

	a, err := PolyMVToPolyOverFieldSafe(aMV, "x")
	if err != nil {
		t.Fatalf("PolyMVToPolyOverFieldSafe(a) failed: %v", err)
	}
	b, err := PolyMVToPolyOverFieldSafe(bMV, "x")
	if err != nil {
		t.Fatalf("PolyMVToPolyOverFieldSafe(b) failed: %v", err)
	}
	gWant, err := PolyMVToPolyOverFieldSafe(gWantMV, "x")
	if err != nil {
		t.Fatalf("PolyMVToPolyOverFieldSafe(g) failed: %v", err)
	}

	g, err := PolyGCDBivariateModularSmallPrimes(a, b)
	if err != nil {
		t.Fatalf("PolyGCDBivariateModularSmallPrimes failed: %v", err)
	}
	diff := normalizePolyOverFieldInput(g.Sub(gWant))
	if !diff.IsZero() {
		t.Fatalf("unexpected gcd: got %v want %v", g, gWant)
	}
}

func TestPolyGCDTuned_ModularBackend_BivariatePath(t *testing.T) {
	prev := currentPolyGCDBackend()
	SetPolyGCDBackend(PolyGCDBackendModular)
	defer SetPolyGCDBackend(prev)

	x := NewPolyVar("x")
	y := NewPolyVar("y")
	one := NewPolyConst(big.NewRat(1, 1))
	two := NewPolyConst(big.NewRat(2, 1))

	gMV := x.Add(y).Add(one)
	aMV := gMV.Mul(x.Add(one))
	bMV := gMV.Mul(x.Mul(x).Add(two))

	a, err := PolyMVToPolyOverFieldSafe(aMV, "x")
	if err != nil {
		t.Fatalf("PolyMVToPolyOverFieldSafe(a) failed: %v", err)
	}
	b, err := PolyMVToPolyOverFieldSafe(bMV, "x")
	if err != nil {
		t.Fatalf("PolyMVToPolyOverFieldSafe(b) failed: %v", err)
	}
	gWant, err := PolyMVToPolyOverFieldSafe(gMV, "x")
	if err != nil {
		t.Fatalf("PolyMVToPolyOverFieldSafe(g) failed: %v", err)
	}

	g, err := PolyGCDTuned(a, b)
	if err != nil {
		t.Fatalf("PolyGCDTuned failed: %v", err)
	}
	diff := normalizePolyOverFieldInput(g.Sub(gWant))
	if !diff.IsZero() {
		t.Fatalf("unexpected gcd from tuned backend: got %v want %v", g, gWant)
	}
}

func TestPolyGCDBivariateModular_BigPrimeMethod(t *testing.T) {
	x := NewPolyVar("x")
	y := NewPolyVar("y")
	one := NewPolyConst(big.NewRat(1, 1))
	two := NewPolyConst(big.NewRat(2, 1))

	gMV := x.Add(y).Add(one)
	aMV := gMV.Mul(x.Add(one))
	bMV := gMV.Mul(x.Mul(x).Add(two))

	a, err := PolyMVToPolyOverFieldSafe(aMV, "x")
	if err != nil {
		t.Fatalf("PolyMVToPolyOverFieldSafe(a) failed: %v", err)
	}
	b, err := PolyMVToPolyOverFieldSafe(bMV, "x")
	if err != nil {
		t.Fatalf("PolyMVToPolyOverFieldSafe(b) failed: %v", err)
	}
	gWant, err := PolyMVToPolyOverFieldSafe(gMV, "x")
	if err != nil {
		t.Fatalf("PolyMVToPolyOverFieldSafe(g) failed: %v", err)
	}

	g, err := PolyGCDBivariateModular(a, b, PolyGCDBivariateMethodBigPrime)
	if err != nil {
		t.Fatalf("PolyGCDBivariateModular(big_prime) failed: %v", err)
	}
	diff := normalizePolyOverFieldInput(g.Sub(gWant))
	if !diff.IsZero() {
		t.Fatalf("unexpected gcd for big-prime method: got %v want %v", g, gWant)
	}
}

func TestPolyGCDBivariateModular_UnknownMethod(t *testing.T) {
	x := NewPolyOverFieldMonomial("x", rationalOne, 1)
	one := NewPolyOverFieldConst(rationalOne)
	if _, err := PolyGCDBivariateModular(x.Add(one), x.Mul(x).Add(one), "unknown"); err == nil {
		t.Fatalf("expected error for unknown bivariate modular gcd method")
	}
}
