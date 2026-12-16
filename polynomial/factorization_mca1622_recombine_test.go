package polynomial

import (
	"math/big"
	"testing"
)

func TestModularDivisibilitySet_SelectsExpectedIndices(t *testing.T) {
	p := big.NewInt(7)
	lifted := []*PolyInt{
		polyIntFromIntsForLLL(1, 1),    // x + 1
		polyIntFromIntsForLLL(2, 1),    // x + 2
		polyIntFromIntsForLLL(1, 0, 1), // x^2 + 1
	}
	gStar := mulPolyInt(lifted[0], lifted[2]) // (x+1)(x^2+1)
	T := map[int]bool{0: true, 1: true, 2: true}

	S := modularDivisibilitySet(T, lifted, gStar, p)
	if len(S) != 2 || S[0] != 0 || S[1] != 2 {
		t.Fatalf("unexpected S set: got %v, want [0 2]", S)
	}
}

func TestReconstructComplementProductModPk_ComplementOnly(t *testing.T) {
	pk := big.NewInt(125)
	lifted := []*PolyInt{
		polyIntFromIntsForLLL(1, 1), // x + 1
		polyIntFromIntsForLLL(2, 1), // x + 2
	}
	T := map[int]bool{0: true, 1: true}
	S := []int{0}

	hStar := reconstructComplementProductModPk(big.NewInt(3), T, S, lifted, pk)
	want := scalePolyInt(lifted[1], big.NewInt(3)) // 3*(x+2)
	if !polyIntEqual(hStar, want) {
		t.Fatalf("unexpected h*: got %v, want %v", hStar, want)
	}
}

func TestRecombineFactorsWithTracer_MCA1622DeterministicLoop(t *testing.T) {
	// f = (x+1)(x+2)(x^2+1)
	f1 := polyIntFromIntsForLLL(1, 1)
	f2 := polyIntFromIntsForLLL(2, 1)
	f3 := polyIntFromIntsForLLL(1, 0, 1)
	f := mulPolyInt(mulPolyInt(f1, f2), f3)

	lifted := []*PolyInt{f1, f2, f3}
	p := big.NewInt(7)
	pk := big.NewInt(343) // 7^3

	factors, err := recombineFactorsWithTracer(f, lifted, p, pk, NoOpTracer{})
	if err != nil {
		t.Fatalf("recombineFactorsWithTracer failed: %v", err)
	}
	if len(factors) < 2 {
		t.Fatalf("expected multiple factors, got %d", len(factors))
	}

	prod := polyIntFromIntsForLLL(1)
	for _, fac := range factors {
		prod = mulPolyInt(prod, fac)
	}
	if !polyIntEqual(prod, f) {
		t.Fatalf("recombined product mismatch: got %v want %v", prod, f)
	}
}
