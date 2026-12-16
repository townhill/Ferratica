package polynomial

import (
	"math/big"
	"testing"
)

func TestGcdE_BasicShiftOverlap(t *testing.T) {
	x := NewPolyOverFieldVar("x")
	one := NewPolyOverFieldConst(rationalOne)
	two := NewPolyOverFieldConst(NewRationalConst(newRat(2)))

	f := x.Mul(x.Add(one)).Mul(x.Add(two))
	g, err := GcdE(f)
	if err != nil {
		t.Fatalf("GcdE failed: %v", err)
	}

	want := x.Add(one).Mul(x.Add(two))
	wantMonic, _, _ := PolyMonic(want)
	if !g.Sub(wantMonic).IsZero() {
		t.Fatalf("gcdE mismatch: got %s want %s", g.String(), wantMonic.String())
	}
}

func TestGFF_ReconstructsInputByMCAFormula(t *testing.T) {
	x := NewPolyOverFieldVar("x")
	one := NewPolyOverFieldConst(rationalOne)
	two := NewPolyOverFieldConst(NewRationalConst(newRat(2)))

	f := x.Add(one)
	f2 := f.Mul(f)
	f3 := x.Add(two)
	f3 = f3.Mul(f3).Mul(f3)
	input := f2.Mul(f3)
	inputMonic, _, _ := PolyMonic(input)

	gff, err := GFF(inputMonic)
	if err != nil {
		t.Fatalf("GFF failed: %v", err)
	}
	if len(gff) == 0 {
		t.Fatalf("expected non-empty gff output")
	}

	g, err := GcdE(inputMonic)
	if err != nil {
		t.Fatalf("GcdE failed: %v", err)
	}
	denom := g
	for i := 1; i < len(gff); i++ {
		shifted, err := gosperShiftPolyByInt(gff[i], -i)
		if err != nil {
			t.Fatalf("shift failed at i=%d: %v", i, err)
		}
		denom = denom.Mul(shifted)
	}
	recon := gff[0].Mul(denom)
	reconMonic, _, _ := PolyMonic(recon)
	if !reconMonic.Sub(inputMonic).IsZero() {
		t.Fatalf("gff reconstruction mismatch: got %s want %s", reconMonic.String(), inputMonic.String())
	}
}

func TestGFF_RecursionMatchesGcdE(t *testing.T) {
	x := NewPolyOverFieldVar("x")
	one := NewPolyOverFieldConst(rationalOne)
	two := NewPolyOverFieldConst(NewRationalConst(newRat(2)))

	f := x.Add(one).Mul(x.Add(one)).Mul(x.Add(two)).Mul(x.Add(two)).Mul(x.Add(two))
	fMonic, _, _ := PolyMonic(f)

	gff, err := GFF(fMonic)
	if err != nil {
		t.Fatalf("GFF failed: %v", err)
	}
	if len(gff) < 2 {
		t.Fatalf("expected recursion depth >= 2, got %d", len(gff))
	}

	g, err := GcdE(fMonic)
	if err != nil {
		t.Fatalf("GcdE failed: %v", err)
	}
	rest, err := GFF(g)
	if err != nil {
		t.Fatalf("GFF(gcdE(f)) failed: %v", err)
	}
	if len(rest) != len(gff)-1 {
		t.Fatalf("recursion length mismatch: got %d want %d", len(rest), len(gff)-1)
	}
	for i := range rest {
		if !normalizePolyOverFieldInput(rest[i]).Sub(normalizePolyOverFieldInput(gff[i+1])).IsZero() {
			t.Fatalf("recursion mismatch at i=%d: got %s want %s", i, rest[i].String(), gff[i+1].String())
		}
	}
}

func newRat(n int64) *big.Rat {
	return new(big.Rat).SetInt64(n)
}
