package polynomial

import (
	"math/big"
	"testing"
)

func TestFastChineseRemainderPolyOverField_ReconstructsCongruences(t *testing.T) {
	x := NewPolyOverFieldVar("x")
	moduli := []*PolyOverField{
		x.Mul(x).Add(NewPolyOverFieldConst(NewRationalConst(big.NewRat(1, 1)))), // x^2 + 1
		x.Sub(NewPolyOverFieldConst(NewRationalConst(big.NewRat(2, 1)))),        // x - 2
		x.Add(NewPolyOverFieldConst(NewRationalConst(big.NewRat(3, 1)))),        // x + 3
	}
	residues := []*PolyOverField{
		x.Add(NewPolyOverFieldConst(NewRationalConst(big.NewRat(1, 1)))), // x + 1
		NewPolyOverFieldConst(NewRationalConst(big.NewRat(5, 1))),        // 5
		NewPolyOverFieldConst(NewRationalConst(big.NewRat(7, 1))),        // 7
	}

	got, err := FastChineseRemainderPolyOverField(moduli, residues)
	if err != nil {
		t.Fatalf("FastChineseRemainderPolyOverField failed: %v", err)
	}

	totalDeg := 0
	for _, m := range moduli {
		totalDeg += m.Degree()
	}
	if got.Degree() >= totalDeg {
		t.Fatalf("expected degree < %d, got %d", totalDeg, got.Degree())
	}

	for i := range moduli {
		_, rem, divErr := PolyDivide(got, moduli[i])
		if divErr != nil {
			t.Fatalf("remainder check failed at i=%d: %v", i, divErr)
		}
		_, residueReduced, divErr := PolyDivide(residues[i], moduli[i])
		if divErr != nil {
			t.Fatalf("residue reduction failed at i=%d: %v", i, divErr)
		}
		if !rem.Sub(residueReduced).IsZero() {
			t.Fatalf("congruence mismatch at i=%d: got rem=%s residue=%s", i, rem.String(), residueReduced.String())
		}
	}

	want, err := sequentialCRTPolyOverField(moduli, residues)
	if err != nil {
		t.Fatalf("sequential CRT failed: %v", err)
	}
	if !got.Sub(want).IsZero() {
		t.Fatalf("fast CRT result differs from sequential CRT\ngot : %s\nwant: %s", got.String(), want.String())
	}
}

func TestFastChineseRemainderPolyOverField_RejectsNonCoprimeModuli(t *testing.T) {
	x := NewPolyOverFieldVar("x")
	moduli := []*PolyOverField{
		x,
		x.Mul(x),
	}
	residues := []*PolyOverField{
		NewPolyOverFieldConst(NewRationalConst(big.NewRat(1, 1))),
		NewPolyOverFieldConst(NewRationalConst(big.NewRat(1, 1))),
	}

	if _, err := FastChineseRemainderPolyOverField(moduli, residues); err == nil {
		t.Fatalf("expected error for non-coprime moduli")
	}
}

func sequentialCRTPolyOverField(moduli, residues []*PolyOverField) (*PolyOverField, error) {
	if len(moduli) == 0 || len(moduli) != len(residues) {
		return nil, nil
	}
	_, f, err := PolyDivide(residues[0], moduli[0])
	if err != nil {
		return nil, err
	}
	M := moduli[0]
	for i := 1; i < len(moduli); i++ {
		_, ri, err := PolyDivide(residues[i], moduli[i])
		if err != nil {
			return nil, err
		}
		_, fi, err := PolyDivide(f, moduli[i])
		if err != nil {
			return nil, err
		}
		delta := ri.Sub(fi)
		inv, err := modularInversePoly(M, moduli[i])
		if err != nil {
			return nil, err
		}
		t := delta.Mul(inv)
		_, tRem, err := PolyDivide(t, moduli[i])
		if err != nil {
			return nil, err
		}
		f = f.Add(M.Mul(tRem))
		M = M.Mul(moduli[i])
		_, f, err = PolyDivide(f, M)
		if err != nil {
			return nil, err
		}
	}
	return f, nil
}
