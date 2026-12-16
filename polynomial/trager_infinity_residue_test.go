package polynomial

import (
	"math/big"
	"testing"
)

func TestRadicalInfinityResidueByReciprocal_DetectsCandidates(t *testing.T) {
	// Use a non-quadratic radical extension so the general reducer path is exercised.
	// y^3 = x^2 + 1
	x := NewPolyVar("x")
	radicand := NewRationalFunc(x.Mul(x).Add(polyOne), polyOne)
	ext := &RadicalExtension{
		Var:      "y",
		Degree:   3,
		Radicand: radicand,
	}

	// h = 1/x
	h := NewRationalFunc(polyOne, x)
	D := CreateBaseDiffOperator("x")

	parts, err := radicalResidueReduceInfinityByReciprocal(h, D, ext, "x")
	if err != nil {
		t.Fatalf("radicalResidueReduceInfinityByReciprocal failed: %v", err)
	}
	if len(parts) == 0 {
		t.Fatalf("expected at least one infinity log-part candidate, got none")
	}
}

func TestRadicalResidueReduceGeneral_KeepsFiniteAuthoritative(t *testing.T) {
	// Same setup as above. This integrand already has finite-place candidates;
	// wrapper should keep finite output authoritative (no extra fallback append).
	x := NewPolyVar("x")
	radicand := NewRationalFunc(x.Mul(x).Add(polyOne), polyOne)
	ext := &RadicalExtension{
		Var:      "y",
		Degree:   3,
		Radicand: radicand,
	}
	h := NewRationalFunc(polyOne, x)
	D := CreateBaseDiffOperator("x")

	_, finiteParts, finiteElem, err := radicalResidueReduceGeneralFinite(h, D, ext)
	if err != nil {
		t.Fatalf("finite reducer failed: %v", err)
	}
	_, wrappedParts, wrappedElem, err := radicalResidueReduceGeneral(h, D, ext, "x")
	if err != nil {
		t.Fatalf("wrapped reducer failed: %v", err)
	}

	if finiteElem != wrappedElem {
		t.Fatalf("elementary flag mismatch: finite=%v wrapped=%v", finiteElem, wrappedElem)
	}
	if len(finiteParts) != len(wrappedParts) {
		t.Fatalf("expected wrapped reducer to preserve finite candidate count (%d), got %d", len(finiteParts), len(wrappedParts))
	}
}

func TestLogPartCanVanishAtVarZero_Filter(t *testing.T) {
	uVar := "u"
	one := NewRationalConst(big.NewRat(1, 1))
	// Arg = u + 1 -> nonzero constant at u=0 after substitution, should be filtered out.
	argNoInf := NewPolyOverFieldMonomial("y", NewRationalFunc(NewPolyVar(uVar), polyOne), 1).
		Add(NewPolyOverFieldConst(one))
	lpNoInf := LogPart{
		CoeffPoly: NewPolyOverFieldMonomial("z", one, 1),
		ArgPoly:   argNoInf,
	}
	if logPartCanVanishAtVarZero(lpNoInf, uVar) {
		t.Fatalf("expected non-infinity arg to be filtered out")
	}

	// Arg = u*y + 1 has u factor in non-constant term, can vanish at u=0 on some branch.
	argInf := NewPolyOverFieldMonomial("y", NewRationalFunc(NewPolyVar(uVar), polyOne), 1).
		Add(NewPolyOverFieldConst(one))
	lpInf := LogPart{
		CoeffPoly: NewPolyOverFieldMonomial("z", one, 1),
		ArgPoly:   argInf.Sub(NewPolyOverFieldConst(one)),
	}
	if !logPartCanVanishAtVarZero(lpInf, uVar) {
		t.Fatalf("expected infinity-like arg to be kept")
	}
}
