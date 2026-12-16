package polynomial

import (
	"math/big"
	"testing"
)

func TestCombineIntegrationResults_PreservesMetadataOnZeroRationalFastPath(t *testing.T) {
	xRF := NewRationalFunc(NewPolyVar("x"), polyOne)
	two := NewRationalConst(big.NewRat(2, 1))
	three := NewRationalConst(big.NewRat(3, 1))

	a := &IntegrationResult{
		RationalPartNum:   NewPolyOverFieldZero(),
		RationalPartDen:   NewPolyOverFieldConst(rationalOne),
		IsElementary:      true,
		NonElementaryPart: xRF,
		TrigArg:           "2*x",
		VarSubstitutions:  map[string]string{"u": "exp(x)"},
	}
	b := &IntegrationResult{
		RationalPartNum:   NewPolyOverFieldConst(three),
		RationalPartDen:   NewPolyOverFieldConst(rationalOne),
		IsElementary:      true,
		NonElementaryPart: two,
		VarSubstitutions:  map[string]string{"v": "sqrt(x)"},
	}

	got := combineIntegrationResults(a, b)
	wantNonElem := xRF.Add(two).Simplify()
	if got == nil || got.NonElementaryPart == nil {
		t.Fatalf("expected combined non-elementary part, got %+v", got)
	}
	if !got.NonElementaryPart.Sub(wantNonElem).Simplify().IsZero() {
		t.Fatalf("unexpected combined non-elementary part: got %s want %s", got.NonElementaryPart.String(), wantNonElem.String())
	}
	if got.TrigArg != "2*x" {
		t.Fatalf("expected trig arg to survive fast path, got %q", got.TrigArg)
	}
	if got.VarSubstitutions["u"] != "exp(x)" || got.VarSubstitutions["v"] != "sqrt(x)" {
		t.Fatalf("expected merged substitutions, got %#v", got.VarSubstitutions)
	}
}

func TestCombineIntegrationResults_PreservesMetadataOnRegularSumPath(t *testing.T) {
	xPoly := NewPolyOverFieldMonomial("x", rationalOne, 1)
	xRF := NewRationalFunc(NewPolyVar("x"), polyOne)
	invX := NewRationalFunc(polyOne, NewPolyVar("x"))
	xSquared := NewRationalFunc(polyMVPow(NewPolyVar("x"), 2), polyOne)

	a := &IntegrationResult{
		RationalPartNum:   xPoly,
		RationalPartDen:   NewPolyOverFieldConst(rationalOne),
		IsElementary:      false,
		NonElementaryPart: invX,
		VarSubstitutions:  map[string]string{"u": "exp(2*x)"},
	}
	b := &IntegrationResult{
		RationalPartNum:   NewPolyOverFieldConst(rationalOne),
		RationalPartDen:   NewPolyOverFieldConst(rationalOne),
		IsElementary:      true,
		NonElementaryPart: xSquared,
		TrigArg:           "3*x",
		VarSubstitutions:  map[string]string{"v": "tan(x/2)"},
	}

	got := combineIntegrationResults(a, b)
	wantNonElem := invX.Add(xSquared).Simplify()
	wantRat := xRF.Add(rationalOne).Simplify()
	if got == nil || got.NonElementaryPart == nil {
		t.Fatalf("expected combined metadata, got %+v", got)
	}
	if !got.NonElementaryPart.Sub(wantNonElem).Simplify().IsZero() {
		t.Fatalf("unexpected combined non-elementary part: got %s want %s", got.NonElementaryPart.String(), wantNonElem.String())
	}
	gotRat, err := polyOverFieldFracToRationalFuncMultivariate(got.RationalPartNum, got.RationalPartDen)
	if err != nil {
		t.Fatalf("could not convert combined rational part: %v", err)
	}
	if !gotRat.Sub(wantRat).Simplify().IsZero() {
		t.Fatalf("unexpected combined rational part: got %s want %s", gotRat.String(), wantRat.String())
	}
	if got.TrigArg != "3*x" {
		t.Fatalf("expected trig arg from non-empty operand, got %q", got.TrigArg)
	}
	if got.VarSubstitutions["u"] != "exp(2*x)" || got.VarSubstitutions["v"] != "tan(x/2)" {
		t.Fatalf("expected merged substitutions, got %#v", got.VarSubstitutions)
	}
	if got.IsElementary {
		t.Fatalf("expected combined elementary flag to stay false")
	}
}
