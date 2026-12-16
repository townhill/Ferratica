package polynomial

import "testing"

func TestComputeDg2FromLogParts_LinearResidueSubstitution(t *testing.T) {
	D := CreateBaseDiffOperator("x")

	coeffPoly := NewPolyOverFieldVar("z").Sub(NewPolyOverFieldConst(rationalOne)) // z - 1
	argPoly := NewPolyOverFieldConst(NewRationalFunc(NewPolyVar("x").Add(NewPolyVar("z")), polyOne))

	num, den, ok := computeDg2FromLogParts([]LogPart{
		{CoeffPoly: coeffPoly, ArgPoly: argPoly},
	}, D)
	if !ok {
		t.Fatalf("expected exact D(g2) reconstruction to succeed")
	}

	got, err := polyOverFieldFracToRationalFuncMultivariate(num, den)
	if err != nil {
		t.Fatalf("failed to convert result to rational function: %v", err)
	}

	want := NewRationalFunc(polyOne, NewPolyVar("x").Add(polyOne)) // 1/(x+1)
	if !got.Sub(want).Simplify().IsZero() {
		t.Fatalf("unexpected D(g2): got %s, want %s", got.String(), want.String())
	}
}

func TestComputeDg2FromLogParts_RejectsUnresolvedAlgebraicResidues(t *testing.T) {
	D := CreateBaseDiffOperator("x")

	coeffPoly := NewPolyOverFieldMonomial("z", rationalOne, 2).Add(NewPolyOverFieldConst(rationalOne)) // z^2 + 1
	argPoly := NewPolyOverFieldConst(NewRationalFunc(NewPolyVar("x").Add(NewPolyVar("z")), polyOne))

	_, _, ok := computeDg2FromLogParts([]LogPart{
		{CoeffPoly: coeffPoly, ArgPoly: argPoly},
	}, D)
	if ok {
		t.Fatalf("expected D(g2) reconstruction to fail for unresolved algebraic residue")
	}
}
