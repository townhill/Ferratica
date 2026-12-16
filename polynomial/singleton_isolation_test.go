package polynomial

import (
	"math/big"
	"testing"
)

func TestCanonicalSingletons_DoNotSharePolyOnePointers(t *testing.T) {
	if rationalZero.Den == polyOne {
		t.Fatalf("rationalZero.Den should not alias polyOne")
	}
	if rationalOne.Num == polyOne || rationalOne.Den == polyOne {
		t.Fatalf("rationalOne components should not alias polyOne")
	}
	if rationalOne.Num == rationalOne.Den {
		t.Fatalf("rationalOne numerator and denominator should be detached instances")
	}
}

func TestNewPolyVar_UsesDetachedUnitCoefficient(t *testing.T) {
	x := NewPolyVar("x")
	if x.Head == nil || x.Head.Coeff == nil {
		t.Fatalf("expected monomial coefficient")
	}
	if x.Head.Coeff == polyOne {
		t.Fatalf("NewPolyVar should not reuse shared polyOne coefficient")
	}
}

func TestNewRationalConst_UsesDetachedUnitDenominator(t *testing.T) {
	r := NewRationalConst(big.NewRat(3, 1))
	if r == nil || r.Den == nil {
		t.Fatalf("expected rational constant denominator")
	}
	if r.Den == polyOne {
		t.Fatalf("NewRationalConst should not reuse shared polyOne denominator")
	}
}
