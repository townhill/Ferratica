package polynomial

import (
	"math/big"
	"strings"
	"testing"
)

func TestRound5_SubstituteZValueInPolyOverField_PreservesAlphaDenominator(t *testing.T) {
	zRF := NewRationalFunc(NewPolyVar("z"), polyOne)
	p := NewPolyOverFieldMonomial("x", zRF, 1)
	alpha := NewRationalConst(big.NewRat(1, 2))

	got, err := substituteZValueInPolyOverField(p, "z", alpha)
	if err != nil {
		t.Fatalf("substituteZValueInPolyOverField failed: %v", err)
	}
	if got == nil || got.Head == nil || got.Head.Exp != 1 {
		t.Fatalf("unexpected substituted polynomial: %v", got)
	}

	coeffRat, ok := rationalFuncAsRat(got.Head.Coeff.Simplify())
	if !ok {
		t.Fatalf("expected rational coefficient, got %v", got.Head.Coeff)
	}
	if coeffRat.Cmp(big.NewRat(1, 2)) != 0 {
		t.Fatalf("expected coefficient 1/2, got %s", coeffRat.RatString())
	}
}

func TestRound5_SubstituteZValueInPolyOverField_RationalCoeffInZ(t *testing.T) {
	coeffNum := NewPolyVar("z").Add(NewPolyConst(big.NewRat(1, 1)))
	coeffDen := NewPolyVar("z").Add(NewPolyConst(big.NewRat(2, 1)))
	coeffRF := NewRationalFunc(coeffNum, coeffDen)

	p := NewPolyOverFieldMonomial("x", coeffRF, 1)
	alpha := NewRationalConst(big.NewRat(1, 2))

	got, err := substituteZValueInPolyOverField(p, "z", alpha)
	if err != nil {
		t.Fatalf("substituteZValueInPolyOverField failed: %v", err)
	}
	if got == nil || got.Head == nil || got.Head.Exp != 1 {
		t.Fatalf("unexpected substituted polynomial: %v", got)
	}

	coeffRat, ok := rationalFuncAsRat(got.Head.Coeff.Simplify())
	if !ok {
		t.Fatalf("expected rational coefficient, got %v", got.Head.Coeff)
	}
	if coeffRat.Cmp(big.NewRat(3, 5)) != 0 {
		t.Fatalf("expected coefficient 3/5, got %s", coeffRat.RatString())
	}
}

func TestRound5_LimitedIntegrateReduce_InexactGDivisionErrors(t *testing.T) {
	fNum := NewPolyOverFieldConst(rationalOne)
	fDen := NewPolyOverFieldVar("x").Add(NewPolyOverFieldConst(NewRationalConst(big.NewRat(1, 1))))
	wNum := NewPolyOverFieldConst(rationalOne)
	wDen := NewPolyOverFieldConst(rationalOne)

	// D(x)=0 makes fDen special. With an auxiliary w that has no matching special part,
	// the S_1^irr = S^irr check fails and a excludes h_s, so G exact division fails.
	D := &DiffOperator{
		VarDeriv: map[string]*RationalFunc{
			"x": rationalZero,
		},
	}

	result, err := LimitedIntegrateReduce(fNum, fDen, []*PolyOverField{wNum}, []*PolyOverField{wDen}, D)
	if err == nil {
		t.Fatalf("expected invariant error, got result=%v", result)
	}
	if !strings.Contains(err.Error(), "invariant violation") {
		t.Fatalf("expected invariant-violation error, got %v", err)
	}
}

func TestRound5_LimitedIntegrateReduce_InexactVDivisionErrors(t *testing.T) {
	fNum := NewPolyOverFieldConst(rationalOne)
	fDen := NewPolyOverFieldConst(rationalOne)
	wNum := NewPolyOverFieldConst(rationalOne)
	wDen := NewPolyOverFieldVar("x").Add(NewPolyOverFieldConst(NewRationalConst(big.NewRat(1, 1))))

	// D(x)=0 makes wDen special, so V_1 exact division invariant fails.
	D := &DiffOperator{
		VarDeriv: map[string]*RationalFunc{
			"x": rationalZero,
		},
	}

	result, err := LimitedIntegrateReduce(fNum, fDen, []*PolyOverField{wNum}, []*PolyOverField{wDen}, D)
	if err == nil {
		t.Fatalf("expected invariant error, got result=%v", result)
	}
	if !strings.Contains(err.Error(), "invariant violation") {
		t.Fatalf("expected invariant-violation error, got %v", err)
	}
}
