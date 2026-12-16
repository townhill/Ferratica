package polynomial

import (
	"math/big"
	"testing"
)

func TestToPolyMV_NonConstantCoefficientDenominatorPanics(t *testing.T) {
	coeff := NewRationalFunc(NewPolyVar("y"), NewPolyVar("x"))
	p := NewPolyOverFieldMonomial("t", coeff, 1)
	defer func() {
		if r := recover(); r == nil {
			t.Fatalf("expected panic on non-polynomial coefficient conversion")
		}
	}()
	_ = p.ToPolyMV()
}

func TestToPolyMV_PreservesConstantDenominatorScaling(t *testing.T) {
	// p(t) = ((y+1)/2) * t
	coeffNum := NewPolyVar("y").Add(NewPolyConst(big.NewRat(1, 1)))
	coeff := NewRationalFunc(coeffNum, NewPolyConst(big.NewRat(2, 1)))
	p := NewPolyOverFieldMonomial("t", coeff, 1)

	mv := p.ToPolyMV()
	rf := NewRationalFunc(mv, polyOne)

	// Evaluate at y=1, t=2. Expected value: ((1+1)/2)*2 = 2.
	rf = substituteVarInRationalFunc(rf, "y", NewRationalConst(big.NewRat(1, 1))).Simplify()
	rf = substituteVarInRationalFunc(rf, "t", NewRationalConst(big.NewRat(2, 1))).Simplify()

	expected := NewRationalConst(big.NewRat(2, 1))
	if !rf.Sub(expected).Simplify().IsZero() {
		t.Fatalf("ToPolyMV dropped/mangled denominator scaling: got %v, want %v", rf, expected)
	}
}
