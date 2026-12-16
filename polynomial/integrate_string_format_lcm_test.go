package polynomial

import (
	"math/big"
	"testing"
)

func TestClearCoefficientDenominators_UsesTrueLCM_IdenticalDenominators(t *testing.T) {
	x := NewPolyVar("x")
	tVar := "t"
	xPlus1 := x.Add(NewPolyConst(big.NewRat(1, 1)))

	coeff := NewRationalFunc(polyOne, xPlus1).Simplify()
	fNum := NewPolyOverFieldMonomial(tVar, coeff, 1).Add(NewPolyOverFieldConst(coeff))
	fDen := NewPolyOverFieldConst(rationalOne)

	fNumCleared, _ := clearCoefficientDenominators(fNum, fDen)

	c0 := coeffAtPolyOverField(fNumCleared, 0).Simplify()
	c1 := coeffAtPolyOverField(fNumCleared, 1).Simplify()
	if !rationalFuncEqual(c0, NewRationalOne()) {
		t.Fatalf("expected constant coefficient to clear to 1, got %v", c0)
	}
	if !rationalFuncEqual(c1, NewRationalOne()) {
		t.Fatalf("expected degree-1 coefficient to clear to 1, got %v", c1)
	}
}

func TestClearCoefficientDenominators_UsesTrueLCM_SharedFactors(t *testing.T) {
	x := NewPolyVar("x")
	tVar := "t"

	xPlus1 := x.Add(NewPolyConst(big.NewRat(1, 1)))
	xPlus2 := x.Add(NewPolyConst(big.NewRat(2, 1)))
	d1 := xPlus1
	d2 := xPlus1.Mul(xPlus2)

	coeff0 := NewRationalFunc(polyOne, d1).Simplify()
	coeff1 := NewRationalFunc(polyOne, d2).Simplify()
	fNum := NewPolyOverFieldMonomial(tVar, coeff1, 1).Add(NewPolyOverFieldConst(coeff0))
	fDen := NewPolyOverFieldConst(rationalOne)

	fNumCleared, _ := clearCoefficientDenominators(fNum, fDen)

	c0 := coeffAtPolyOverField(fNumCleared, 0).Simplify()
	c1 := coeffAtPolyOverField(fNumCleared, 1).Simplify()
	expectedC0 := NewRationalFunc(xPlus2, polyOne).Simplify()
	if !rationalFuncEqual(c0, expectedC0) {
		t.Fatalf("expected constant coefficient %v, got %v", expectedC0, c0)
	}
	if !rationalFuncEqual(c1, NewRationalOne()) {
		t.Fatalf("expected degree-1 coefficient to clear to 1, got %v", c1)
	}
}
