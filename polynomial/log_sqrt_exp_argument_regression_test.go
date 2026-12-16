package polynomial

import (
	"math/big"
	"testing"
)

func TestFormalDerivativePolyOverFieldInVar_TowerCoefficientFamily(t *testing.T) {
	y1 := NewPolyVar("y1")
	x := NewPolyVar("x")
	den := x.Sub(y1.Mul(y1))
	coeff := NewRationalFunc(
		NewPolyConst(big.NewRat(-2, 1)).Mul(y1),
		den,
	).Simplify()
	p := NewPolyOverFieldMonomial("t2", coeff, 1)

	got, err := formalDerivativePolyOverFieldInVar(p, "t2")
	if err != nil {
		t.Fatalf("formalDerivativePolyOverFieldInVar returned error: %v", err)
	}
	if got == nil || got.Degree() != 0 || got.Const == nil {
		t.Fatalf("unexpected derivative shape: %#v", got)
	}
	if !got.Const.Sub(coeff).Simplify().IsZero() {
		t.Fatalf("unexpected derivative: got %v want %v", got.Const, coeff)
	}
}

func TestFormalDerivativePolyOverFieldInVar_CoefficientFieldDerivativeFamily(t *testing.T) {
	y1 := NewPolyVar("y1")
	x := NewPolyVar("x")
	den := x.Sub(y1.Mul(y1))
	coeff := NewRationalFunc(polyOne, den).Simplify()
	p := NewPolyOverFieldMonomial("t2", coeff, 3)

	got, err := formalDerivativePolyOverFieldInVar(p, "y1")
	if err != nil {
		t.Fatalf("formalDerivativePolyOverFieldInVar returned error: %v", err)
	}
	if got == nil || got.Var != "t2" || got.Degree() != 3 {
		t.Fatalf("unexpected derivative shape: %#v", got)
	}

	expectedCoeff := NewRationalFunc(
		NewPolyConst(big.NewRat(2, 1)).Mul(y1),
		den.Mul(den),
	).Simplify()
	gotCoeff := getCoeffAtDegree(got, 3).Simplify()
	if !gotCoeff.Sub(expectedCoeff).Simplify().IsZero() {
		t.Fatalf("unexpected coefficient derivative: got %v want %v", gotCoeff, expectedCoeff)
	}
}
