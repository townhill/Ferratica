package polynomial

import (
	"math/big"
	"testing"
)

func TestSubstituteInPolyOverField_ReplacesGeneralPolynomialRadicand(t *testing.T) {
	x := NewPolyVar("x")
	y := NewPolyVar("y")

	// old = 1 - x^2, new = y^2.
	old := NewRationalFunc(polyOne.Sub(x.Mul(x)), polyOne)
	newRat := NewRationalFunc(y.Mul(y), polyOne)

	// f = (1 - x^2) * z + 3
	f := NewPolyOverFieldMonomial("z", old, 1).Add(NewPolyOverFieldConst(NewRationalConst(big.NewRat(3, 1))))
	got := substituteInPolyOverField(f, old, newRat)

	want := NewPolyOverFieldMonomial("z", newRat, 1).Add(NewPolyOverFieldConst(NewRationalConst(big.NewRat(3, 1))))
	if !got.Sub(want).IsZero() {
		t.Fatalf("unexpected substitution result\nwant: %s\ngot:  %s", want, got)
	}
}

func TestSubstituteInPolyOverField_RewritesPolynomialInRadicandPowers(t *testing.T) {
	x := NewPolyVar("x")
	y := NewPolyVar("y")

	// old = x^2 + 1, new = y^2.
	oldPoly := x.Mul(x).Add(polyOne)
	old := NewRationalFunc(oldPoly, polyOne)
	newRat := NewRationalFunc(y.Mul(y), polyOne)

	// f(x) = old^2 + 3*old + 5.
	fx := oldPoly.Mul(oldPoly).Add(oldPoly.Mul(NewPolyConst(big.NewRat(3, 1)))).Add(NewPolyConst(big.NewRat(5, 1)))
	f := RationalFuncToPolyOverField(NewRationalFunc(fx, polyOne), "x")
	got := substituteInPolyOverField(f, old, newRat)

	gotRF := convertPolyOverFieldToRatFunc(got)
	wantRF := rationalFuncPow(newRat, 2).Add(newRat.Mul(NewRationalConst(big.NewRat(3, 1)))).Add(NewRationalConst(big.NewRat(5, 1)))
	if !IsZeroInField(gotRF.Sub(wantRF).Simplify(), nil) {
		t.Fatalf("unexpected substitution value\nwant: %s\ngot:  %s", wantRF, gotRF)
	}
}

func TestSubstituteInPolyOverField_ReplacesExactRationalRadicand(t *testing.T) {
	x := NewPolyVar("x")
	y := NewPolyVar("y")

	// old = (x^2 + 1)/(x + 1), new = y^2.
	old := NewRationalFunc(x.Mul(x).Add(polyOne), x.Add(polyOne))
	newRat := NewRationalFunc(y.Mul(y), polyOne)

	f := NewPolyOverFieldMonomial("t", old, 1).Add(NewPolyOverFieldConst(NewRationalConst(big.NewRat(1, 1))))
	got := substituteInPolyOverField(f, old, newRat)
	want := NewPolyOverFieldMonomial("t", newRat, 1).Add(NewPolyOverFieldConst(NewRationalConst(big.NewRat(1, 1))))
	if !got.Sub(want).IsZero() {
		t.Fatalf("unexpected exact rational substitution\nwant: %s\ngot:  %s", want, got)
	}
}

func TestSubstituteInPolyOverField_RewritesLinearFractionalPowers(t *testing.T) {
	x := NewPolyVar("x")
	y := NewPolyVar("y")

	// old = (x+1)/(x-1), new = y^2.
	old := NewRationalFunc(x.Add(polyOne), x.Sub(polyOne))
	newRat := NewRationalFunc(y.Mul(y), polyOne)

	// coeff = old^2 + old + 2, represented as a rational function in x.
	coeff := old.Mul(old).Add(old).Add(NewRationalConst(big.NewRat(2, 1))).Simplify()
	f := NewPolyOverFieldMonomial("t", coeff, 1)

	got := substituteInPolyOverField(f, old, newRat)
	gotCoeff := coeffAtPolyOverField(got, 1).Simplify()
	wantCoeff := newRat.Mul(newRat).Add(newRat).Add(NewRationalConst(big.NewRat(2, 1))).Simplify()

	if !IsZeroInField(gotCoeff.Sub(wantCoeff).Simplify(), nil) {
		t.Fatalf("unexpected linear-fractional substitution\nwant coeff: %s\ngot coeff:  %s", wantCoeff, gotCoeff)
	}
}
