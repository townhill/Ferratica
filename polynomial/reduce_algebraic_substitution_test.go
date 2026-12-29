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

// Ferratica-zm7jq. For y^2 = x + 5 the variable x is y^2 - 5. The shortcut for a radicand that is a
// variable took x + 5 for x and wrote y^2 for x, which changed the integrand.
func TestSubstituteInPolyOverField_RadicandWithConstantTermIsNotAVariable(t *testing.T) {
	for _, radicand := range []string{"x+5", "x-1/2", "3*x+5", "x+a", "a*x+5", "x", "2*x"} {
		fb := NewFieldBuilder("x")
		old := rjcsr3RF(t, fb, radicand)
		y := NewPolyVar("y")
		newRat := NewRationalFunc(y.Mul(y), polyOne)
		for _, src := range []string{"x", "x^2+3*x+1", "1/(x+1)", "x*(x+7)", "x/(x^2+2)"} {
			f := rjcsr3RF(t, fb, src)
			p := NewPolyOverFieldMonomial("z", f, 1).Add(NewPolyOverFieldConst(rationalOne))
			got := substituteInPolyOverField(p, old, newRat)
			// Reading y^2 as the radicand again must give the polynomial back.
			back := getCoeffAtDegree(got, 1)
			value, ok := substitutePolySquare(back, "y", old)
			if !ok {
				t.Fatalf("y^2 = %s, coefficient %s: odd power of y in %s", radicand, src, back)
			}
			if !value.Sub(f).Simplify().IsZero() {
				t.Errorf("y^2 = %s: %s became %s, which is %s", radicand, src, back, value)
			}
		}
	}
}

// substitutePolySquare writes u for y^2 in r. ok is false when an odd power of y occurs.
func substitutePolySquare(r *RationalFunc, y string, u *RationalFunc) (*RationalFunc, bool) {
	part := func(p *PolyMV) (*RationalFunc, bool) {
		q := convertPolyMVToPolyOverField(p, y)
		sum := rationalZero
		for j := 0; j <= q.Degree(); j++ {
			c := coeffAtPolyOverField(q, j)
			if c.IsZero() {
				continue
			}
			if j%2 == 1 {
				return nil, false
			}
			sum = sum.Add(c.Mul(rationalFuncPow(u, j/2)))
		}
		return sum, true
	}
	num, okN := part(r.Num)
	den, okD := part(r.Den)
	if !okN || !okD {
		return nil, false
	}
	return num.Div(den).Simplify(), true
}
