package polynomial

// Ferratica-aj4tp: convertToZPoly must not drop a denominator that depends on z.
//
// Its result is the residue resultant R(z) whose roots ResidueReduce classifies. With a leftover
// denominator d(z) the numerator alone is R(z)*d(z): the roots of d are not residues, and they
// could turn an elementary integral into a "non-elementary" verdict. The denominator is cancelled
// exactly when it divides; otherwise the conversion declines with an error.

import (
	"math/big"
	"strings"
	"testing"
)

func reviewAj4tpInt(n int64) *PolyMV {
	return NewPolyConst(big.NewRat(n, 1))
}

// reviewAj4tpConst wraps Num/Den as a degree-0 PolyOverField WITHOUT simplifying the fraction.
func reviewAj4tpConst(num, den *PolyMV) *PolyOverField {
	return NewPolyOverFieldConst(&RationalFunc{Num: num, Den: den})
}

// reviewAj4tpWantZPoly is the expected conversion of a polynomial p in z.
func reviewAj4tpWantZPoly(t *testing.T, p *PolyMV) *PolyOverField {
	t.Helper()
	want, err := polyMVToPolyOverFieldByVar(p, "z")
	if err != nil {
		t.Fatalf("polyMVToPolyOverFieldByVar(%s): %v", p, err)
	}
	return want
}

func TestReviewAj4tpConvertToZPolyDenominator(t *testing.T) {
	x, z := NewPolyVar("x"), NewPolyVar("z")
	zPlus1 := z.Add(reviewAj4tpInt(1))
	zMinus2 := z.Sub(reviewAj4tpInt(2))

	t.Run("z-denominator-that-divides-is-cancelled", func(t *testing.T) {
		for _, tc := range []struct {
			name     string
			num, den *PolyMV
			want     *PolyMV
		}{
			{"(z+1)(z-2)x/(z+1)", zPlus1.Mul(zMinus2).Mul(x), zPlus1, zMinus2.Mul(x)},
			{"(z+1)^2(z-2)/(z+1)^2", zPlus1.Mul(zPlus1).Mul(zMinus2), zPlus1.Mul(zPlus1), zMinus2},
			{"3(z+1)(z-2)x/(3z+3)", reviewAj4tpInt(3).Mul(zPlus1).Mul(zMinus2).Mul(x), reviewAj4tpInt(3).Mul(zPlus1), zMinus2.Mul(x)},
		} {
			p := reviewAj4tpConst(tc.num, tc.den)
			if !polyHasVariable(p.Const.Den, "z") {
				t.Fatalf("%s: the fixture lost its z-dependent denominator", tc.name)
			}
			got, err := convertToZPoly(p, "z")
			if err != nil {
				t.Fatalf("%s: unexpected error: %v", tc.name, err)
			}
			want := reviewAj4tpWantZPoly(t, tc.want)
			if got == nil || !got.Sub(want).IsZero() {
				t.Fatalf("%s: got %s, want %s", tc.name, got, want)
			}
			if got.Degree() != want.Degree() {
				t.Fatalf("%s: degree in z = %d, want %d (the numerator alone has the extra roots of the denominator)",
					tc.name, got.Degree(), want.Degree())
			}
		}
	})

	t.Run("z-denominator-that-does-not-divide-is-an-error", func(t *testing.T) {
		for _, tc := range []struct {
			name     string
			num, den *PolyMV
		}{
			{"(xz+1)/(z+1)", x.Mul(z).Add(reviewAj4tpInt(1)), zPlus1},
			{"(z-2)/(z+1)", zMinus2, zPlus1},
			{"(z+1)(z-2)/(z+1)^2", zPlus1.Mul(zMinus2), zPlus1.Mul(zPlus1)},
			{"x/(x+z)", x, x.Add(z)},
		} {
			got, err := convertToZPoly(reviewAj4tpConst(tc.num, tc.den), "z")
			if err == nil {
				t.Fatalf("%s: got %s with no error; a z-dependent denominator was dropped", tc.name, got)
			}
			if got != nil {
				t.Fatalf("%s: got %s alongside the error %v", tc.name, got, err)
			}
			if !strings.Contains(err.Error(), "not a polynomial in z") {
				t.Fatalf("%s: error %q does not say the resultant is not a polynomial in z", tc.name, err)
			}
		}
	})

	t.Run("z-free-denominator-is-ignored-as-before", func(t *testing.T) {
		num := zMinus2.Mul(x).Add(reviewAj4tpInt(5))
		want := reviewAj4tpWantZPoly(t, num)
		for _, tc := range []struct {
			name string
			den  *PolyMV
		}{
			{"one", polyOne},
			{"constant", reviewAj4tpInt(3)},
			{"x+1", x.Add(reviewAj4tpInt(1))},
			{"x", x}, // shares no factor with the numerator; it must not be divided out either
		} {
			got, err := convertToZPoly(reviewAj4tpConst(num, tc.den), "z")
			if err != nil {
				t.Fatalf("%s: unexpected error: %v", tc.name, err)
			}
			if got == nil || !got.Sub(want).IsZero() {
				t.Fatalf("%s: got %s, want the numerator %s unchanged", tc.name, got, want)
			}
		}
	})

	t.Run("z-factor-cancels-and-z-free-factor-is-dropped", func(t *testing.T) {
		// ((z+1)(z-2)) / ((z+1)*x): the z-part cancels exactly, the z-free x is a unit of the
		// coefficient field and is dropped like any other z-free denominator.
		got, err := convertToZPoly(reviewAj4tpConst(zPlus1.Mul(zMinus2), zPlus1.Mul(x)), "z")
		if err != nil {
			t.Fatalf("unexpected error: %v", err)
		}
		if want := reviewAj4tpWantZPoly(t, zMinus2); got == nil || !got.Sub(want).IsZero() {
			t.Fatalf("got %s, want %s", got, want)
		}
	})

	t.Run("positive-degree-in-the-outer-variable-is-still-an-error", func(t *testing.T) {
		p := NewPolyOverFieldMonomial("t", NewRationalFunc(z, polyOne), 1).Add(reviewAj4tpConst(zMinus2, polyOne))
		got, err := convertToZPoly(p, "z")
		if err == nil {
			t.Fatalf("got %s with no error for a polynomial of degree %d in t", got, p.Degree())
		}
		if !strings.Contains(err.Error(), "expected 0") {
			t.Fatalf("error %q is not the existing degree error", err)
		}
	})

	t.Run("zero-and-plain-polynomials-are-unchanged", func(t *testing.T) {
		got, err := convertToZPoly(NewPolyOverFieldZero(), "z")
		if err != nil || got == nil || !got.IsZero() {
			t.Fatalf("zero: got (%v, %v), want the zero polynomial", got, err)
		}
		num := zPlus1.Mul(zMinus2).Mul(x)
		got, err = convertToZPoly(reviewAj4tpConst(num, polyOne), "z")
		if err != nil {
			t.Fatalf("polynomial: unexpected error: %v", err)
		}
		if want := reviewAj4tpWantZPoly(t, num); got == nil || !got.Sub(want).IsZero() {
			t.Fatalf("polynomial: got %s, want %s", got, want)
		}
	})
}
