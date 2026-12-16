package polynomial

import (
	"math/big"
	"testing"
)

// Regression tests for Ferratica-vhtgd: factorOverTower appended every gcd candidate h
// without checking that it divides the running quotient in L[x]. The candidates of the per-level
// path are "not a gcd in L", the remainder of the division was discarded, and the division was
// PolyDivide over Q(tower variables) rather than modulo the tower, so the product of the returned
// list need not be the input.
//
// All tests use L = Q(a, b), a^2 = 2, b^2 = 3.

func vhtgdConst(p *PolyMV) *PolyOverField {
	return NewPolyOverFieldConst(NewRationalFunc(p, polyOne))
}

func vhtgdInt(n int64) *PolyMV { return NewPolyConst(big.NewRat(n, 1)) }

// vhtgdEqualModTower reports whether p and q are the same element of L[x].
func vhtgdEqualModTower(p, q *PolyOverField, ext *NestedAlgebraicExtension) bool {
	return IsZeroOverTower(p.Sub(q), ext)
}

func TestReviewVhtgdTowerExactQuotient(t *testing.T) {
	ext := CreateSqrt2Sqrt3Extension()
	a, b := NewPolyVar("a"), NewPolyVar("b")
	x := NewPolyOverFieldVar("x")
	ab := vhtgdConst(a.Mul(b))
	aSqMinus2 := a.Mul(a).Sub(vhtgdInt(2))

	xSqMinus6 := x.Mul(x).Add(vhtgdConst(vhtgdInt(-6)))
	xSqMinus2 := x.Mul(x).Add(vhtgdConst(vhtgdInt(-2)))
	// (a^2 - 2)*x + 1 is the constant 1 of L[x]: its leading coefficient vanishes in L.
	unitInDisguise := vhtgdConst(aSqMinus2).Mul(x).Add(vhtgdConst(vhtgdInt(1)))
	xPlus1 := x.Add(vhtgdConst(vhtgdInt(1)))

	accept := []struct {
		name         string
		remaining, h *PolyOverField
		want         *PolyOverField
	}{
		// x^2 - 6 = (x - ab)(x + ab): the remainder a^2*b^2 - 6 is nonzero over Q(a, b) and
		// vanishes only modulo the tower.
		{"x^2-6 by x-ab", xSqMinus6, x.Sub(ab), x.Add(ab)},
		{"x^2-6 by x+ab", xSqMinus6, x.Add(ab), x.Sub(ab)},
		// Non-monic divisor with a leading coefficient that is a unit of L, not a rational:
		// x^2 - 2 = (a*x - 2) * ((a/2)*x + 1).
		{"x^2-2 by a*x-2", xSqMinus2, vhtgdConst(a).Mul(x).Add(vhtgdConst(vhtgdInt(-2))),
			vhtgdConst(a.Mul(NewPolyConst(big.NewRat(1, 2)))).Mul(x).Add(vhtgdConst(vhtgdInt(1)))},
		// A dividend whose stated leading coefficient vanishes in L: (a^2-2)*x^3 + x^2 - 6 is
		// x^2 - 6 there.
		{"x^2-6 with a vanishing x^3 term by x-ab",
			vhtgdConst(aSqMinus2).Mul(x).Mul(x).Mul(x).Add(xSqMinus6), x.Sub(ab), x.Add(ab)},
	}
	for _, tc := range accept {
		quo, ok := towerExactQuotient(tc.remaining, tc.h, ext, "x")
		if !ok {
			t.Errorf("%s: an exact divisor in L[x] was rejected", tc.name)
			continue
		}
		if !vhtgdEqualModTower(quo, tc.want, ext) {
			t.Errorf("%s: quotient %v, want %v modulo the tower", tc.name, quo, tc.want)
		}
		if !vhtgdEqualModTower(quo.Mul(tc.h), tc.remaining, ext) {
			t.Errorf("%s: quotient*h = %v is not the dividend %v modulo the tower", tc.name, quo.Mul(tc.h), tc.remaining)
		}
		if quo.Degree() != tc.want.Degree() {
			t.Errorf("%s: quotient degree %d, want %d", tc.name, quo.Degree(), tc.want.Degree())
		}
	}

	reject := []struct {
		name         string
		remaining, h *PolyOverField
	}{
		// sqrt(2) is not a root of x^2 - 6.
		{"x^2-6 by x-a", xSqMinus6, x.Sub(vhtgdConst(a))},
		{"x^2-6 by x-b", xSqMinus6, x.Sub(vhtgdConst(b))},
		// The norm factor of x - 1 - ab: (x-1)^2 - 6 does not divide (x^2 - 6)(x + 1).
		{"(x^2-6)(x+1) by x^2-2x-5", xSqMinus6.Mul(xPlus1), x.Mul(x).Add(vhtgdConst(vhtgdInt(-2)).Mul(x)).Add(vhtgdConst(vhtgdInt(-5)))},
		// Leading coefficient zero modulo the tower.
		{"x^2-6 by (a^2-2)x+1", xSqMinus6, unitInDisguise},
		// The same divisor where division over Q(a, b) is EXACT with quotient x + 1: only the
		// leading-coefficient test can reject it, and it must, because in L[x] this h is the
		// constant 1, not a factor of degree 1.
		{"((a^2-2)x+1)(x+1) by (a^2-2)x+1", unitInDisguise.Mul(xPlus1), unitInDisguise},
		// Exact, but the quotient is a constant: not a proper factor.
		{"x^2-6 by 2x^2-12", xSqMinus6, xSqMinus6.Add(xSqMinus6)},
		// Divisor of larger degree.
		{"x+1 by x^2-6", xPlus1, xSqMinus6},
		// A polynomial in another variable is not an element of L[x].
		{"x^2-6 by z-ab", xSqMinus6, NewPolyOverFieldVar("z").Sub(ab)},
	}
	for _, tc := range reject {
		if quo, ok := towerExactQuotient(tc.remaining, tc.h, ext, "x"); ok {
			t.Errorf("%s: accepted with quotient %v", tc.name, quo)
		}
	}
}

func TestReviewVhtgdTowerFactorsMultiplyTo(t *testing.T) {
	ext := CreateSqrt2Sqrt3Extension()
	a, b := NewPolyVar("a"), NewPolyVar("b")
	x := NewPolyOverFieldVar("x")
	ab := vhtgdConst(a.Mul(b))
	xSqMinus6 := x.Mul(x).Add(vhtgdConst(vhtgdInt(-6)))
	xPlus1 := x.Add(vhtgdConst(vhtgdInt(1)))
	f := xSqMinus6.Mul(xPlus1)

	good := [][]*PolyOverField{
		{x.Sub(ab), x.Add(ab), xPlus1},
		{xSqMinus6, xPlus1},
		// Equal up to the unit a of L.
		{vhtgdConst(a).Mul(x.Sub(ab)), x.Add(ab), xPlus1},
		{f},
	}
	for i, factors := range good {
		if !towerFactorsMultiplyTo(f, factors, ext, "x") {
			t.Errorf("good list %d (%v) was not recognised as a factorization of %v", i, factors, f)
		}
	}
	bad := [][]*PolyOverField{
		{x.Sub(vhtgdConst(a)), x.Add(vhtgdConst(a)), xPlus1}, // product (x^2-2)(x+1)
		{x.Sub(ab), xPlus1},                    // a factor is missing
		{x.Sub(ab), x.Add(ab), xPlus1, xPlus1}, // a factor too many
		// The shape the old loop produced: a norm factor that does not divide, followed by the
		// quotient of a division whose remainder was thrown away.
		{x.Mul(x).Add(vhtgdConst(vhtgdInt(-2)).Mul(x)).Add(vhtgdConst(vhtgdInt(-5))), x.Add(vhtgdConst(vhtgdInt(3)))},
		{},
	}
	for i, factors := range bad {
		if towerFactorsMultiplyTo(f, factors, ext, "x") {
			t.Errorf("bad list %d (%v) was accepted as a factorization of %v", i, factors, f)
		}
	}
}

// TestReviewVhtgdFactorOverNestedExtensionProductIsInput: whatever FactorOverNestedExtension
// returns must multiply back to its input in L[x]. The inputs have roots k + ab, which the
// linear-root prefilter does not try, and whose rational norm factors (x-k)^2 - 6 have no common
// factor with f modulo either single level: the per-level loop is left holding the norm factor
// itself, which does not divide f.
func TestReviewVhtgdFactorOverNestedExtensionProductIsInput(t *testing.T) {
	a, b := NewPolyVar("a"), NewPolyVar("b")
	x := NewPolyOverFieldVar("x")
	root := func(k int64) *PolyOverField { // x - (k + ab)
		return x.Sub(vhtgdConst(vhtgdInt(k).Add(a.Mul(b))))
	}
	xSqPlus1 := x.Mul(x).Add(vhtgdConst(vhtgdInt(1)))

	cases := []struct {
		name string
		f    func(ext *NestedAlgebraicExtension) *PolyOverField
	}{
		{"(x-1-ab)(x-2-ab)(x-3-ab)", func(ext *NestedAlgebraicExtension) *PolyOverField {
			return ReduceCoeffsModTower(root(1).Mul(root(2)).Mul(root(3)), ext)
		}},
		{"(x-1-ab)(x-2-ab)(x-3-ab)(x-4-ab)", func(ext *NestedAlgebraicExtension) *PolyOverField {
			return ReduceCoeffsModTower(root(1).Mul(root(2)).Mul(root(3)).Mul(root(4)), ext)
		}},
		{"(x-1-ab)(x^2+1)", func(ext *NestedAlgebraicExtension) *PolyOverField {
			return ReduceCoeffsModTower(root(1).Mul(xSqPlus1), ext)
		}},
		{"(x-1-ab)(x-2-ab)(x^2+1)", func(ext *NestedAlgebraicExtension) *PolyOverField {
			return ReduceCoeffsModTower(root(1).Mul(root(2)).Mul(xSqPlus1), ext)
		}},
	}
	for _, tc := range cases {
		ext := CreateSqrt2Sqrt3Extension()
		f := tc.f(ext)
		factors, err := FactorOverNestedExtension(f, ext, "x")
		if err != nil {
			t.Errorf("%s: %v", tc.name, err)
			continue
		}
		if len(factors) == 0 {
			t.Errorf("%s: no factors returned", tc.name)
			continue
		}
		prod := factors[0]
		degSum := factors[0].Degree()
		for _, g := range factors[1:] {
			prod = ReduceCoeffsModTower(prod.Mul(g), ext)
			degSum += g.Degree()
		}
		if degSum != f.Degree() {
			t.Errorf("%s: factor degrees sum to %d, deg f = %d (factors %v)", tc.name, degSum, f.Degree(), factors)
		}
		if !towerFactorsMultiplyTo(f, factors, ext, "x") {
			t.Errorf("%s: the returned factors %v do not multiply to f = %v (product %v)", tc.name, factors, f, prod)
		}
	}
}
