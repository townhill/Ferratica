package algebraic

import (
	"math/big"
	"testing"

	"ferratica/polynomial"
)

// Ferratica-8lqa part (1), specified verbatim by Ferratica-c6nh.
//
// G13's production fix (Ferratica-0e20) had only END-TO-END evidence plus a diagnostic
// test, which CLAUDE.md section 6 does not accept. c6nh blocked the cheap unit guard because the
// zero-in-field primitives mutated their argument; that blocker is gone, so the guard is written
// here.
//
// WHAT IS BEING PINNED. Over K = Q(sqrt3) the constant alpha satisfies alpha^2 = 3, so
// alpha^2 - 3 is the ZERO element of K even though, as an expression in Q(alpha), it is a
// perfectly good nonzero polynomial. Every comparison in the relative arithmetic depends on the
// zero test reducing by that relation. Multiplying the relation by anything -- x^3, alpha,
// (x+1) -- and placing it at any power of the extension variable must not change the verdict.
//
// THE NON-VACUITY HALF IS THE POINT. The same values must be reported NONZERO by the UNREDUCED
// algebraicFunctionIsZero. Without that, a zero test that simply returned true for everything
// would pass the first half, and the test would prove nothing about the constant relation
// actually being applied.

// zeroInFieldCurve builds y^3 = x, so that y^0, y^1 and y^2 are independent coefficient
// positions and a value placed at each is not folded away by reduction modulo the minimal
// polynomial.
func zeroInFieldCurve(t *testing.T) *AlgebraicExtension {
	t.Helper()
	one := polynomial.NewPolyConst(big.NewRat(1, 1))
	xRF := polynomial.NewRationalFunc(polynomial.NewPolyVar("x"), one)
	minPoly := polynomial.NewPolyOverFieldMonomial("y", polynomial.NewRationalOne(), 3).
		Add(polynomial.NewPolyOverFieldConst(xRF.Neg()))
	return NewAlgebraicExtension(minPoly, "x", "y")
}

func TestAlgebraicFunctionIsZeroInFieldUsesTheConstantRelation(t *testing.T) {
	field, _, alpha := quadraticConstantField(t)
	ext := zeroInFieldCurve(t)

	one := polynomial.NewPolyConst(big.NewRat(1, 1))
	three := polynomial.NewRationalConst(big.NewRat(3, 1))
	xRF := polynomial.NewRationalFunc(polynomial.NewPolyVar("x"), one)
	x3 := xRF.Mul(xRF).Mul(xRF)
	xPlus1 := xRF.Add(polynomial.NewRationalConst(big.NewRat(1, 1)))

	// alpha^2 - 3: the zero element of K = Q(sqrt3), and multiples of it.
	rel := alpha.Mul(alpha).Sub(three)
	vanishing := []struct {
		name  string
		coeff *polynomial.RationalFunc
	}{
		{"alpha^2-3", rel},
		{"x^3*(alpha^2-3)", x3.Mul(rel)},
		{"alpha*(alpha^2-3)", alpha.Mul(rel)},
		{"(x+1)*(alpha^2-3)", xPlus1.Mul(rel)},
	}

	for _, vc := range vanishing {
		for _, deg := range []int{0, 1, 2} {
			f := NewAlgebraicFunction(
				polynomial.NewPolyOverFieldMonomial(ext.ExtVar, vc.coeff, deg), ext)

			if !algebraicFunctionIsZeroInField(f, field) {
				t.Errorf("%s at y^%d: must be ZERO in K = Q(sqrt3); the constant relation alpha^2=3 was not applied",
					vc.name, deg)
			}

			// NON-VACUITY: without the field, the same value must NOT look zero. If it did,
			// the assertion above would be satisfied by a zero test that swallowed everything.
			if algebraicFunctionIsZero(f) {
				t.Errorf("%s at y^%d: the UNREDUCED test reports zero, so the reduced assertion above proves nothing",
					vc.name, deg)
			}
		}
	}
}

// TestAlgebraicFunctionIsZeroInFieldKeepsNonzeroValuesNonzero is the soundness half: a zero test
// that reduced too aggressively would silently discard real terms downstream.
func TestAlgebraicFunctionIsZeroInFieldKeepsNonzeroValuesNonzero(t *testing.T) {
	field, _, alpha := quadraticConstantField(t)
	ext := zeroInFieldCurve(t)

	one := polynomial.NewPolyConst(big.NewRat(1, 1))
	rationalOne := polynomial.NewRationalConst(big.NewRat(1, 1))
	two := polynomial.NewRationalConst(big.NewRat(2, 1))
	xRF := polynomial.NewRationalFunc(polynomial.NewPolyVar("x"), one)

	survivors := []struct {
		name  string
		coeff *polynomial.RationalFunc
	}{
		{"alpha", alpha},
		{"alpha+1", alpha.Add(rationalOne)},
		{"alpha^2-2", alpha.Mul(alpha).Sub(two)}, // = 1 in K, emphatically not 0
		{"x", xRF},
		{"1", rationalOne},
	}

	for _, sc := range survivors {
		for _, deg := range []int{0, 1, 2} {
			f := NewAlgebraicFunction(
				polynomial.NewPolyOverFieldMonomial(ext.ExtVar, sc.coeff, deg), ext)
			if algebraicFunctionIsZeroInField(f, field) {
				t.Errorf("%s at y^%d: reported ZERO in K = Q(sqrt3); the zero test is over-reducing",
					sc.name, deg)
			}
		}
	}
}
