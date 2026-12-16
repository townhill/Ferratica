package algebraic

import (
	"math/big"
	"testing"

	"ferratica/polynomial"
)

// Ferratica-rcx3: the Riemann-Roch vanishing conditions read DEEP local coefficients.
//
// constrainCandidatesByZeroConditions builds its condition rows from coefficients 0..order-1 of
// each candidate's local expansion. Until Ferratica-4mwq the series helper replaced an
// x-dependent denominator 1/den(x) by the CONSTANT 1/den(a) -- multiplication by the unit
// den(a)/den(x), which preserves the ORDER of vanishing but corrupts every coefficient after the
// first. 4mwq fixed that but only tested the residue consumer; this covers THIS one.
//
// THE CASE, entirely by hand. On y^3 = x above x = 1 the rational branch is
//
//	y = 1 + u/3 - u^2/9 + ...,   u = x - 1,   and   1/(x+1) = 1/(2+u) = 1/2 - u/4 + ...
//
// so the three candidates expand as
//
//	1          -> [1,   0    ]
//	y/(x+1)    -> [1/2, -1/12]      (exact)      vs  [1/2, 1/6] (constant-denominator)
//	y          -> [1,   1/3  ]
//
// Requiring a vanishing order of 2 at that place gives the rows [[1, 1/2, 1], [0, -1/12, 1/3]],
// whose kernel is spanned by (-3, 4, 1):
//
//	u^0:  -3 + 4*(1/2) + 1       = 0
//	u^1:   0 + 4*(-1/12) + 1/3   = 0
//
// The constant-denominator rows [[1, 1/2, 1], [0, 1/6, 1/3]] instead give (0, -2, 1), and that
// combination does NOT vanish to order 2: its true u^1 coefficient is -2*(-1/12) + 1/3 = 1/2.
// Both kernels have dimension 1, so a dimension check alone would not notice; the BASIS is what
// separates them, which is why this test pins the direction.
func TestRiemannRochZeroConditionsUseExactUnitDenominator(t *testing.T) {
	// y^3 = x
	x := polynomial.NewPolyOverFieldVar("x")
	minPoly := polynomial.NewPolyOverFieldMonomial("y", polynomial.NewRationalOne(), 3)
	minPoly = minPoly.Add(polynomial.NewPolyOverFieldConst(
		polynomial.NewRationalFunc(x.Neg().ToPolyMV(), polynomial.NewPolyConst(big.NewRat(1, 1)))))
	ext := NewAlgebraicExtension(minPoly, "x", "y")

	one := polynomial.NewPolyConst(big.NewRat(1, 1))
	rat := func(n *polynomial.PolyMV, d *polynomial.PolyMV) *polynomial.RationalFunc {
		return polynomial.NewRationalFunc(n, d)
	}
	xPlus1 := polynomial.NewPolyVar("x").Add(polynomial.NewPolyConst(big.NewRat(1, 1)))

	constOne := NewAlgebraicFunction(
		polynomial.NewPolyOverFieldConst(polynomial.NewRationalOne()), ext)
	yOverXPlus1 := NewAlgebraicFunction(
		polynomial.NewPolyOverFieldMonomial("y", rat(one, xPlus1), 1), ext)
	yAlone := NewAlgebraicFunction(
		polynomial.NewPolyOverFieldMonomial("y", polynomial.NewRationalOne(), 1), ext)

	candidates := []*AlgebraicFunction{constOne, yOverXPlus1, yAlone}

	// The place x = 1, first (rational) branch, with a required vanishing order of 2.
	prime := polynomial.NewPolyOverFieldVar("x").
		Sub(polynomial.NewPolyOverFieldConst(polynomial.NewRationalOne()))
	conds := []rrZeroCondition{{
		place: Place{Kind: PlaceFinite, Prime: prime, BranchIdx: 0},
		order: 2,
	}}

	got, ok := constrainCandidatesByZeroConditions(candidates, conds, ext)
	if !ok {
		t.Fatalf("constrainCandidatesByZeroConditions declined")
	}
	if len(got) != 1 {
		t.Fatalf("expected a 1-dimensional space of functions vanishing to order 2, got %d", len(got))
	}

	// Hand-derived answer: -3*1 + 4*(y/(x+1)) + 1*y.
	want := constOne.Scale(polynomial.NewRationalConst(big.NewRat(-3, 1))).
		Add(yOverXPlus1.Scale(polynomial.NewRationalConst(big.NewRat(4, 1)))).
		Add(yAlone)
	// What the constant-denominator approximation would have produced: -2*(y/(x+1)) + y.
	wrong := yOverXPlus1.Scale(polynomial.NewRationalConst(big.NewRat(-2, 1))).Add(yAlone)

	// The returned generator must be a nonzero multiple of `want`. Proportionality is checked
	// against the hand-derived function itself, NOT by re-expanding with the series helper this
	// test exists to exercise -- expanding with the helper would make the check vacuous, since a
	// buggy helper would be used by both the solver and the checker.
	coeffs, solved := solveLinearCombination([]*AlgebraicFunction{want}, got[0], ext, nil)
	if !solved || len(coeffs) != 1 || coeffs[0] == nil || coeffs[0].IsZero() {
		// Report whether it is the known-wrong direction, which is the informative failure.
		if _, isWrong := solveLinearCombination([]*AlgebraicFunction{wrong}, got[0], ext, nil); isWrong {
			t.Fatalf("generator is the CONSTANT-DENOMINATOR direction -2*y/(x+1) + y, whose u^1 "+
				"coefficient is 1/2, not 0; want a multiple of -3 + 4*y/(x+1) + y (got %v)",
				got[0].Rep)
		}
		t.Fatalf("generator %v is not a multiple of the hand-derived -3 + 4*y/(x+1) + y", got[0].Rep)
	}
}
