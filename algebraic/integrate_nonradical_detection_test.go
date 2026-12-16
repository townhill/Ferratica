package algebraic

import (
	"ferratica/polynomial"
	"math/big"
	"testing"
)

func TestIsNonRadicalAlgebraic_Positive(t *testing.T) {
	// Minimal polynomial: y^3 + x*y + 1
	x := polynomial.NewPolyOverFieldVar("x")
	xy := polynomial.NewPolyOverFieldMonomial("y", polynomial.NewRationalFunc(x.ToPolyMV(), polynomial.NewPolyConst(big.NewRat(1, 1))), 1)
	y3 := polynomial.NewPolyOverFieldMonomial("y", polynomial.NewRationalOne(), 3)
	min := y3.Add(xy).Add(polynomial.NewPolyOverFieldConst(polynomial.NewRationalOne()))
	ext := NewAlgebraicExtension(min, "x", "y")

	if !isNonRadicalAlgebraic(min, ext) {
		t.Fatalf("expected non-radical detection to be true")
	}
}

func TestIsNonRadicalAlgebraic_Negative(t *testing.T) {
	// Minimal polynomial: y^3 - x (simple radical)
	x := polynomial.NewPolyOverFieldVar("x")
	minConst := polynomial.NewRationalFunc(x.Neg().ToPolyMV(), polynomial.NewPolyConst(big.NewRat(1, 1)))
	min := polynomial.NewPolyOverFieldMonomial("y", polynomial.NewRationalOne(), 3).
		Add(polynomial.NewPolyOverFieldConst(minConst))
	ext := NewAlgebraicExtension(min, "x", "y")

	if isNonRadicalAlgebraic(min, ext) {
		t.Fatalf("expected radical to be detected as non-nonradical")
	}
}
