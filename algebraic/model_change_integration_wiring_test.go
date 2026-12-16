package algebraic

import (
	"ferratica/polynomial"
	"math/big"
	"strings"
	"testing"
)

func TestChangeModelXMinusMY_RejectsDegreeDrop(t *testing.T) {
	baseVar := "x"
	extVar := "y"

	// y^2 - (x^2+25) = 0; m=1 causes y^2 coefficient cancellation under x -> x + m*y.
	x := polynomial.NewPolyOverFieldVar(baseVar)
	minPoly := polynomial.NewPolyOverFieldMonomial(extVar, polynomial.NewRationalOne(), 2).
		Add(polynomial.NewPolyOverFieldConst(
			polynomial.NewRationalFunc(
				x.Mul(x).Add(polynomial.NewPolyOverFieldConst(polynomial.NewRationalConst(big.NewRat(25, 1)))).Neg().ToPolyMV(),
				polynomial.NewPolyConst(big.NewRat(1, 1)),
			),
		))
	ext := NewAlgebraicExtension(minPoly, baseVar, extVar)

	f := NewAlgebraicFunction(
		polynomial.NewPolyOverFieldConst(polynomial.NewRationalOne()),
		ext,
	)
	_, _, _, err := ChangeModelXMinusMY(f, ext, 1)
	if err == nil {
		t.Fatalf("expected degree-drop model change to be rejected")
	}
	if !strings.Contains(err.Error(), "degree changed") {
		t.Fatalf("expected degree-change error, got: %v", err)
	}
}
