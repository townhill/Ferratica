package algebraic

import (
	"ferratica/polynomial"
	"math/big"
	"testing"
)

func TestReduceRatModPoly_InvertsDenominator(t *testing.T) {
	x := polynomial.NewPolyOverFieldVar("x")
	x2 := x.Mul(x)
	mod := x2.Add(polynomial.NewPolyOverFieldConst(polynomial.NewRationalOne())) // x^2 + 1

	num := x.Add(polynomial.NewPolyOverFieldConst(polynomial.NewRationalConst(big.NewRat(2, 1)))) // x + 2
	den := x.Add(polynomial.NewPolyOverFieldConst(polynomial.NewRationalOne()))                   // x + 1

	r := polynomial.NewRationalFunc(num.ToPolyMV(), den.ToPolyMV())
	res, err := reduceRatModPoly(r, mod)
	if err != nil {
		t.Fatalf("reduceRatModPoly returned error: %v", err)
	}

	numPoly, _ := polyMVToPolyOverField(r.Num, "x")
	denPoly, _ := polyMVToPolyOverField(r.Den, "x")

	invDen, err := polynomial.PolyModInverse(denPoly, mod)
	if err != nil {
		t.Fatalf("expected denominator to be invertible: %v", err)
	}

	expectedProd := numPoly.Mul(invDen)
	_, expectedPoly, _ := polynomial.PolyDivide(expectedProd, mod)
	expected := zPolyToRationalFunc(expectedPoly)

	if !res.Sub(expected).IsZero() {
		t.Fatalf("expected %v, got %v", expected, res)
	}
}

func TestReduceRatModPoly_DoesNotMutateZero(t *testing.T) {
	x := polynomial.NewPolyOverFieldVar("x")
	mod := x.Mul(x).Add(polynomial.NewPolyOverFieldConst(polynomial.NewRationalOne()))
	den := x.Add(polynomial.NewPolyOverFieldConst(polynomial.NewRationalOne()))

	zeroBefore := polynomial.NewPolyOverFieldZero()
	r := polynomial.NewRationalFunc(polynomial.NewPolyZero(), den.ToPolyMV())

	if _, err := reduceRatModPoly(r, mod); err != nil {
		t.Fatalf("unexpected error reducing zero rational: %v", err)
	}

	zeroAfter := polynomial.NewPolyOverFieldZero()
	if zeroAfter.Var != "" {
		t.Fatalf("zero polynomial variable mutated: %q", zeroAfter.Var)
	}
	if zeroBefore.Var != "" {
		t.Fatalf("zero polynomial variable mutated on original reference: %q", zeroBefore.Var)
	}
}
