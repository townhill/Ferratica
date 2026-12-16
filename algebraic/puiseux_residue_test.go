package algebraic

import (
	"ferratica/polynomial"
	"math/big"
	"testing"
)

// y^2 - x^3 = 0 cusp; residue of y dx at origin should be 0.
func TestResiduePuiseuxCusp(t *testing.T) {
	x := polynomial.NewPolyOverFieldVar("x")
	x3 := x.Mul(x).Mul(x)
	// Use denominator of -1 to negate, same as puiseux_test.go
	constTerm := polynomial.NewPolyOverFieldConst(polynomial.NewRationalFunc(x3.ToPolyMV(), polynomial.NewPolyConst(big.NewRat(-1, 1))))
	y2 := polynomial.NewPolyOverFieldMonomial("y", polynomial.NewRationalOne(), 2)
	min := y2.Add(constTerm)

	ext := NewAlgebraicExtension(min, "x", "y")
	f := NewAlgebraicFunction(polynomial.NewPolyOverFieldMonomial("y", polynomial.NewRationalOne(), 1), ext)
	res, err := ResidueViaPuiseux(f, 3)
	if err != nil {
		t.Fatalf("ResidueViaPuiseux errored: %v", err)
	}
	if res.Sign() != 0 {
		t.Fatalf("expected residue 0, got %v", res)
	}
}
