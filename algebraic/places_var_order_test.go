package algebraic

import (
	"ferratica/polynomial"
	"math/big"
	"testing"
)

func TestRationalFuncValuationInVar_NestedTopVar(t *testing.T) {
	// Construct p(x,z) = z*(x-1) with canonical top-level Var likely "z".
	x := polynomial.NewPolyVar("x")
	z := polynomial.NewPolyVar("z")
	one := polynomial.NewPolyConst(big.NewRat(1, 1))
	p := z.Mul(x.Sub(one))

	r := polynomial.NewRationalFunc(p, polynomial.NewPolyConst(big.NewRat(1, 1)))
	a := polynomial.NewRationalConst(big.NewRat(1, 1))

	val := rationalFuncValuationInVar(r, "x", a)
	if val != 1 {
		t.Fatalf("expected ord_{x=1}(z*(x-1)) = 1, got %d", val)
	}
}

func TestPolynomialValuation_ReinterpretVar(t *testing.T) {
	// polynomialValuation should count (x-1) even when the PolyMV top-level variable is "z".
	x := polynomial.NewPolyVar("x")
	z := polynomial.NewPolyVar("z")
	one := polynomial.NewPolyConst(big.NewRat(1, 1))
	p := z.Mul(x.Sub(one)) // z*(x-1)

	prime := polynomial.NewPolyOverFieldVar("x").Sub(polynomial.NewPolyOverFieldConst(polynomial.NewRationalConst(big.NewRat(1, 1))))
	val := polynomialValuation(p, prime, "x")
	if val != 1 {
		t.Fatalf("expected valuation 1, got %d", val)
	}
}
