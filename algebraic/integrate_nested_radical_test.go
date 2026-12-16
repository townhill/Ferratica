package algebraic

import (
	"ferratica/polynomial"
	"math/big"
	"testing"
)

// TestIntegrateNestedRadical tests ∫ 1/sqrt(x + sqrt(x)) dx
// Expected result: 2*sqrt(x + sqrt(x)) - 2*log(...)
func TestIntegrateNestedRadical(t *testing.T) {
	// Base: x
	baseVar := "x"

	// Extension 1: y1^2 = x
	y1Var := "y1"
	one := polynomial.NewRationalOne()
	/*
		y1Sq := polynomial.NewPolyOverFieldMonomial(y1Var, one, 2) // y1^2
	*/
	xPoly := polynomial.NewPolyVar(baseVar)
	xRat := polynomial.NewRationalFunc(xPoly, polynomial.NewPolyConst(big.NewRat(1, 1)))
	/*
		negX := polynomial.NewPolyOverFieldConst(xRat.Neg())
	*/
	// minPoly1 unused

	/*
	   ext1 unused but structure conceptual
	*/

	// Extension 2: y2^2 = x + y1
	y2Var := "y2"
	y2Sq := polynomial.NewPolyOverFieldMonomial(y2Var, one, 2) // y2^2

	// Const term: -(x + y1)
	y1PolyMV := polynomial.NewPolyVar(y1Var)
	y1Rat := polynomial.NewRationalFunc(y1PolyMV, polynomial.NewPolyConst(big.NewRat(1, 1)))
	xPlusY1 := xRat.Add(y1Rat)
	negXPlusY1 := xPlusY1.Neg()

	minPoly2 := y2Sq.Add(polynomial.NewPolyOverFieldConst(negXPlusY1)) // y2^2 - (x+y1)

	ext2 := &AlgebraicExtension{
		BaseVar:     baseVar,
		ExtVar:      y2Var,
		MinimalPoly: minPoly2,
	}

	// Integrand: 1/y2
	invXPlusY1 := polynomial.NewRationalOne().Div(xPlusY1)
	fRep := polynomial.NewPolyOverFieldMonomial(y2Var, invXPlusY1, 1)
	f := NewAlgebraicFunction(fRep, ext2)

	// DiffOperator
	D := &polynomial.DiffOperator{
		VarDeriv: map[string]*polynomial.RationalFunc{},
	}
	// D(x) = 1
	D.VarDeriv[baseVar] = polynomial.NewRationalOne()
	// D(y1) = 1/(2y1)
	twoRat := polynomial.NewRationalConst(big.NewRat(2, 1))
	twoY1 := y1Rat.Mul(twoRat)
	dy1 := polynomial.NewRationalOne().Div(twoY1)
	D.VarDeriv[y1Var] = dy1

	// D(y2)?
	// y2^2 = x + y1
	// 2 y2 y2' = 1 + y1' = 1 + 1/(2y1) = (2y1+1)/(2y1).
	// y2' = (2y1+1)/(4 y1 y2).
	// = (2y1+1)/(4 y1 (x+y1)) * y2 ?? No.
	// y2' = (2y1+1)/(4y1) * 1/y2.
	// We represent 1/y2 as y2/(x+y1).
	// y2' = (2y1+1)/(4y1(x+y1)) * y2.
	// So coeff is (2y1+1)/(4y1(x+y1)).

	// D(y2) is implicit
	// D(y2) is NOT in Base Field (contains y2).
	// DiffOperator VarDeriv maps string -> RationalFunc.
	// RationalFunc is in Base Field (x, y1).
	// Can D handle y2 derivation?
	// The `integrate` function usually requires D on Base Field.
	// `D` passed to `integrate` is D on k(x, y1).
	// It should define D(x) and D(y1).
	// It does NOT need D(y2) because that is implied by MinimalPoly.
	// So we just set D(x) and D(y1).

	// Run Integrate
	res, err := Integrate(f, nil, D)
	if err != nil {
		t.Fatalf("Integrate failed: %v", err)
	}

	t.Logf("Result: %v + %v", res.RationalPart, res.LogTerms)

	if len(res.LogTerms) == 0 {
		t.Errorf("Expected Log terms, found none")
	}
	if res.RationalPart.Rep.IsZero() {
		// Maybe rational part is zero?
		// Integral of 1/sqrt(x+sqrt(x)) -> 2 sqrt(x+sqrt(x)) ...
		// Rational part is 2*y2. Non-zero.
		t.Errorf("Expected non-zero rational part")
	}
}
