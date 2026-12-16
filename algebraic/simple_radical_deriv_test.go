package algebraic

import (
	"math/big"
	"testing"

	"ferratica/polynomial"
)

func TestDeriv_SimpleRadicalCubic_Y3MinusX(t *testing.T) {
	// y^3 - x = 0 => 3 y^2 y' - 1 = 0 => y' = 1/(3 y^2)
	baseVar := "x"
	extVar := "y"

	x := polynomial.NewPolyVar(baseVar)
	minPoly := polynomial.NewPolyOverFieldMonomial(extVar, polynomial.NewRationalOne(), 3).
		Sub(polynomial.NewPolyOverFieldConst(polynomial.NewRationalFunc(x, polynomial.NewPolyConst(big.NewRat(1, 1)))))

	ext := NewAlgebraicExtension(minPoly, baseVar, extVar)

	D := &polynomial.DiffOperator{VarDeriv: map[string]*polynomial.RationalFunc{
		baseVar: polynomial.NewRationalOne(),
	}}

	y := NewAlgebraicFunction(polynomial.NewPolyOverFieldMonomial(extVar, polynomial.NewRationalOne(), 1), ext)
	yPrime, err := y.Deriv(D)
	if err != nil {
		t.Fatalf("Deriv(y) failed: %v", err)
	}

	three := polynomial.NewRationalConst(big.NewRat(3, 1))
	y2 := y.Mul(y)
	lhs := yPrime.Mul(y2).Scale(three) // 3 y^2 y'

	one := NewAlgebraicFunction(polynomial.NewPolyOverFieldConst(polynomial.NewRationalOne()), ext)
	diff := lhs.Add(one.Scale(polynomial.NewRationalConst(big.NewRat(-1, 1))))

	if diff == nil || diff.Rep == nil || !diff.Rep.IsZero() {
		t.Fatalf("expected 3*y^2*Dy == 1, got %v", diff)
	}
}

func TestDeriv_SimpleRadicalCubic_Y3MinusX2Plus1(t *testing.T) {
	// y^3 - (x^2+1) = 0 => 3 y^2 y' - 2x = 0 => 3 y^2 y' = 2x
	baseVar := "x"
	extVar := "y"

	x := polynomial.NewPolyVar(baseVar)
	x2Plus1 := x.Mul(x).Add(polynomial.NewPolyConst(big.NewRat(1, 1)))
	minPoly := polynomial.NewPolyOverFieldMonomial(extVar, polynomial.NewRationalOne(), 3).
		Sub(polynomial.NewPolyOverFieldConst(polynomial.NewRationalFunc(x2Plus1, polynomial.NewPolyConst(big.NewRat(1, 1)))))

	ext := NewAlgebraicExtension(minPoly, baseVar, extVar)
	D := &polynomial.DiffOperator{VarDeriv: map[string]*polynomial.RationalFunc{
		baseVar: polynomial.NewRationalOne(),
	}}

	y := NewAlgebraicFunction(polynomial.NewPolyOverFieldMonomial(extVar, polynomial.NewRationalOne(), 1), ext)
	yPrime, err := y.Deriv(D)
	if err != nil {
		t.Fatalf("Deriv(y) failed: %v", err)
	}

	three := polynomial.NewRationalConst(big.NewRat(3, 1))
	two := polynomial.NewRationalConst(big.NewRat(2, 1))
	y2 := y.Mul(y)
	lhs := yPrime.Mul(y2).Scale(three) // 3 y^2 y'

	rhs := NewAlgebraicFunction(polynomial.NewPolyOverFieldConst(polynomial.NewRationalFunc(x, polynomial.NewPolyConst(big.NewRat(1, 1)))), ext).
		Scale(two)

	diff := lhs.Add(rhs.Scale(polynomial.NewRationalConst(big.NewRat(-1, 1))))
	if diff == nil || diff.Rep == nil || !diff.Rep.IsZero() {
		t.Fatalf("expected 3*y^2*Dy == 2x, got %v", diff)
	}
}
