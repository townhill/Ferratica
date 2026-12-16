package algebraic

import (
	"ferratica/polynomial"
	"math/big"
	"testing"
)

func TestSolveLinearCombination_TwoVectorsConstant(t *testing.T) {
	// Curve: y^2 = x^3 + x (genus 1, but the linear solve works purely algebraically).
	x := polynomial.NewPolyOverFieldVar("x")
	x3 := x.Mul(x).Mul(x)
	minConst := polynomial.NewRationalFunc(x3.Add(x).Neg().ToPolyMV(), polynomial.NewPolyConst(big.NewRat(1, 1)))
	minPoly := polynomial.NewPolyOverFieldMonomial("y", polynomial.NewRationalOne(), 2).
		Add(polynomial.NewPolyOverFieldConst(minConst))
	ext := NewAlgebraicExtension(minPoly, "x", "y")

	v1 := NewAlgebraicFunction(polynomial.NewPolyOverFieldConst(polynomial.NewRationalOne()), ext)                   // 1
	v2 := NewAlgebraicFunction(polynomial.NewPolyOverFieldMonomial(ext.ExtVar, polynomial.NewRationalOne(), 1), ext) // y

	c1 := polynomial.NewRationalConst(big.NewRat(2, 1))
	c2 := polynomial.NewRationalConst(big.NewRat(3, 1))
	targetRep := polynomial.NewPolyOverFieldConst(c1).Add(polynomial.NewPolyOverFieldMonomial(ext.ExtVar, c2, 1))
	target := NewAlgebraicFunction(targetRep, ext)

	D := &polynomial.DiffOperator{VarDeriv: map[string]*polynomial.RationalFunc{"x": polynomial.NewRationalOne()}}
	coeffs, ok := solveLinearCombination([]*AlgebraicFunction{v1, v2}, target, ext, D)
	if !ok {
		t.Fatalf("expected a solution")
	}
	if len(coeffs) != 2 {
		t.Fatalf("expected 2 coefficients, got %d", len(coeffs))
	}
	if !coeffs[0].Sub(c1).IsZero() {
		t.Fatalf("expected c1=2, got %v", coeffs[0])
	}
	if !coeffs[1].Sub(c2).IsZero() {
		t.Fatalf("expected c2=3, got %v", coeffs[1])
	}
}

func TestSolveLinearCombination_TwoVectorsRationalInX(t *testing.T) {
	// Curve: y^2 = x^3 + x
	x := polynomial.NewPolyOverFieldVar("x")
	x3 := x.Mul(x).Mul(x)
	minConst := polynomial.NewRationalFunc(x3.Add(x).Neg().ToPolyMV(), polynomial.NewPolyConst(big.NewRat(1, 1)))
	minPoly := polynomial.NewPolyOverFieldMonomial("y", polynomial.NewRationalOne(), 2).
		Add(polynomial.NewPolyOverFieldConst(minConst))
	ext := NewAlgebraicExtension(minPoly, "x", "y")

	// v1 = 1/x
	xRF := polynomial.NewRationalFunc(polynomial.NewPolyVar("x"), polynomial.NewPolyConst(big.NewRat(1, 1)))
	invX := xRF.Inv()
	v1 := NewAlgebraicFunction(polynomial.NewPolyOverFieldConst(invX), ext)

	// v2 = y/(x+1)
	xPlusOne := polynomial.NewPolyVar("x").Add(polynomial.NewPolyConst(big.NewRat(1, 1)))
	invXPlusOne := polynomial.NewRationalFunc(polynomial.NewPolyConst(big.NewRat(1, 1)), xPlusOne)
	v2Rep := polynomial.NewPolyOverFieldMonomial(ext.ExtVar, invXPlusOne, 1)
	v2 := NewAlgebraicFunction(v2Rep, ext)

	// target = 2/x + 3*y/(x+1)
	c1 := polynomial.NewRationalConst(big.NewRat(2, 1))
	c2 := polynomial.NewRationalConst(big.NewRat(3, 1))
	targetRep := polynomial.NewPolyOverFieldConst(c1.Mul(invX)).Add(polynomial.NewPolyOverFieldMonomial(ext.ExtVar, c2.Mul(invXPlusOne), 1))
	target := NewAlgebraicFunction(targetRep, ext)

	D := &polynomial.DiffOperator{VarDeriv: map[string]*polynomial.RationalFunc{"x": polynomial.NewRationalOne()}}
	coeffs, ok := solveLinearCombination([]*AlgebraicFunction{v1, v2}, target, ext, D)
	if !ok {
		t.Fatalf("expected a solution")
	}
	if len(coeffs) != 2 {
		t.Fatalf("expected 2 coefficients, got %d", len(coeffs))
	}
	if !coeffs[0].Sub(c1).IsZero() {
		t.Fatalf("expected c1=2, got %v", coeffs[0])
	}
	if !coeffs[1].Sub(c2).IsZero() {
		t.Fatalf("expected c2=3, got %v", coeffs[1])
	}
}

func TestIntegrateViaRiemannRoch_FindsXForConstantOne(t *testing.T) {
	// On y^2 = x^3 + x (genus 1), the antiderivative of 1 is x.
	x := polynomial.NewPolyOverFieldVar("x")
	x3 := x.Mul(x).Mul(x)
	minConst := polynomial.NewRationalFunc(x3.Add(x).Neg().ToPolyMV(), polynomial.NewPolyConst(big.NewRat(1, 1)))
	minPoly := polynomial.NewPolyOverFieldMonomial("y", polynomial.NewRationalOne(), 2).
		Add(polynomial.NewPolyOverFieldConst(minConst))
	ext := NewAlgebraicExtension(minPoly, "x", "y")

	basis, err := ComputeIntegralBasis(ext)
	if err != nil {
		t.Fatalf("ComputeIntegralBasis failed: %v", err)
	}

	f := NewAlgebraicFunction(polynomial.NewPolyOverFieldConst(polynomial.NewRationalOne()), ext)
	antideriv, err := IntegrateViaRiemannRoch(f, basis, nil)
	if err != nil {
		t.Fatalf("IntegrateViaRiemannRoch errored: %v", err)
	}
	if antideriv == nil || antideriv.Rep == nil || antideriv.Rep.IsZero() {
		t.Fatalf("expected a non-zero antiderivative")
	}

	deriv, err := antideriv.Deriv(nil)
	if err != nil {
		t.Fatalf("derivative failed: %v", err)
	}
	negOne := polynomial.NewRationalConst(big.NewRat(-1, 1))
	diff := deriv.Add(f.Scale(negOne))
	if diff == nil || diff.Rep == nil || !diff.Rep.IsZero() {
		t.Fatalf("antiderivative check failed: got %v, expected %v", deriv, f)
	}
}

func TestSolveLinearCombination_WithAlgebraicConstant(t *testing.T) {
	baseVar := "x"
	constVar := "a"
	extVar := "y"

	field := polynomial.NewDifferentialField(baseVar)
	aMinPoly := polynomial.NewPolyOverFieldMonomial(constVar, polynomial.NewRationalOne(), 2).
		Sub(polynomial.NewPolyOverFieldConst(polynomial.NewRationalConst(big.NewRat(2, 1))))
	if err := field.AddAlgebraicExtension(aMinPoly, constVar); err != nil {
		t.Fatalf("failed to add algebraic constant: %v", err)
	}

	x := polynomial.NewPolyOverFieldVar(baseVar)
	minConst := polynomial.NewRationalFunc(x.Mul(x).Mul(x).Add(x).Neg().ToPolyMV(), polynomial.NewPolyConst(big.NewRat(1, 1)))
	minPoly := polynomial.NewPolyOverFieldMonomial(extVar, polynomial.NewRationalOne(), 2).
		Add(polynomial.NewPolyOverFieldConst(minConst))
	ext := NewAlgebraicExtension(minPoly, baseVar, extVar)

	aRF := polynomial.NewRationalFunc(polynomial.NewPolyVar(constVar), polynomial.NewPolyConst(big.NewRat(1, 1)))
	v1 := NewAlgebraicFunction(polynomial.NewPolyOverFieldConst(polynomial.NewRationalOne()), ext)
	v2 := NewAlgebraicFunction(polynomial.NewPolyOverFieldMonomial(extVar, polynomial.NewRationalOne(), 1), ext)

	two := polynomial.NewRationalConst(big.NewRat(2, 1))
	targetRep := polynomial.NewPolyOverFieldConst(aRF).Add(polynomial.NewPolyOverFieldMonomial(extVar, two, 1))
	target := NewAlgebraicFunction(targetRep, ext)

	coeffs, ok := solveLinearCombination([]*AlgebraicFunction{v1, v2}, target, ext, field.DerivOp)
	if !ok {
		t.Fatalf("expected a solution with algebraic constant coefficient")
	}
	if len(coeffs) != 2 {
		t.Fatalf("expected 2 coefficients, got %d", len(coeffs))
	}
	if !polynomial.IsZeroInField(coeffs[0].Sub(aRF), field) {
		t.Fatalf("expected c1=a, got %v", coeffs[0])
	}
	if !polynomial.IsZeroInField(coeffs[1].Sub(two), field) {
		t.Fatalf("expected c2=2, got %v", coeffs[1])
	}
}
