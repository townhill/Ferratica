package polynomial

import (
	"math/big"
	"testing"
)

func TestRadicalPolyIntegrateGeneral_CubicElementaryPolynomial(t *testing.T) {
	D := CreateBaseDiffOperator("x")
	xRF := NewRationalFunc(NewPolyVar("x"), polyOne)
	ext := &RadicalExtension{
		Var:      "y",
		Degree:   3,
		Radicand: xRF,
	}

	// Integrand polynomial p(y)=y^2 in k(y), with y^3=x.
	p := NewPolyOverFieldMonomial("y", rationalOne, 2)
	anti, err := radicalPolyIntegrateGeneral(p, D, ext, "x")
	if err != nil {
		t.Fatalf("radicalPolyIntegrateGeneral returned error: %v", err)
	}
	if anti == nil || anti.IsZero() {
		t.Fatalf("expected non-zero antiderivative")
	}

	// Verify D(anti)=y^2 modulo y^3-x.
	field := NewDifferentialField("x")
	minPoly := NewPolyOverFieldMonomial("y", rationalOne, 3).Sub(
		NewPolyOverFieldConst(NewRationalConst(big.NewRat(1, 1)).Mul(xRF)),
	)
	if err := field.AddAlgebraicExtension(minPoly, "y"); err != nil {
		t.Fatalf("failed to add algebraic extension y^3-x: %v", err)
	}
	integrand := NewRationalFunc(NewPolyVar("y").Mul(NewPolyVar("y")), polyOne)
	residual := derivRational(anti, D, ext).Sub(integrand).Simplify()
	if !IsZeroInField(residual, field) {
		t.Fatalf("expected zero residual, got %v", residual)
	}
}

func TestIntegrateRadical_CubicLocalPathWithoutAlgebraicIntegratorUsesLocalSolver(t *testing.T) {
	prev := getAlgebraicIntegrator()
	defer RegisterAlgebraicIntegrator(prev)
	RegisterAlgebraicIntegrator(nil)

	D := CreateBaseDiffOperator("x")
	xRF := NewRationalFunc(NewPolyVar("x"), polyOne)
	ext := &RadicalExtension{
		Var:      "y",
		Degree:   3,
		Radicand: xRF,
	}

	integrand := NewRationalFunc(NewPolyVar("y").Mul(NewPolyVar("y")), polyOne)
	res, err := IntegrateRadical(integrand, D, ext, "x")
	if err != nil {
		t.Fatalf("expected local cubic radical solve without algebraic integrator, got error: %v", err)
	}
	if res == nil || !res.Elementary || res.Integral == nil || res.Integral.IsZero() {
		t.Fatalf("expected non-zero elementary result, got %+v", res)
	}
	match, verifyErr := verifySimpleRadicalDerivativeMatch(res.Integral, integrand, D, ext)
	if verifyErr != nil {
		t.Fatalf("verification error: %v", verifyErr)
	}
	if !match {
		t.Fatalf("result does not differentiate to input, integral=%v", res.Integral)
	}
}

func TestSolveCase3ByLocalAlgebraicRDE_CubicElementaryWithoutDelegation(t *testing.T) {
	prev := getAlgebraicIntegrator()
	defer RegisterAlgebraicIntegrator(prev)
	RegisterAlgebraicIntegrator(nil)

	D := CreateBaseDiffOperator("x")
	xRF := NewRationalFunc(NewPolyVar("x"), polyOne)
	ext := &RadicalExtension{
		Var:      "y",
		Degree:   3,
		Radicand: xRF,
	}

	// ∫ 1/y dx is elementary in y^3=x: one antiderivative is (3/2)*y^2.
	yRF := NewRationalFunc(NewPolyVar("y"), polyOne)
	integrand := rationalOne.Div(yRF).Simplify()

	res, ok, err := solveCase3ByLocalAlgebraicRDE(integrand, ext, D, "x")
	if err != nil {
		t.Fatalf("solveCase3ByLocalAlgebraicRDE failed: %v", err)
	}
	if !ok || res == nil || res.AlgebraicPart == nil || res.AlgebraicPart.IsZero() {
		t.Fatalf("expected non-zero local algebraic Case-3 solution, got ok=%v res=%+v", ok, res)
	}

	match, verifyErr := verifySimpleRadicalDerivativeMatch(res.AlgebraicPart, integrand, D, ext)
	if verifyErr != nil {
		t.Fatalf("verification error: %v", verifyErr)
	}
	if !match {
		t.Fatalf("local Case-3 algebraic RDE solution does not differentiate back to integrand; got %v", res.AlgebraicPart)
	}
}
