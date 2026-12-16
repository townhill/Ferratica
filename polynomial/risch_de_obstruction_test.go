package polynomial

import (
	"math/big"
	"testing"
)

func TestDetectLogObstruction_fZero_UsesG(t *testing.T) {
	D := &DiffOperator{VarDeriv: map[string]*RationalFunc{
		"x": NewRationalOne(),
	}}

	// g = 1/(x^2 - 1)
	x := NewPolyVar("x")
	den := x.Mul(x).Sub(NewPolyConst(big.NewRat(1, 1)))
	g := NewRationalFunc(NewPolyConst(big.NewRat(1, 1)), den)

	logParts, ratPart, err := detectLogObstruction(rationalZero, g, D, "x", nil)
	if err != nil {
		t.Fatalf("detectLogObstruction errored: %v", err)
	}
	if ratPart == nil {
		t.Fatalf("expected non-nil rational part")
	}
	if len(logParts) == 0 {
		t.Fatalf("expected log obstruction parts for 1/(x^2-1), got none")
	}
}

func TestDetectLogObstruction_LogDerivativeIntegratingFactor(t *testing.T) {
	D := &DiffOperator{VarDeriv: map[string]*RationalFunc{
		"x": NewRationalOne(),
	}}

	// f = 1/x, g = 1/x^2.
	// Since f = D(x)/x, the integrating factor is μ = x and the effective integrand is:
	// μ*g = x*(1/x^2) = 1/x, which has a logarithmic obstruction.
	x := NewPolyVar("x")
	f := NewRationalFunc(NewPolyConst(big.NewRat(1, 1)), x)
	g := NewRationalFunc(NewPolyConst(big.NewRat(1, 1)), x.Mul(x))

	logParts, ratPart, err := detectLogObstruction(f, g, D, "x", nil)
	if err != nil {
		t.Fatalf("detectLogObstruction errored: %v", err)
	}
	if ratPart == nil {
		t.Fatalf("expected non-nil rational part")
	}
	if len(logParts) == 0 {
		t.Fatalf("expected log obstruction parts for integrating factor case, got none")
	}
}

func TestRischDEWithObstruction_AlgebraicZeroRHS(t *testing.T) {
	field := NewDifferentialField("x")

	aVar := "a"
	minPoly := NewPolyOverFieldMonomial(aVar, rationalOne, 2).
		Sub(NewPolyOverFieldConst(NewRationalConst(big.NewRat(2, 1))))
	if err := field.AddAlgebraicExtension(minPoly, aVar); err != nil {
		t.Fatalf("failed to add algebraic extension: %v", err)
	}

	aPoly := NewPolyVar(aVar)
	num := aPoly.Mul(aPoly).Sub(NewPolyConst(big.NewRat(2, 1)))
	den := NewPolyVar("x")
	g := NewRationalFunc(num, den)

	result, err := RischDEWithObstruction(rationalZero, g, field.DerivOp, field, "x")
	if err != nil {
		t.Fatalf("RischDEWithObstruction error: %v", err)
	}
	if result == nil || !result.HasSolution || !result.IsElementary {
		t.Fatalf("expected elementary solution for zero RHS in the algebraic constant field")
	}
	if !IsZeroInField(result.Y, field) {
		t.Fatalf("expected zero solution, got %s", result.Y)
	}
}

func TestRischDEWithObstruction_AlgebraicLogObstruction(t *testing.T) {
	field := NewDifferentialField("x")

	yVar := "y"
	xRF := NewRationalFunc(NewPolyVar("x"), polyOne)
	minPoly := NewPolyOverFieldMonomial(yVar, rationalOne, 2).
		Sub(NewPolyOverFieldConst(xRF))
	if err := field.AddAlgebraicExtension(minPoly, yVar); err != nil {
		t.Fatalf("failed to add algebraic extension: %v", err)
	}

	one := NewPolyConst(big.NewRat(1, 1))
	yPoly := NewPolyVar(yVar)
	den := yPoly.Mul(yPoly).Sub(one)
	g := NewRationalFunc(one, den)

	result, err := RischDEWithObstruction(rationalZero, g, field.DerivOp, field, yVar)
	if err != nil {
		t.Fatalf("RischDEWithObstruction error: %v", err)
	}
	if result == nil || result.HasSolution || !result.IsElementary {
		t.Fatalf("expected log obstruction for algebraic integrand, got %+v", result)
	}
	if len(result.LogObstruction) == 0 {
		t.Fatalf("expected non-empty log obstruction")
	}
}

func TestRischDEWithObstruction_AlgebraicFallback_NoIntegrator(t *testing.T) {
	original := algebraicIntegrator
	algebraicIntegrator = nil
	defer func() {
		algebraicIntegrator = original
	}()

	field := NewDifferentialField("x")

	yVar := "y"
	xRF := NewRationalFunc(NewPolyVar("x"), polyOne)
	minPoly := NewPolyOverFieldMonomial(yVar, rationalOne, 2).
		Sub(NewPolyOverFieldConst(xRF))
	if err := field.AddAlgebraicExtension(minPoly, yVar); err != nil {
		t.Fatalf("failed to add algebraic extension: %v", err)
	}

	one := NewPolyConst(big.NewRat(1, 1))
	yPoly := NewPolyVar(yVar)
	den := yPoly.Mul(yPoly).Sub(one)
	g := NewRationalFunc(one, den)

	result, err := RischDEWithObstruction(rationalZero, g, field.DerivOp, field, yVar)
	if err != nil {
		t.Fatalf("RischDEWithObstruction error: %v", err)
	}
	if result == nil || result.HasSolution || !result.IsElementary {
		t.Fatalf("expected log obstruction via fallback, got %+v", result)
	}
	if len(result.LogObstruction) == 0 {
		t.Fatalf("expected non-empty log obstruction with fallback")
	}
}
