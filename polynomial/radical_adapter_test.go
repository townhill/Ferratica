package polynomial

import (
	"fmt"
	"math/big"
	"testing"
)

func TestMinimalPolyForRadicalExtension_BuildsTnMinusF(t *testing.T) {
	x := NewPolyVar("x")
	f := NewRationalFunc(x, polyOne)

	ext := &RadicalExtension{
		Var:      "y",
		Degree:   3,
		Radicand: f,
	}

	minPoly, err := minimalPolyForRadicalExtension(ext)
	if err != nil {
		t.Fatalf("minimalPolyForRadicalExtension failed: %v", err)
	}
	if minPoly == nil {
		t.Fatal("minimalPolyForRadicalExtension returned nil")
	}

	if minPoly.Var != "y" {
		t.Fatalf("Var: expected %q, got %q", "y", minPoly.Var)
	}
	if minPoly.Degree() != 3 {
		t.Fatalf("Degree: expected %d, got %d", 3, minPoly.Degree())
	}
	if minPoly.Head == nil || minPoly.Head.Exp != 3 || minPoly.Head.Coeff == nil || !minPoly.Head.Coeff.IsOne() {
		t.Fatalf("Head term: expected monic y^3, got %v", minPoly.Head)
	}
	if minPoly.Head.Next != nil {
		t.Fatalf("expected no intermediate y terms; got %v", minPoly.Head.Next)
	}
	if minPoly.Const == nil {
		t.Fatalf("expected constant term -f, got nil")
	}
	if !minPoly.Const.Add(f).Simplify().IsZero() {
		t.Fatalf("expected constant term -f; got %v, want %v", minPoly.Const, f.Neg())
	}
}

func TestIntegrateRadicalViaRegisteredAlgebraicIntegrator_Unregistered(t *testing.T) {
	original := algebraicIntegrator
	algebraicIntegrator = nil
	t.Cleanup(func() { algebraicIntegrator = original })

	x := NewPolyVar("x")
	y := NewPolyVar("y")
	f := NewRationalFunc(x, polyOne)

	ext := &RadicalExtension{Var: "y", Degree: 3, Radicand: f}
	a := NewRationalFunc(y, polyOne)
	D := CreateBaseDiffOperator("x")

	res, ok, err := integrateRadicalViaRegisteredAlgebraicIntegrator(a, D, ext, "x", NewDifferentialField("x"))
	if err != nil {
		t.Fatalf("unexpected error: %v", err)
	}
	if ok {
		t.Fatalf("expected ok=false when no algebraic integrator is registered")
	}
	if res != nil {
		t.Fatalf("expected nil result when ok=false; got %v", res)
	}
}

func TestIntegrateRadicalViaRegisteredAlgebraicIntegrator_InvokesHook(t *testing.T) {
	original := algebraicIntegrator
	t.Cleanup(func() { algebraicIntegrator = original })

	called := false
	algebraicIntegrator = func(fNum, fDen, minimalPoly *PolyOverField, baseVar, extVar string, D *DiffOperator, field *DifferentialField, tracer Tracer) (*IntegrationResult, error) {
		called = true

		if baseVar != "x" || extVar != "y" {
			return nil, fmt.Errorf("unexpected vars baseVar=%q extVar=%q", baseVar, extVar)
		}
		if minimalPoly == nil || minimalPoly.Var != "y" || minimalPoly.Degree() != 3 {
			return nil, fmt.Errorf("unexpected minimal polynomial: %v", minimalPoly)
		}
		if fNum == nil || fDen == nil {
			return nil, fmt.Errorf("unexpected nil fNum/fDen")
		}

		return &IntegrationResult{
			RationalPartNum: NewPolyOverFieldConst(NewRationalConst(big.NewRat(7, 1))),
			RationalPartDen: NewPolyOverFieldConst(NewRationalOne()),
			IsElementary:    true,
		}, nil
	}

	x := NewPolyVar("x")
	y := NewPolyVar("y")
	f := NewRationalFunc(x, polyOne)
	ext := &RadicalExtension{Var: "y", Degree: 3, Radicand: f}

	a := NewRationalFunc(y, polyOne)
	D := CreateBaseDiffOperator("x")

	res, ok, err := integrateRadicalViaRegisteredAlgebraicIntegrator(a, D, ext, "x", NewDifferentialField("x"))
	if err != nil {
		t.Fatalf("unexpected error: %v", err)
	}
	if !ok {
		t.Fatalf("expected ok=true when algebraic integrator is registered")
	}
	if !called {
		t.Fatalf("expected algebraic integrator to be called")
	}
	if res == nil || res.Integral == nil || !res.Elementary {
		t.Fatalf("unexpected result: %+v", res)
	}
	if res.Integral.Num.Const == nil || res.Integral.Num.Const.Cmp(big.NewRat(7, 1)) != 0 {
		t.Fatalf("expected integral 7, got %v", res.Integral)
	}
}
