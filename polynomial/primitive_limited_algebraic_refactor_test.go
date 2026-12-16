package polynomial

import (
	"math/big"
	"testing"
)

func TestLimitedIntegrateAlgebraic_DirectConstantMultipleQuickPath(t *testing.T) {
	D := CreateBaseDiffOperator("x")
	field := NewDifferentialField("x")
	minPoly := NewPolyOverFieldMonomial("y", rationalOne, 2).Sub(NewPolyOverFieldConst(NewRationalFunc(NewPolyVar("x"), polyOne)))
	if err := field.AddAlgebraicExtension(minPoly, "y"); err != nil {
		t.Fatalf("failed to add algebraic extension: %v", err)
	}

	// y' = 1/(2y) for y^2=x.
	Dt := NewRationalConst(big.NewRat(1, 2)).Div(NewRationalFunc(NewPolyVar("y"), polyOne)).Simplify()
	a := NewRationalConst(big.NewRat(3, 1)).Mul(Dt).Simplify()

	ext := &Extension{
		Var:         "y",
		Type:        ExtensionAlgebraic,
		MinimalPoly: minPoly,
		Deriv:       Dt,
	}

	b, c, ok, err := limitedIntegrateAlgebraic(a, Dt, D, field, ext, "x")
	if err != nil {
		t.Fatalf("limitedIntegrateAlgebraic error: %v", err)
	}
	if !ok {
		t.Fatalf("expected quick-path solution for a=c*Dt")
	}
	if b == nil || !b.IsZero() {
		t.Fatalf("expected b=0, got %v", b)
	}
	if c == nil || !c.Sub(NewRationalConst(big.NewRat(3, 1))).Simplify().IsZero() {
		t.Fatalf("expected c=3, got %v", c)
	}
}

func TestLimitedIntegrateAlgebraic_ThetaDerivativeMultipleQuickPath(t *testing.T) {
	D := CreateBaseDiffOperator("x")
	field := NewDifferentialField("x")
	minPoly := NewPolyOverFieldMonomial("y", rationalOne, 2).Sub(NewPolyOverFieldConst(NewRationalFunc(NewPolyVar("x"), polyOne)))
	if err := field.AddAlgebraicExtension(minPoly, "y"); err != nil {
		t.Fatalf("failed to add algebraic extension: %v", err)
	}

	// y' = 1/(2y), a = 2*y' so the theta-derivative multiple stage should return b=2y, c=0.
	thetaDeriv := NewRationalConst(big.NewRat(1, 2)).Div(NewRationalFunc(NewPolyVar("y"), polyOne)).Simplify()
	a := NewRationalConst(big.NewRat(2, 1)).Mul(thetaDeriv).Simplify()

	ext := &Extension{
		Var:         "y",
		Type:        ExtensionAlgebraic,
		MinimalPoly: minPoly,
		Deriv:       thetaDeriv,
	}

	// Use Dt=1 so the direct c*Dt quick path cannot absorb a non-constant a.
	b, c, ok, err := limitedIntegrateAlgebraic(a, rationalOne, D, field, ext, "x")
	if err != nil {
		t.Fatalf("limitedIntegrateAlgebraic error: %v", err)
	}
	if !ok {
		t.Fatalf("expected theta-derivative multiple quick-path solution")
	}
	if c == nil || !c.IsZero() {
		t.Fatalf("expected c=0, got %v", c)
	}
	if b == nil || b.IsZero() {
		t.Fatalf("expected non-zero b")
	}

	y := NewRationalFunc(NewPolyVar("y"), polyOne)
	want := NewRationalConst(big.NewRat(2, 1)).Mul(y)
	if !b.Sub(want).Simplify().IsZero() {
		t.Fatalf("expected b=2*y, got %v", b)
	}
}
