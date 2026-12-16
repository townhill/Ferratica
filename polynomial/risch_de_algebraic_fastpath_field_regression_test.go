package polynomial

import (
	"testing"
)

func newNestedAlgebraicCoupledField(t *testing.T) (*DifferentialField, *RationalFunc, *RationalFunc) {
	t.Helper()

	field := NewDifferentialField("x")
	yMinPoly := NewPolyOverFieldMonomial("y", rationalOne, 2).
		Sub(NewPolyOverFieldConst(NewRationalFunc(NewPolyVar("x"), polyOne)))
	if err := field.AddAlgebraicExtension(yMinPoly, "y"); err != nil {
		t.Fatalf("failed to add y extension: %v", err)
	}

	yPlusOne := NewRationalFunc(NewPolyVar("y").Add(polyOne), polyOne)
	zMinPoly := NewPolyOverFieldMonomial("z", rationalOne, 2).
		Sub(NewPolyOverFieldConst(yPlusOne))
	if err := field.AddAlgebraicExtension(zMinPoly, "z"); err != nil {
		t.Fatalf("failed to add z extension: %v", err)
	}

	y := NewRationalFunc(NewPolyVar("y"), polyOne)
	dy := field.DerivOp.DerivRationalFunc(y).Simplify()
	return field, y, dy
}

func TestSolveCoupledRDESystem_DiagonalUsesCoefficientFieldSolver(t *testing.T) {
	field, _, dy := newNestedAlgebraicCoupledField(t)
	subField := field.GetSubField()

	A := [][]*RationalFunc{
		{rationalZero, rationalZero},
		{rationalZero, rationalZero},
	}
	G := []*RationalFunc{dy, rationalZero}

	sol, err := solveCoupledRDESystem(A, G, field.DerivOp, "x", field)
	if err != nil {
		t.Fatalf("solveCoupledRDESystem failed: %v", err)
	}
	if len(sol) != 2 || sol[0] == nil || sol[1] == nil {
		t.Fatalf("unexpected diagonal solution shape: %#v", sol)
	}
	if rationalFuncDependsOnVar(sol[0], "z") || rationalFuncDependsOnVar(sol[1], "z") {
		t.Fatalf("expected diagonal solution in coefficient field, got %#v", sol)
	}

	res0 := subField.DerivOp.DerivRationalFunc(sol[0]).Sub(dy).Simplify()
	if !IsZeroInField(res0, subField) {
		t.Fatalf("unexpected residual for diagonal solution[0]: %s", res0.String())
	}
	if !sol[1].IsZero() {
		t.Fatalf("expected second diagonal solution to stay zero, got %s", sol[1].String())
	}
}

func TestSolveCoupledRDESystem_UpperTriangularUsesCoefficientFieldSolver(t *testing.T) {
	field, y, dy := newNestedAlgebraicCoupledField(t)
	subField := field.GetSubField()

	A := [][]*RationalFunc{
		{rationalZero, rationalOne},
		{rationalZero, rationalZero},
	}
	G := []*RationalFunc{y, dy}

	sol, err := solveCoupledRDESystem(A, G, field.DerivOp, "x", field)
	if err != nil {
		t.Fatalf("solveCoupledRDESystem failed: %v", err)
	}
	if len(sol) != 2 || sol[0] == nil || sol[1] == nil {
		t.Fatalf("unexpected upper-triangular solution shape: %#v", sol)
	}
	if rationalFuncDependsOnVar(sol[0], "z") || rationalFuncDependsOnVar(sol[1], "z") {
		t.Fatalf("expected upper-triangular solution in coefficient field, got %#v", sol)
	}

	res0 := subField.DerivOp.DerivRationalFunc(sol[0]).Add(sol[1]).Sub(y).Simplify()
	res1 := subField.DerivOp.DerivRationalFunc(sol[1]).Sub(dy).Simplify()
	if !IsZeroInField(res0, subField) || !IsZeroInField(res1, subField) {
		t.Fatalf("unexpected upper-triangular residuals: r0=%s r1=%s", res0.String(), res1.String())
	}
}

func TestSolveFullCoupledRDE_ScalarUsesCoefficientFieldSolver(t *testing.T) {
	field, _, dy := newNestedAlgebraicCoupledField(t)
	subField := field.GetSubField()

	A := [][]*RationalFunc{{rationalZero}}
	G := []*RationalFunc{dy}

	sol, err := solveFullCoupledRDE(A, G, field.DerivOp, "x", 1, field)
	if err != nil {
		t.Fatalf("solveFullCoupledRDE failed: %v", err)
	}
	if len(sol) != 1 || sol[0] == nil {
		t.Fatalf("unexpected scalar solution shape: %#v", sol)
	}
	if rationalFuncDependsOnVar(sol[0], "z") {
		t.Fatalf("expected scalar solution in coefficient field, got %s", sol[0].String())
	}

	residual := subField.DerivOp.DerivRationalFunc(sol[0]).Sub(dy).Simplify()
	if !IsZeroInField(residual, subField) {
		t.Fatalf("unexpected scalar residual: %s", residual.String())
	}
}
