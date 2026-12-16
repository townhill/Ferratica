package polynomial

import (
	"math/big"
	"testing"
)

func TestSolveConstantSystem_ReducesNonconstantMatrix(t *testing.T) {
	x := NewPolyVar("x")
	D := &DiffOperator{
		VarDeriv: map[string]*RationalFunc{
			"x": rationalOne,
		},
	}

	// c1 + x*c2 = x + 1, c1,c2 in Const(K)
	A := NewRFMatrix(1, 2)
	A.Set(0, 0, rationalOne)
	A.Set(0, 1, NewRationalFunc(x, polyOne))
	u := []*RationalFunc{NewRationalFunc(x.Add(NewPolyConst(big.NewRat(1, 1))), polyOne)}

	sol, ok, err := SolveConstantSystem(A, u, D, nil)
	if err != nil {
		t.Fatalf("SolveConstantSystem failed: %v", err)
	}
	if !ok {
		t.Fatalf("expected constant solution")
	}
	if len(sol) != 2 {
		t.Fatalf("expected 2 coefficients, got %d", len(sol))
	}

	if !sol[0].Sub(rationalOne).Simplify().IsZero() {
		t.Fatalf("expected c1=1, got %v", sol[0])
	}
	if !sol[1].Sub(rationalOne).Simplify().IsZero() {
		t.Fatalf("expected c2=1, got %v", sol[1])
	}
}

func TestSolveConstantSystem_NoConstantSolutionWhenRHSRemainsNonconstant(t *testing.T) {
	x := NewPolyVar("x")
	x2 := x.Mul(x)
	D := &DiffOperator{
		VarDeriv: map[string]*RationalFunc{
			"x": rationalOne,
		},
	}

	// c1 + x*c2 = x^2 + 1 has no constant solution.
	A := NewRFMatrix(1, 2)
	A.Set(0, 0, rationalOne)
	A.Set(0, 1, NewRationalFunc(x, polyOne))
	u := []*RationalFunc{NewRationalFunc(x2.Add(NewPolyConst(big.NewRat(1, 1))), polyOne)}

	_, ok, err := SolveConstantSystem(A, u, D, nil)
	if err != nil {
		t.Fatalf("SolveConstantSystem failed: %v", err)
	}
	if ok {
		t.Fatalf("expected no constant solution")
	}
}

func TestSolveConstantLinearCombinationRF_UsesConstantSystemReduction(t *testing.T) {
	x := NewPolyVar("x")
	D := &DiffOperator{
		VarDeriv: map[string]*RationalFunc{
			"x": rationalOne,
		},
	}

	target := NewRationalFunc(x.Add(NewPolyConst(big.NewRat(1, 1))), polyOne) // x + 1
	basis := []*RationalFunc{
		rationalOne,
		NewRationalFunc(x, polyOne),
	}

	coeffs, ok, err := solveConstantLinearCombinationRF(target, basis, D, nil)
	if err != nil {
		t.Fatalf("solveConstantLinearCombinationRF failed: %v", err)
	}
	if !ok {
		t.Fatalf("expected constant linear combination to exist")
	}
	if len(coeffs) != 2 {
		t.Fatalf("expected 2 coefficients, got %d", len(coeffs))
	}

	if !coeffs[0].Sub(rationalOne).Simplify().IsZero() {
		t.Fatalf("expected c1=1, got %v", coeffs[0])
	}
	if !coeffs[1].Sub(rationalOne).Simplify().IsZero() {
		t.Fatalf("expected c2=1, got %v", coeffs[1])
	}
}
