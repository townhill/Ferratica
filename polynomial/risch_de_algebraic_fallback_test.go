package polynomial

import (
	"math/big"
	"testing"
)

func TestSolveSecondOrderBounded_ComputedDegreeBoundBeyondLegacyCap(t *testing.T) {
	baseVar := "x"
	D := &DiffOperator{VarDeriv: map[string]*RationalFunc{baseVar: rationalOne}}

	// ODE: y'' + y = x^11 + 110*x^9
	// Polynomial solution: y = x^11 (degree 11 > legacy cap 10).
	rhsNum := NewPolyMVTerm(baseVar, 11).Add(
		NewPolyMVTerm(baseVar, 9).Mul(NewPolyConst(big.NewRat(110, 1))),
	)
	ode := &scalarODE{
		Coeffs: []*RationalFunc{rationalOne, rationalZero},
		RHS:    NewRationalFunc(rhsNum, polyOne),
		Order:  2,
	}

	y, ok := solveSecondOrderBounded(ode, D, baseVar)
	if !ok || y == nil {
		t.Fatalf("expected polynomial solution for second-order ODE")
	}

	res := D.DerivRationalFunc(D.DerivRationalFunc(y)).Add(y).Sub(ode.RHS).Simplify()
	if !res.IsZero() {
		t.Fatalf("invalid solution residual: %v", res)
	}
}

func TestSolveHigherOrderBounded_ComputedDegreeBoundBeyondLegacyCap(t *testing.T) {
	baseVar := "x"
	D := &DiffOperator{VarDeriv: map[string]*RationalFunc{baseVar: rationalOne}}

	// ODE: y''' + y = x^7 + 210*x^4
	// Polynomial solution: y = x^7 (degree 7 > legacy cap 5 for order 3).
	rhsNum := NewPolyMVTerm(baseVar, 7).Add(
		NewPolyMVTerm(baseVar, 4).Mul(NewPolyConst(big.NewRat(210, 1))),
	)
	ode := &scalarODE{
		Coeffs: []*RationalFunc{rationalOne, rationalZero, rationalZero},
		RHS:    NewRationalFunc(rhsNum, polyOne),
		Order:  3,
	}

	y, ok := solveHigherOrderBounded(ode, D, baseVar)
	if !ok || y == nil {
		t.Fatalf("expected polynomial solution for higher-order ODE")
	}

	res := D.DerivRationalFunc(D.DerivRationalFunc(D.DerivRationalFunc(y))).Add(y).Sub(ode.RHS).Simplify()
	if !res.IsZero() {
		t.Fatalf("invalid solution residual: %v", res)
	}
}

func TestSolveCoupledRDEByElimination_SolvesCyclicNonTriangular(t *testing.T) {
	baseVar := "x"
	D := &DiffOperator{VarDeriv: map[string]*RationalFunc{baseVar: rationalOne}}

	// Cyclic dependency graph: 0 -> 1 and 1 -> 0 (not permutation triangularizable).
	// But our new general uncoupling logic can handle it!
	A := [][]*RationalFunc{
		{rationalZero, rationalOne},
		{rationalOne, rationalZero},
	}
	G := []*RationalFunc{rationalZero, rationalZero}

	y, err := solveCoupledRDEByElimination(A, G, D, baseVar, 2)
	if err != nil {
		t.Fatalf("expected successful uncoupling, got error: %v", err)
	}
	if len(y) != 2 || y[0] == nil || y[1] == nil {
		t.Fatalf("invalid solution vector")
	}

	for i := 0; i < 2; i++ {
		res := D.DerivRationalFunc(y[i])
		for j := 0; j < 2; j++ {
			if A[i][j] != nil && !A[i][j].IsZero() {
				res = res.Add(A[i][j].Mul(y[j]))
			}
		}
		res = res.Sub(G[i]).Simplify()
		if !res.IsZero() {
			t.Fatalf("equation %d residual is nonzero: %v", i, res)
		}
	}
}

func TestSolveCoupledRDEByElimination_DegreeBoundBeyondLegacyCap(t *testing.T) {
	baseVar := "x"
	D := &DiffOperator{VarDeriv: map[string]*RationalFunc{baseVar: rationalOne}}

	// Cyclic 2x2 system:
	//   y0' + y1 = 0
	//   y1' + y0 = -x^11
	// Eliminates to y0'' - y0 = x^11, whose polynomial solution has degree 11.
	// A hard cap of 10 would miss this.
	A := [][]*RationalFunc{
		{rationalZero, rationalOne},
		{rationalOne, rationalZero},
	}
	G := []*RationalFunc{
		rationalZero,
		NewRationalFunc(NewPolyMVTerm(baseVar, 11).Neg(), polyOne),
	}

	y, err := solveCoupledRDEByElimination(A, G, D, baseVar, 2)
	if err != nil {
		t.Fatalf("expected coupled solution for degree-11 forcing, got error: %v", err)
	}
	if len(y) != 2 || y[0] == nil || y[1] == nil {
		t.Fatalf("invalid solution vector")
	}
	if y[0].Num.Degree() <= 10 {
		t.Fatalf("expected high-degree component >10, got y0 degree %d", y[0].Num.Degree())
	}

	for i := 0; i < 2; i++ {
		res := D.DerivRationalFunc(y[i])
		for j := 0; j < 2; j++ {
			if A[i][j] != nil && !A[i][j].IsZero() {
				res = res.Add(A[i][j].Mul(y[j]))
			}
		}
		res = res.Sub(G[i]).Simplify()
		if !res.IsZero() {
			t.Fatalf("equation %d residual is nonzero: %v", i, res)
		}
	}
}

func TestSolveHomogeneousNullVectorRF_GeneralKernel(t *testing.T) {
	// Matrix with pivots in columns 0 and 2:
	// [1 0 0]
	// [0 0 1]
	// Kernel is span{(0,1,0)}.
	M := [][]*RationalFunc{
		{rationalOne, rationalZero, rationalZero},
		{rationalZero, rationalZero, rationalOne},
	}

	v, err := solveHomogeneousNullVectorRF(M, 3)
	if err != nil {
		t.Fatalf("expected nontrivial nullspace vector: %v", err)
	}
	if len(v) != 3 {
		t.Fatalf("unexpected vector length: %d", len(v))
	}
	if idx := highestNonZeroIndexRF(v); idx != 1 {
		t.Fatalf("expected highest nonzero index 1, got %d (vector=%v)", idx, v)
	}
	if v[2] != nil && !v[2].IsZero() {
		t.Fatalf("expected last component to be zero for this kernel, got %v", v[2])
	}

	for i := range M {
		sum := rationalZero
		for j := 0; j < 3; j++ {
			if M[i][j] != nil && !M[i][j].IsZero() {
				sum = sum.Add(M[i][j].Mul(v[j]))
			}
		}
		if !sum.Simplify().IsZero() {
			t.Fatalf("kernel verification failed on row %d: %v", i, sum)
		}
	}
}

func TestSolveCoupledRDEByElimination_PermutationTriangularizable(t *testing.T) {
	baseVar := "x"
	D := &DiffOperator{VarDeriv: map[string]*RationalFunc{baseVar: rationalOne}}

	// Dependency graph has edge 1 -> 0 only, so permutation [1,0] triangularizes.
	// System:
	//   D(y0) = 0
	//   D(y1) + y0 = 1
	A := [][]*RationalFunc{
		{rationalZero, rationalZero},
		{rationalOne, rationalZero},
	}
	G := []*RationalFunc{rationalZero, rationalOne}

	y, err := solveCoupledRDEByElimination(A, G, D, baseVar, 2)
	if err != nil {
		t.Fatalf("unexpected error: %v", err)
	}
	if len(y) != 2 || y[0] == nil || y[1] == nil {
		t.Fatalf("invalid solution vector")
	}

	for i := 0; i < 2; i++ {
		res := D.DerivRationalFunc(y[i])
		for j := 0; j < 2; j++ {
			if A[i][j] != nil && !A[i][j].IsZero() {
				res = res.Add(A[i][j].Mul(y[j]))
			}
		}
		res = res.Sub(G[i]).Simplify()
		if !res.IsZero() {
			t.Fatalf("equation %d residual is nonzero: %v", i, res)
		}
	}
}

func TestSolveCoupledRDESystem_General2x2Fallback_NonTriangularizableSolvable(t *testing.T) {
	baseVar := "x"
	D := &DiffOperator{VarDeriv: map[string]*RationalFunc{baseVar: rationalOne}}

	// Non-triangularizable (both off-diagonal entries nonzero), non-rotation 2x2:
	//   Dy1 + y2 = 0
	//   Dy2 + y1 = x
	// One solution is y1 = x, y2 = -1.
	A := [][]*RationalFunc{
		{rationalZero, rationalOne},
		{rationalOne, rationalZero},
	}
	G := []*RationalFunc{
		rationalZero,
		NewRationalFunc(NewPolyVar(baseVar), polyOne),
	}

	y, err := solveCoupledRDESystem(A, G, D, baseVar, nil)
	if err != nil {
		t.Fatalf("expected coupled solution, got error: %v", err)
	}
	if len(y) != 2 || y[0] == nil || y[1] == nil {
		t.Fatalf("invalid solution vector: %v", y)
	}

	for i := 0; i < 2; i++ {
		res := D.DerivRationalFunc(y[i])
		for j := 0; j < 2; j++ {
			res = res.Add(A[i][j].Mul(y[j]))
		}
		res = res.Sub(G[i]).Simplify()
		if !res.IsZero() {
			t.Fatalf("equation %d residual is nonzero: %v (solution=%v)", i, res, y)
		}
	}
}
