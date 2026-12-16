package algebraic

import (
	"ferratica/polynomial"
	"errors"
	"math/big"
	"strings"
	"testing"
)

func newSimpleDiffOp() *polynomial.DiffOperator {
	return &polynomial.DiffOperator{
		VarDeriv: map[string]*polynomial.RationalFunc{
			"x": polynomial.NewRationalOne(),
		},
	}
}

func TestCoupledODESystemIndependent(t *testing.T) {
	D := newSimpleDiffOp()
	sys := &CoupledODESystem{
		A:        nil,
		B:        []*polynomial.RationalFunc{polynomial.NewRationalConst(big.NewRat(1, 1))},
		D:        D,
		FieldVar: "x",
	}
	solutions, err := sys.Solve()
	if err != nil {
		t.Fatalf("Solve failed: %v", err)
	}
	if len(solutions) != 1 {
		t.Fatalf("expected 1 solution, got %d", len(solutions))
	}
	g := solutions[0]
	deriv := D.DerivRationalFunc(g)
	if !deriv.Sub(sys.B[0]).IsZero() {
		t.Fatalf("expected D(g)=1, got %v", deriv)
	}
}

func TestCoupledODESystemDiagonal(t *testing.T) {
	D := newSimpleDiffOp()
	lambda := polynomial.NewRationalConst(big.NewRat(2, 1)) // Dy + 2y = 0
	sys := &CoupledODESystem{
		A: [][]*polynomial.RationalFunc{
			{lambda},
		},
		B:        []*polynomial.RationalFunc{polynomial.NewRationalZero()},
		D:        D,
		FieldVar: "x",
	}
	solutions, err := sys.Solve()
	if err != nil {
		t.Fatalf("Solve failed: %v", err)
	}
	if len(solutions) != 1 {
		t.Fatalf("expected 1 solution, got %d", len(solutions))
	}
	g := solutions[0]
	deriv := D.DerivRationalFunc(g)
	left := deriv.Add(lambda.Mul(g))
	if !left.IsZero() {
		t.Fatalf("expected Dy + 2y = 0, got %v", left)
	}
}

func TestCoupledODESystemUpperTriangular(t *testing.T) {
	D := newSimpleDiffOp()
	// System:
	// Dg1 + g2 = 0
	// Dg2 = 1
	a22 := polynomial.NewRationalZero()
	a11 := polynomial.NewRationalZero()
	a12 := polynomial.NewRationalOne()
	sys := &CoupledODESystem{
		A: [][]*polynomial.RationalFunc{
			{a11, a12},
			{nil, a22},
		},
		B:        []*polynomial.RationalFunc{polynomial.NewRationalZero(), polynomial.NewRationalOne()},
		D:        D,
		FieldVar: "x",
	}
	solutions, err := sys.Solve()
	if err != nil {
		t.Fatalf("Solve failed: %v", err)
	}
	if len(solutions) != 2 {
		t.Fatalf("expected 2 solutions, got %d", len(solutions))
	}
	// Verify equations
	g1 := solutions[0]
	g2 := solutions[1]
	// Dg2 = 1
	dg2 := D.DerivRationalFunc(g2)
	if !dg2.Sub(polynomial.NewRationalOne()).IsZero() {
		t.Fatalf("expected Dg2 = 1, got %v", dg2)
	}
	// Dg1 + g2 = 0
	dg1 := D.DerivRationalFunc(g1)
	left := dg1.Add(g2)
	if !left.IsZero() {
		t.Fatalf("expected Dg1 + g2 = 0, got %v", left)
	}
}

func TestCoupledODESystemFullCouplingLinearizable(t *testing.T) {
	D := newSimpleDiffOp()
	zero := polynomial.NewRationalZero()
	one := polynomial.NewRationalOne()
	x := polynomial.NewRationalFunc(polynomial.NewPolyVar("x"), polynomial.NewPolyConst(big.NewRat(1, 1)))

	// Not upper- or lower-triangular, but elimination is linearizable because A[0][2]=0.
	// Dg0 + g1 = 1
	// Dg1 = 0
	// Dg2 + g0 = x
	sys := &CoupledODESystem{
		A: [][]*polynomial.RationalFunc{
			{zero, one, zero},
			{zero, zero, zero},
			{one, zero, zero},
		},
		B:        []*polynomial.RationalFunc{one, zero, x},
		D:        D,
		FieldVar: "x",
	}

	solutions, err := sys.Solve()
	if err != nil {
		t.Fatalf("Solve failed: %v", err)
	}
	if len(solutions) != 3 {
		t.Fatalf("expected 3 solutions, got %d", len(solutions))
	}

	for i := 0; i < 3; i++ {
		res := D.DerivRationalFunc(solutions[i])
		for j := 0; j < 3; j++ {
			aij := sys.A[i][j]
			if aij == nil || aij.IsZero() {
				continue
			}
			res = res.Add(aij.Mul(solutions[j]))
		}
		res = res.Sub(sys.B[i])
		if !res.IsZero() {
			t.Fatalf("residual not zero at component %d: %v", i, res)
		}
	}
}

func TestCoupledODESystemFullConstantRiccati(t *testing.T) {
	D := newSimpleDiffOp()
	zero := polynomial.NewRationalZero()
	one := polynomial.NewRationalOne()

	// Dg0 + g1 = 0
	// Dg1 + g0 = 0
	sys := &CoupledODESystem{
		A: [][]*polynomial.RationalFunc{
			{zero, one},
			{one, zero},
		},
		B:        []*polynomial.RationalFunc{zero, zero},
		D:        D,
		FieldVar: "x",
	}

	solutions, err := sys.Solve()
	if err != nil {
		t.Fatalf("Solve failed: %v", err)
	}
	if len(solutions) != 2 {
		t.Fatalf("expected 2 solutions, got %d", len(solutions))
	}

	for i := 0; i < 2; i++ {
		res := D.DerivRationalFunc(solutions[i])
		for j := 0; j < 2; j++ {
			aij := sys.A[i][j]
			if aij == nil || aij.IsZero() {
				continue
			}
			res = res.Add(aij.Mul(solutions[j]))
		}
		res = res.Sub(sys.B[i])
		if !res.IsZero() {
			t.Fatalf("residual not zero at component %d: %v", i, res)
		}
	}
}

func TestCoupledODESystemFullRiccatiNonConstantMultiplier(t *testing.T) {
	D := newSimpleDiffOp()
	zero := polynomial.NewRationalZero()
	one := polynomial.NewRationalOne()

	xPoly := polynomial.NewPolyVar("x")
	xRF := polynomial.NewRationalFunc(xPoly, polynomial.NewPolyConst(big.NewRat(1, 1)))
	invX := polynomial.NewRationalFunc(polynomial.NewPolyConst(big.NewRat(1, 1)), xPoly)

	// Construct a 2x2 system where triangularization requires solving a non-constant Riccati:
	//
	// A = [[1/x - x + 1, 1],
	//      [x,           0]]
	//
	// For the elimination multiplier m, the Riccati equation is:
	//   D(m) = 1*m^2 + (1/x - x + 1)*m - x
	// and m = x is a rational (non-constant) solution.
	a00 := invX.Sub(xRF).Add(one)
	sys := &CoupledODESystem{
		A: [][]*polynomial.RationalFunc{
			{a00, one},
			{xRF, zero},
		},
		B:        []*polynomial.RationalFunc{zero, zero},
		D:        D,
		FieldVar: "x",
	}

	solutions, err := sys.Solve()
	if err != nil {
		t.Fatalf("Solve failed: %v", err)
	}
	if len(solutions) != 2 {
		t.Fatalf("expected 2 solutions, got %d", len(solutions))
	}

	for i := 0; i < 2; i++ {
		res := D.DerivRationalFunc(solutions[i])
		for j := 0; j < 2; j++ {
			aij := sys.A[i][j]
			if aij == nil || aij.IsZero() {
				continue
			}
			res = res.Add(aij.Mul(solutions[j]))
		}
		res = res.Sub(sys.B[i])
		if !res.IsZero() {
			t.Fatalf("residual not zero at component %d: %v", i, res)
		}
	}
}

func TestCoupledODESystemFullRiccatiSystematicPolynomialSolution(t *testing.T) {
	D := newSimpleDiffOp()
	zero := polynomial.NewRationalZero()
	one := polynomial.NewRationalOne()

	xPoly := polynomial.NewPolyVar("x")
	xRF := polynomial.NewRationalFunc(xPoly, polynomial.NewPolyConst(big.NewRat(1, 1)))

	// System chosen so the Riccati elimination multiplier is m = x+1,
	// which is NOT among the simple heuristic candidates (0, ±1, aji/aij, etc.).
	//
	// A = [[0, 1],
	//      [x^2+2x, 0]]
	//
	// This induces the Riccati equation (for eliminating A[1][0]):
	//   Dm = m^2 - (x^2+2x)
	// with rational solution m = x+1.
	aji := xRF.Mul(xRF).Add(polynomial.NewRationalConst(big.NewRat(2, 1)).Mul(xRF)) // x^2 + 2x

	sys := &CoupledODESystem{
		A: [][]*polynomial.RationalFunc{
			{zero, one},
			{aji, zero},
		},
		B:        []*polynomial.RationalFunc{zero, zero},
		D:        D,
		FieldVar: "x",
	}

	solutions, err := sys.Solve()
	if err != nil {
		t.Fatalf("Solve failed: %v", err)
	}
	if len(solutions) != 2 {
		t.Fatalf("expected 2 solutions, got %d", len(solutions))
	}

	for i := 0; i < 2; i++ {
		res := D.DerivRationalFunc(solutions[i])
		for j := 0; j < 2; j++ {
			aijEntry := sys.A[i][j]
			if aijEntry == nil || aijEntry.IsZero() {
				continue
			}
			res = res.Add(aijEntry.Mul(solutions[j]))
		}
		res = res.Sub(sys.B[i])
		if !res.IsZero() {
			t.Fatalf("residual not zero at component %d: %v", i, res)
		}
	}
}

func TestCoupledODESystemFullRiccatiSystematicPolynomialSolutionAlgebraicConstant(t *testing.T) {
	D := newSimpleDiffOp()
	D.VarDeriv["a"] = polynomial.NewRationalZero()

	field := polynomial.NewDifferentialField("x")
	aMinPoly := polynomial.NewPolyOverFieldMonomial("a", polynomial.NewRationalOne(), 2).
		Sub(polynomial.NewPolyOverFieldConst(polynomial.NewRationalConst(big.NewRat(2, 1))))
	if err := field.AddAlgebraicExtension(aMinPoly, "a"); err != nil {
		t.Fatalf("failed to add algebraic constant: %v", err)
	}

	zero := polynomial.NewRationalZero()
	one := polynomial.NewRationalOne()

	xPoly := polynomial.NewPolyVar("x")
	aPoly := polynomial.NewPolyVar("a")
	xRF := polynomial.NewRationalFunc(xPoly, polynomial.NewPolyConst(big.NewRat(1, 1)))
	aRF := polynomial.NewRationalFunc(aPoly, polynomial.NewPolyConst(big.NewRat(1, 1)))

	// Choose m = x + a, so Dm = 1 and aji = m^2 - Dm.
	m := xRF.Add(aRF)
	m2 := m.Mul(m)
	aji := m2.Sub(one)

	sys := &CoupledODESystem{
		A: [][]*polynomial.RationalFunc{
			{zero, one},
			{aji, zero},
		},
		B:        []*polynomial.RationalFunc{zero, zero},
		D:        D,
		FieldVar: "x",
		Field:    field,
	}

	solutions, err := sys.Solve()
	if err != nil {
		t.Fatalf("Solve failed: %v", err)
	}
	if len(solutions) != 2 {
		t.Fatalf("expected 2 solutions, got %d", len(solutions))
	}

	for i := 0; i < 2; i++ {
		res := D.DerivRationalFunc(solutions[i])
		for j := 0; j < 2; j++ {
			aijEntry := sys.A[i][j]
			if aijEntry == nil || aijEntry.IsZero() {
				continue
			}
			res = res.Add(aijEntry.Mul(solutions[j]))
		}
		res = res.Sub(sys.B[i])
		if !polynomial.IsZeroInField(res, field) {
			t.Fatalf("residual not zero at component %d: %v", i, res)
		}
	}
}

func TestCoupledODESystemFullRiccatiSystematicPolynomialDegree2Solution(t *testing.T) {
	D := newSimpleDiffOp()
	zero := polynomial.NewRationalZero()
	one := polynomial.NewRationalOne()

	xPoly := polynomial.NewPolyVar("x")
	xRF := polynomial.NewRationalFunc(xPoly, polynomial.NewPolyConst(big.NewRat(1, 1)))

	// Force a degree-2 polynomial multiplier m = x^2 by choosing:
	//   Dm = m^2 - aji
	// and setting aji = m^2 - Dm = x^4 - 2x.
	x2 := xRF.Mul(xRF)
	x4 := x2.Mul(x2)
	twoX := polynomial.NewRationalConst(big.NewRat(2, 1)).Mul(xRF)
	aji := x4.Sub(twoX) // x^4 - 2x

	sys := &CoupledODESystem{
		A: [][]*polynomial.RationalFunc{
			{zero, one},
			{aji, zero},
		},
		B:        []*polynomial.RationalFunc{zero, zero},
		D:        D,
		FieldVar: "x",
	}

	solutions, err := sys.Solve()
	if err != nil {
		t.Fatalf("Solve failed: %v", err)
	}
	if len(solutions) != 2 {
		t.Fatalf("expected 2 solutions, got %d", len(solutions))
	}

	for i := 0; i < 2; i++ {
		res := D.DerivRationalFunc(solutions[i])
		for j := 0; j < 2; j++ {
			aijEntry := sys.A[i][j]
			if aijEntry == nil || aijEntry.IsZero() {
				continue
			}
			res = res.Add(aijEntry.Mul(solutions[j]))
		}
		res = res.Sub(sys.B[i])
		if !res.IsZero() {
			t.Fatalf("residual not zero at component %d: %v", i, res)
		}
	}
}

func TestSolveRiccatiOmegaCase1Restricted_FinitePoleOrder4(t *testing.T) {
	D := newSimpleDiffOp()
	varName := "x"

	onePoly := polynomial.NewPolyConst(big.NewRat(1, 1))

	// r = 1/x^4 + 2/x^3, which corresponds to solution z = exp(1/x),
	// so ω = z'/z = -1/x^2 should satisfy D(ω) + ω^2 = r.
	r1 := polynomial.NewRationalFunc(onePoly, polynomial.NewPolyMVTerm(varName, 4))
	r2 := polynomial.NewRationalFunc(polynomial.NewPolyConst(big.NewRat(2, 1)), polynomial.NewPolyMVTerm(varName, 3))
	r := r1.Add(r2).Simplify()

	omega, ok := solveRiccatiOmegaCase1Restricted(r, D, varName, nil)
	if !ok || omega == nil {
		t.Fatalf("solveRiccatiOmegaCase1Restricted failed (ok=%v, omega=%v)", ok, omega)
	}

	want := polynomial.NewRationalFunc(polynomial.NewPolyConst(big.NewRat(-1, 1)), polynomial.NewPolyMVTerm(varName, 2)).Simplify()
	diff := omega.Sub(want).Simplify()
	if !diff.IsZero() {
		t.Fatalf("omega mismatch: got %v, want %v", omega, want)
	}

	check := D.DerivRationalFunc(omega).Add(omega.Mul(omega)).Sub(r).Simplify()
	if !check.IsZero() {
		t.Fatalf("verification failed: D(omega)+omega^2-r = %v", check)
	}
}

func TestSolveRiccatiOmegaCase2Quadratic_Example7(t *testing.T) {
	D := newSimpleDiffOp()
	varName := "x"

	// Example 7 from the Kovacic outline:
	//   z'' = ((16x - 3)/(16x^2)) z
	//
	// This is Case 2 (dihedral); ω is generally quadratic-algebraic.
	xPoly := polynomial.NewPolyVar(varName)
	sixteen := polynomial.NewPolyConst(big.NewRat(16, 1))
	num := xPoly.Mul(sixteen).Add(polynomial.NewPolyConst(big.NewRat(-3, 1)))
	den := polynomial.NewPolyMVTerm(varName, 2).Mul(sixteen)
	r := polynomial.NewRationalFunc(num, den).Simplify()

	omega, ok := solveRiccatiOmegaCase2Quadratic(r, D, varName, nil)
	if !ok || omega == nil {
		t.Fatalf("solveRiccatiOmegaCase2Quadratic failed (ok=%v, omega=%v)", ok, omega)
	}
	if omega.B == nil || omega.B.IsZero() {
		t.Fatalf("expected quadratic-algebraic omega (non-zero sqrt part), got %v", omega)
	}
	if !verifiesOmegaQuadratic(omega, r, D) {
		t.Fatalf("omega did not verify for case-2 example: %v", omega)
	}
}

func TestCoupledODESystemSolveLiouvillian_Case2RiccatiPivot(t *testing.T) {
	D := newSimpleDiffOp()
	zero := polynomial.NewRationalZero()
	one := polynomial.NewRationalOne()

	// Use Case-2 r from the outline Example 7:
	//   r = (16x - 3)/(16x^2)
	xPoly := polynomial.NewPolyVar("x")
	sixteen := polynomial.NewPolyConst(big.NewRat(16, 1))
	num := xPoly.Mul(sixteen).Add(polynomial.NewPolyConst(big.NewRat(-3, 1)))
	den := polynomial.NewPolyMVTerm("x", 2).Mul(sixteen)
	r := polynomial.NewRationalFunc(num, den).Simplify()

	// A = [[0,1],[r,0]] triggers Riccati elimination for entry (1,0) with:
	//   Dm = m^2 - r
	// which is case-2 for this r (quadratic algebraic m required).
	A := [][]*polynomial.RationalFunc{
		{zero, one},
		{r, zero},
	}

	// Choose B so that a simple rational solution exists:
	// g0 = 0, g1 = x  =>  D(g0)+g1 = x, D(g1)+r*g0 = 1
	B := []*polynomial.RationalFunc{
		polynomial.NewRationalFunc(xPoly, polynomial.NewPolyConst(big.NewRat(1, 1))).Simplify(),
		one,
	}

	sys := &CoupledODESystem{A: A, B: B, D: D, FieldVar: "x"}

	// Regression: Solve() now auto-escalates to Liouvillian and maps back to
	// rational components when the final answer is in the base field.
	gotSolve, err := sys.Solve()
	if err != nil {
		t.Fatalf("expected Solve() auto-escalation success, got error: %v", err)
	}
	if len(gotSolve) != 2 {
		t.Fatalf("expected 2 rational components from Solve(), got %d", len(gotSolve))
	}
	if gotSolve[0] == nil || !gotSolve[0].IsZero() {
		t.Fatalf("unexpected Solve() g0: %v", gotSolve[0])
	}
	wantG1 := polynomial.NewRationalFunc(xPoly, polynomial.NewPolyConst(big.NewRat(1, 1))).Simplify()
	if gotSolve[1] == nil || !gotSolve[1].Sub(wantG1).Simplify().IsZero() {
		t.Fatalf("unexpected Solve() g1: %v", gotSolve[1])
	}

	sol, err := sys.SolveLiouvillian()
	if err != nil {
		t.Fatalf("SolveLiouvillian failed: %v", err)
	}
	if len(sol) != 2 {
		t.Fatalf("expected 2 solutions, got %d", len(sol))
	}

	// Verify it found the rational solution g0=0, g1=x (sqrt part cancels out).
	if sol[0] == nil || !sol[0].B.IsZero() || !sol[0].A.IsZero() {
		t.Fatalf("unexpected g0: %v", sol[0])
	}
	if sol[1] == nil || !sol[1].B.IsZero() || sol[1].A.Sub(wantG1).Simplify().IsZero() == false {
		t.Fatalf("unexpected g1: %v", sol[1])
	}
}

func TestCoupledODESystemSolveLiouvillianTower_TwoIndependentQuadraticAdjunctions(t *testing.T) {
	D := newSimpleDiffOp()
	zero := polynomial.NewRationalZero()
	one := polynomial.NewRationalOne()

	xPoly := polynomial.NewPolyVar("x")
	onePoly := polynomial.NewPolyConst(big.NewRat(1, 1))

	// Block 1 uses the Case-2 example r = (16x - 3)/(16x^2).
	sixteen := polynomial.NewPolyConst(big.NewRat(16, 1))
	r1Num := xPoly.Mul(sixteen).Add(polynomial.NewPolyConst(big.NewRat(-3, 1)))
	r1Den := polynomial.NewPolyMVTerm("x", 2).Mul(sixteen)
	r1 := polynomial.NewRationalFunc(r1Num, r1Den).Simplify()

	// Block 2 uses a shifted variant r = (16(x+1) - 3)/(16(x+1)^2) = (16x + 13)/(16(x+1)^2),
	// which should require a different quadratic adjunction than block 1.
	xPlusOne := xPoly.Add(onePoly)
	r2Num := xPoly.Mul(sixteen).Add(polynomial.NewPolyConst(big.NewRat(13, 1)))
	r2Den := xPlusOne.Mul(xPlusOne).Mul(sixteen)
	r2 := polynomial.NewRationalFunc(r2Num, r2Den).Simplify()

	// A is block diagonal with two independent 2×2 Riccati pivots.
	A := [][]*polynomial.RationalFunc{
		{zero, one, zero, zero},
		{r1, zero, zero, zero},
		{zero, zero, zero, one},
		{zero, zero, r2, zero},
	}
	// Pick a simple rational solution:
	// block1: g0=0, g1=x  => B0=x, B1=1
	// block2: g2=0, g3=x+1 => B2=x+1, B3=1
	B := []*polynomial.RationalFunc{
		polynomial.NewRationalFunc(xPoly, onePoly).Simplify(),
		one,
		polynomial.NewRationalFunc(xPlusOne, onePoly).Simplify(),
		one,
	}

	sys := &CoupledODESystem{A: A, B: B, D: D, FieldVar: "x"}

	// Regression: Solve() escalates and still returns the rational solution.
	gotSolve, err := sys.Solve()
	if err != nil {
		t.Fatalf("expected Solve() auto-escalation success, got error: %v", err)
	}
	if len(gotSolve) != 4 {
		t.Fatalf("expected 4 rational components from Solve(), got %d", len(gotSolve))
	}
	wantG1 := polynomial.NewRationalFunc(xPoly, onePoly).Simplify()
	wantG3 := polynomial.NewRationalFunc(xPlusOne, onePoly).Simplify()
	if gotSolve[0] == nil || !gotSolve[0].IsZero() {
		t.Fatalf("unexpected Solve() g0: %v", gotSolve[0])
	}
	if gotSolve[1] == nil || !gotSolve[1].Sub(wantG1).Simplify().IsZero() {
		t.Fatalf("unexpected Solve() g1: %v", gotSolve[1])
	}
	if gotSolve[2] == nil || !gotSolve[2].IsZero() {
		t.Fatalf("unexpected Solve() g2: %v", gotSolve[2])
	}
	if gotSolve[3] == nil || !gotSolve[3].Sub(wantG3).Simplify().IsZero() {
		t.Fatalf("unexpected Solve() g3: %v", gotSolve[3])
	}

	sol, err := sys.SolveLiouvillianTower()
	if err != nil {
		t.Fatalf("SolveLiouvillianTower failed: %v", err)
	}
	if len(sol) != 4 {
		t.Fatalf("expected 4 solutions, got %d", len(sol))
	}
	if sol[0] == nil || sol[1] == nil || sol[2] == nil || sol[3] == nil {
		t.Fatalf("unexpected nil solution entries")
	}
	// Expect at least two adjunctions in the tower.
	if sol[0].Tower == nil || len(sol[0].Tower.Deltas) < 2 {
		t.Fatalf("expected at least 2 tower deltas, got %d", len(sol[0].Tower.Deltas))
	}

	// All non-constant basis coefficients should be zero (the solution is rational).
	for i := 0; i < 4; i++ {
		for mask := 1; mask < len(sol[i].coeffs); mask++ {
			if sol[i].coeffs[mask] != nil && !sol[i].coeffs[mask].IsZero() {
				t.Fatalf("expected solution[%d] to be rational, but coeff[%d]=%v", i, mask, sol[i].coeffs[mask])
			}
		}
	}

	if !sol[0].coeffs[0].IsZero() {
		t.Fatalf("unexpected g0: %v", sol[0].coeffs[0])
	}
	if sol[1].coeffs[0].Sub(wantG1).Simplify().IsZero() == false {
		t.Fatalf("unexpected g1: %v, want %v", sol[1].coeffs[0], wantG1)
	}
	if !sol[2].coeffs[0].IsZero() {
		t.Fatalf("unexpected g2: %v", sol[2].coeffs[0])
	}
	if sol[3].coeffs[0].Sub(wantG3).Simplify().IsZero() == false {
		t.Fatalf("unexpected g3: %v, want %v", sol[3].coeffs[0], wantG3)
	}
}

func TestCoupledODESystemSolveWithSqrtTowerExpanded(t *testing.T) {
	D := newSimpleDiffOp()
	zero := polynomial.NewRationalZero()

	A := [][]*polynomial.RationalFunc{{zero}}
	B := []*polynomial.RationalFunc{zero}

	tracer := &recordingTracer{}
	sys := &CoupledODESystem{A: A, B: B, D: D, FieldVar: "x", Tracer: tracer}

	tower, err := NewSqrtTower("x", D)
	if err != nil {
		t.Fatalf("NewSqrtTower failed: %v", err)
	}
	delta := polynomial.NewRationalFunc(polynomial.NewPolyVar("x"), polynomial.NewPolyConst(big.NewRat(1, 1)))
	tower, _, err = tower.Adjoin(delta)
	if err != nil {
		t.Fatalf("Adjoin failed: %v", err)
	}

	sol, err := sys.solveWithSqrtTowerExpanded(tower, nil)
	if err != nil {
		t.Fatalf("solveWithSqrtTowerExpanded failed: %v", err)
	}
	if len(sol) != 1 {
		t.Fatalf("expected 1 solution, got %d", len(sol))
	}
	if sol[0] == nil || !sol[0].IsZero() {
		t.Fatalf("expected zero solution, got %v", sol[0])
	}
	if !tracer.hasTitle("Tower Expansion") {
		t.Fatalf("expected Tower Expansion trace step")
	}
}

func TestEliminationMultiplierTowerBaseR(t *testing.T) {
	D := newSimpleDiffOp()
	tower, err := NewSqrtTower("x", D)
	if err != nil {
		t.Fatalf("NewSqrtTower failed: %v", err)
	}

	xPoly := polynomial.NewPolyVar("x")
	onePoly := polynomial.NewPolyConst(big.NewRat(1, 1))
	xRF := polynomial.NewRationalFunc(xPoly, onePoly).Simplify()
	delta := xRF
	tower, _, err = tower.Adjoin(delta)
	if err != nil {
		t.Fatalf("Adjoin failed: %v", err)
	}

	one := polynomial.NewRationalOne()
	zero := polynomial.NewRationalZero()
	quarter := polynomial.NewRationalConst(big.NewRat(1, 4))
	negQuarter := polynomial.NewRationalConst(big.NewRat(-1, 4))

	alpha := NewSqrtTowerElemZero(tower)
	alpha.coeffs[1] = one

	aij := NewSqrtTowerElemFromRF(tower, one)
	aii := alpha.Copy()
	ajj := NewSqrtTowerElemFromRF(tower, zero)

	baseTerm := xRF.Mul(negQuarter)
	alphaCoeff := quarter.Mul(polynomial.NewRationalFunc(onePoly, xPoly).Simplify())
	aji := NewSqrtTowerElemZero(tower)
	aji.coeffs[0] = baseTerm
	aji.coeffs[1] = alphaCoeff

	A := [][]*SqrtTowerElem{
		{aii, aij},
		{aji, ajj},
	}

	m, err := eliminationMultiplierT(A, 0, 1, tower, nil)
	if err != nil {
		t.Fatalf("eliminationMultiplierT failed: %v", err)
	}
	if m == nil {
		t.Fatalf("expected non-nil multiplier")
	}

	want := NewSqrtTowerElemZero(tower)
	want.coeffs[1] = polynomial.NewRationalConst(big.NewRat(-1, 2))

	diff, err := m.Sub(want)
	if err != nil {
		t.Fatalf("m.Sub failed: %v", err)
	}
	if !diff.IsZero() {
		t.Fatalf("unexpected multiplier: got %v, want %v", m, want)
	}
}

func TestEliminationMultiplierTowerRInTower(t *testing.T) {
	D := newSimpleDiffOp()
	tower, err := NewSqrtTower("x", D)
	if err != nil {
		t.Fatalf("NewSqrtTower failed: %v", err)
	}

	xPoly := polynomial.NewPolyVar("x")
	onePoly := polynomial.NewPolyConst(big.NewRat(1, 1))
	xRF := polynomial.NewRationalFunc(xPoly, onePoly).Simplify()
	tower, _, err = tower.Adjoin(xRF)
	if err != nil {
		t.Fatalf("Adjoin failed: %v", err)
	}

	one := polynomial.NewRationalOne()
	zero := polynomial.NewRationalZero()
	half := polynomial.NewRationalConst(big.NewRat(1, 2))
	invX := polynomial.NewRationalFunc(onePoly, xPoly).Simplify()

	alpha := NewSqrtTowerElemZero(tower)
	alpha.coeffs[1] = one

	aij := NewSqrtTowerElemFromRF(tower, one)
	aii := NewSqrtTowerElemFromRF(tower, zero)
	ajj := NewSqrtTowerElemFromRF(tower, zero)

	aji := NewSqrtTowerElemZero(tower)
	aji.coeffs[0] = xRF
	aji.coeffs[1] = half.Mul(invX).Neg().Simplify()

	A := [][]*SqrtTowerElem{
		{aii, aij},
		{aji, ajj},
	}

	m, err := eliminationMultiplierT(A, 0, 1, tower, nil)
	if err != nil {
		t.Fatalf("eliminationMultiplierT failed: %v", err)
	}
	if m == nil {
		t.Fatalf("expected non-nil multiplier")
	}

	want := NewSqrtTowerElemZero(tower)
	want.coeffs[1] = one

	diff, err := m.Sub(want)
	if err != nil {
		t.Fatalf("m.Sub failed: %v", err)
	}
	if !diff.IsZero() {
		t.Fatalf("unexpected multiplier: got %v, want %v", m, want)
	}
}

func TestEliminationMultiplierTowerHeuristicAjiOverAij(t *testing.T) {
	D := newSimpleDiffOp()
	tower, err := NewSqrtTower("x", D)
	if err != nil {
		t.Fatalf("NewSqrtTower failed: %v", err)
	}

	xPoly := polynomial.NewPolyVar("x")
	onePoly := polynomial.NewPolyConst(big.NewRat(1, 1))
	xRF := polynomial.NewRationalFunc(xPoly, onePoly).Simplify()
	tower, _, err = tower.Adjoin(xRF)
	if err != nil {
		t.Fatalf("Adjoin failed: %v", err)
	}

	one := polynomial.NewRationalOne()
	alpha := NewSqrtTowerElemZero(tower)
	alpha.coeffs[1] = one

	oneT := NewSqrtTowerElemFromRF(tower, one)
	m := alpha.Copy()

	mMinusOne, err := m.Sub(oneT)
	if err != nil {
		t.Fatalf("m.Sub failed: %v", err)
	}
	denom, err := m.Mul(mMinusOne)
	if err != nil {
		t.Fatalf("m.Mul failed: %v", err)
	}
	dm, err := m.Deriv()
	if err != nil {
		t.Fatalf("m.Deriv failed: %v", err)
	}
	aij, err := dm.Div(denom)
	if err != nil {
		t.Fatalf("dm.Div failed: %v", err)
	}
	aji, err := aij.Mul(m)
	if err != nil {
		t.Fatalf("aij.Mul failed: %v", err)
	}

	zeroT := NewSqrtTowerElemZero(tower)
	A := [][]*SqrtTowerElem{
		{zeroT, aij},
		{aji, zeroT},
	}

	got, err := eliminationMultiplierT(A, 0, 1, tower, nil)
	if err != nil {
		t.Fatalf("eliminationMultiplierT failed: %v", err)
	}
	if got == nil {
		t.Fatalf("expected non-nil multiplier")
	}

	diff, err := got.Sub(m)
	if err != nil {
		t.Fatalf("got.Sub failed: %v", err)
	}
	if !diff.IsZero() {
		t.Fatalf("unexpected multiplier: got %v, want %v", got, m)
	}
}

func TestSolveRiccatiOmegaTowerRecursive_PureTopComponent(t *testing.T) {
	D := newSimpleDiffOp()
	tower, err := NewSqrtTower("x", D)
	if err != nil {
		t.Fatalf("NewSqrtTower failed: %v", err)
	}

	xPoly := polynomial.NewPolyVar("x")
	onePoly := polynomial.NewPolyConst(big.NewRat(1, 1))
	xRF := polynomial.NewRationalFunc(xPoly, onePoly).Simplify()

	tower, _, err = tower.Adjoin(xRF)
	if err != nil {
		t.Fatalf("Adjoin delta1 failed: %v", err)
	}

	xPlusOne := xPoly.Add(onePoly)
	xPlusOneRF := polynomial.NewRationalFunc(xPlusOne, onePoly).Simplify()
	tower, _, err = tower.Adjoin(xPlusOneRF)
	if err != nil {
		t.Fatalf("Adjoin delta2 failed: %v", err)
	}

	subTower, err := tower.Prefix(1)
	if err != nil {
		t.Fatalf("Prefix failed: %v", err)
	}

	v := NewSqrtTowerElemZero(subTower)
	v.coeffs[1] = polynomial.NewRationalOne()

	lambda := tower.Lambdas[1]
	delta := tower.Deltas[1]
	if lambda == nil || delta == nil {
		t.Fatalf("missing tower lambda/delta")
	}

	vPrime, err := v.Deriv()
	if err != nil {
		t.Fatalf("v.Deriv failed: %v", err)
	}
	lambdaV, err := lambda.Mul(v)
	if err != nil {
		t.Fatalf("lambda.Mul failed: %v", err)
	}
	r1, err := vPrime.Add(lambdaV)
	if err != nil {
		t.Fatalf("r1.Add failed: %v", err)
	}

	v2, err := v.Mul(v)
	if err != nil {
		t.Fatalf("v.Mul failed: %v", err)
	}
	r0, err := v2.Mul(delta)
	if err != nil {
		t.Fatalf("v2.Mul(delta) failed: %v", err)
	}

	r0Full := embedPrefixElem(r0, tower)
	r1Full := embedPrefixElem(r1, tower)

	alpha2 := NewSqrtTowerElemZero(tower)
	alpha2.coeffs[1<<1] = polynomial.NewRationalOne()

	r1Alpha2, err := r1Full.Mul(alpha2)
	if err != nil {
		t.Fatalf("r1Full.Mul failed: %v", err)
	}
	rFull, err := r0Full.Add(r1Alpha2)
	if err != nil {
		t.Fatalf("r0Full.Add failed: %v", err)
	}

	omega, ok, err := solveRiccatiOmegaTowerRecursive(rFull, tower)
	if err != nil {
		t.Fatalf("solveRiccatiOmegaTowerRecursive failed: %v", err)
	}
	if !ok || omega == nil {
		t.Fatalf("expected recursive solver to succeed")
	}

	vFull := embedPrefixElem(v, tower)
	want, err := vFull.Mul(alpha2)
	if err != nil {
		t.Fatalf("vFull.Mul failed: %v", err)
	}

	diff, err := omega.Sub(want)
	if err != nil {
		t.Fatalf("omega.Sub failed: %v", err)
	}
	if !diff.IsZero() {
		t.Fatalf("unexpected omega: got %v, want %v", omega, want)
	}

	okVerify, err := verifyRiccatiOmegaTowerSolution(omega, rFull)
	if err != nil {
		t.Fatalf("verifyRiccatiOmegaTowerSolution failed: %v", err)
	}
	if !okVerify {
		t.Fatalf("omega does not satisfy Riccati equation")
	}
}

func TestSolveRiccatiOmegaTowerRecursive_ProportionalR1(t *testing.T) {
	D := newSimpleDiffOp()
	tower, err := NewSqrtTower("x", D)
	if err != nil {
		t.Fatalf("NewSqrtTower failed: %v", err)
	}

	delta := polynomial.NewRationalConst(big.NewRat(2, 1))
	tower, _, err = tower.Adjoin(delta)
	if err != nil {
		t.Fatalf("Adjoin delta failed: %v", err)
	}

	subTower, err := tower.Prefix(0)
	if err != nil {
		t.Fatalf("Prefix failed: %v", err)
	}

	xPoly := polynomial.NewPolyVar("x")
	onePoly := polynomial.NewPolyConst(big.NewRat(1, 1))
	xRF := polynomial.NewRationalFunc(xPoly, onePoly).Simplify()

	vRF := xRF
	vPrime := D.DerivRationalFunc(vRF)
	if vPrime == nil {
		t.Fatalf("vPrime is nil")
	}
	s := vPrime.Div(vRF)
	cRF := polynomial.NewRationalConst(big.NewRat(1, 1))
	half := polynomial.NewRationalConst(big.NewRat(1, 2))
	uRF := cRF.Sub(s).Mul(half).Simplify()

	uElem := NewSqrtTowerElemFromRF(subTower, uRF)
	vElem := NewSqrtTowerElemFromRF(subTower, vRF)
	w := mergeTowerElemTop(uElem, vElem, tower, 0)

	wPrime, err := w.Deriv()
	if err != nil {
		t.Fatalf("w.Deriv failed: %v", err)
	}
	w2, err := w.Mul(w)
	if err != nil {
		t.Fatalf("w.Mul failed: %v", err)
	}
	rFull, err := wPrime.Add(w2)
	if err != nil {
		t.Fatalf("wPrime.Add failed: %v", err)
	}

	omega, ok, err := solveRiccatiOmegaTowerRecursive(rFull, tower)
	if err != nil {
		t.Fatalf("solveRiccatiOmegaTowerRecursive failed: %v", err)
	}
	if !ok || omega == nil {
		t.Fatalf("expected proportional solver to succeed")
	}

	diff, err := omega.Sub(w)
	if err != nil {
		t.Fatalf("omega.Sub failed: %v", err)
	}
	if !diff.IsZero() {
		t.Fatalf("unexpected omega: got %v, want %v", omega, w)
	}
}

func TestSolveRiccatiOmegaTowerRecursive_ProportionalR1SubTower(t *testing.T) {
	D := newSimpleDiffOp()
	tower, err := NewSqrtTower("x", D)
	if err != nil {
		t.Fatalf("NewSqrtTower failed: %v", err)
	}

	xPoly := polynomial.NewPolyVar("x")
	onePoly := polynomial.NewPolyConst(big.NewRat(1, 1))
	x2Poly := xPoly.Mul(xPoly)

	delta1 := polynomial.NewRationalFunc(x2Poly.Add(onePoly), onePoly).Simplify()
	tower, _, err = tower.Adjoin(delta1)
	if err != nil {
		t.Fatalf("Adjoin delta1 failed: %v", err)
	}

	fourPoly := polynomial.NewPolyConst(big.NewRat(4, 1))
	delta2 := polynomial.NewRationalFunc(x2Poly.Add(fourPoly), onePoly).Simplify()
	tower, _, err = tower.Adjoin(delta2)
	if err != nil {
		t.Fatalf("Adjoin delta2 failed: %v", err)
	}

	subTower, err := tower.Prefix(1)
	if err != nil {
		t.Fatalf("Prefix failed: %v", err)
	}

	v := NewSqrtTowerElemZero(subTower)
	v.coeffs[0] = polynomial.NewRationalFunc(xPoly, onePoly).Simplify()
	v.coeffs[1] = polynomial.NewRationalOne()
	v = v.Simplify()

	r1 := v
	lambda := tower.Lambdas[1]
	if lambda == nil {
		t.Fatalf("missing lambda for top generator")
	}

	r1Prime, err := r1.Deriv()
	if err != nil {
		t.Fatalf("r1.Deriv failed: %v", err)
	}
	s, err := r1Prime.Div(r1)
	if err != nil {
		t.Fatalf("r1Prime.Div failed: %v", err)
	}
	s, err = s.Add(lambda)
	if err != nil {
		t.Fatalf("s.Add failed: %v", err)
	}

	half := polynomial.NewRationalConst(big.NewRat(1, 2))
	one := NewSqrtTowerElemFromRF(subTower, polynomial.NewRationalOne())
	cMinusS, err := one.Sub(s)
	if err != nil {
		t.Fatalf("one.Sub failed: %v", err)
	}
	u := scaleTowerElem(cMinusS, half)

	omega := mergeTowerElemTop(u, v, tower, 1)
	omegaPrime, err := omega.Deriv()
	if err != nil {
		t.Fatalf("omega.Deriv failed: %v", err)
	}
	omegaSq, err := omega.Mul(omega)
	if err != nil {
		t.Fatalf("omega.Mul failed: %v", err)
	}
	rFull, err := omegaPrime.Add(omegaSq)
	if err != nil {
		t.Fatalf("omegaPrime.Add failed: %v", err)
	}

	got, ok, err := solveRiccatiOmegaTowerRecursive(rFull, tower)
	if err != nil {
		t.Fatalf("solveRiccatiOmegaTowerRecursive failed: %v", err)
	}
	if !ok || got == nil {
		t.Fatalf("expected proportional solver to succeed for sub-tower coefficients")
	}

	diff, err := got.Sub(omega)
	if err != nil {
		t.Fatalf("got.Sub failed: %v", err)
	}
	if !diff.IsZero() {
		t.Fatalf("unexpected omega: got %v, want %v", got, omega)
	}
}

func TestEliminationMultiplier_RiccatiMissingDerivationReturnsStructuredError(t *testing.T) {
	zero := polynomial.NewRationalZero()
	one := polynomial.NewRationalOne()
	two := polynomial.NewRationalConst(big.NewRat(2, 1))

	// Riccati equation for elimination multiplier:
	// Dm = m^2 - 2 (no rational constant solution).
	A := [][]*polynomial.RationalFunc{
		{zero, one},
		{two, zero},
	}

	m, err := eliminationMultiplier(A, 0, 1, nil, nil, "x")
	if err == nil {
		t.Fatalf("expected structured error when derivation is missing")
	}
	if m != nil {
		t.Fatalf("expected nil multiplier on error")
	}

	var extErr *GeneralExtensionRequiredError
	if !errors.As(err, &extErr) {
		t.Fatalf("expected GeneralExtensionRequiredError, got %T: %v", err, err)
	}
	if extErr.Type != ExtGeneral {
		t.Fatalf("expected ExtGeneral, got %v", extErr.Type)
	}
	if extErr.Row != 1 || extErr.Col != 0 {
		t.Fatalf("unexpected location (%d,%d), expected (1,0)", extErr.Row, extErr.Col)
	}
	if !strings.Contains(extErr.Reason, "requires derivation") || !strings.Contains(extErr.Reason, "Dm =") {
		t.Fatalf("unexpected reason: %q", extErr.Reason)
	}
}

func TestEliminationMultiplier_RiccatiExhaustionReturnsStructuredError(t *testing.T) {
	D := newSimpleDiffOp()
	field := polynomial.NewDifferentialField("x")
	field.DerivOp.VarDeriv["x"] = polynomial.NewRationalOne()

	zero := polynomial.NewRationalZero()
	one := polynomial.NewRationalOne()
	xPoly := polynomial.NewPolyVar("x")
	xRF := polynomial.NewRationalFunc(xPoly, polynomial.NewPolyConst(big.NewRat(1, 1)))

	// Riccati equation for elimination multiplier:
	// Dm = m^2 + x (Airy-type, no rational/quadratic witness in this restricted solver).
	A := [][]*polynomial.RationalFunc{
		{zero, one},
		{xRF.Neg(), zero},
	}

	m, err := eliminationMultiplier(A, 0, 1, D, field, "x")
	if err == nil {
		t.Fatalf("expected structured extension-required error")
	}
	if m != nil {
		t.Fatalf("expected nil multiplier on error")
	}

	var quadErr *QuadraticExtensionRequiredError
	if errors.As(err, &quadErr) {
		t.Fatalf("unexpected quadratic witness error for this regression: %v", quadErr)
	}

	var extErr *GeneralExtensionRequiredError
	if !errors.As(err, &extErr) {
		t.Fatalf("expected GeneralExtensionRequiredError, got %T: %v", err, err)
	}
	if extErr.Type != ExtGeneral {
		t.Fatalf("expected ExtGeneral, got %v", extErr.Type)
	}
	if extErr.Row != 1 || extErr.Col != 0 {
		t.Fatalf("unexpected location (%d,%d), expected (1,0)", extErr.Row, extErr.Col)
	}
	if !strings.Contains(extErr.Reason, "exhausted rational + heuristic + quadratic-witness strategies") {
		t.Fatalf("unexpected reason: %q", extErr.Reason)
	}
}

type recordingTracer struct {
	steps   []traceStep
	varName string
}

type traceStep struct {
	title       string
	description string
	formula     string
}

func (t *recordingTracer) AddStep(title, description, formula string) {
	t.steps = append(t.steps, traceStep{title: title, description: description, formula: formula})
}

func (t *recordingTracer) PushSection(title string) {}

func (t *recordingTracer) PopSection() {}

func (t *recordingTracer) SetIntegrationVar(v string) {
	t.varName = v
}

func (t *recordingTracer) GetIntegrationVar() string {
	if t.varName == "" {
		return "x"
	}
	return t.varName
}

func (t *recordingTracer) Progress(message string) {}

func (t *recordingTracer) hasTitle(title string) bool {
	for _, s := range t.steps {
		if s.title == title {
			return true
		}
	}
	return false
}
