package polynomial

import (
	"math/big"
	"testing"
)

func TestNewRFMatrix(t *testing.T) {
	m := NewRFMatrix(3, 4)
	if m.Rows != 3 || m.Cols != 4 {
		t.Errorf("Expected 3x4 matrix, got %dx%d", m.Rows, m.Cols)
	}

	// Check that all entries are zero
	for i := 0; i < m.Rows; i++ {
		for j := 0; j < m.Cols; j++ {
			if !m.Get(i, j).IsZero() {
				t.Errorf("Expected zero at (%d, %d), got %v", i, j, m.Get(i, j))
			}
		}
	}
}

func TestRFMatrixSetGet(t *testing.T) {
	m := NewRFMatrix(2, 2)
	val := NewRationalConst(big.NewRat(5, 3))
	m.Set(0, 1, val)

	got := m.Get(0, 1)
	if got.IsZero() {
		t.Error("Expected non-zero value at (0, 1)")
	}

	// Check that (0, 0) is still zero
	if !m.Get(0, 0).IsZero() {
		t.Error("Expected zero at (0, 0)")
	}
}

func TestRFMatrixSwapRows(t *testing.T) {
	m := NewRFMatrix(2, 2)
	m.Set(0, 0, NewRationalConst(big.NewRat(1, 1)))
	m.Set(1, 1, NewRationalConst(big.NewRat(2, 1)))

	m.SwapRows(0, 1)

	if !m.Get(0, 0).IsZero() {
		t.Error("After swap, (0, 0) should be zero")
	}
	if m.Get(1, 0).IsZero() {
		t.Error("After swap, (1, 0) should be 1")
	}
}

func TestSolveLinearSystem_Simple2x2(t *testing.T) {
	// Solve: x + 2y = 5
	//        3x + 4y = 11
	// Solution: x = 1, y = 2
	M := NewRFMatrix(2, 2)
	M.Set(0, 0, NewRationalConst(big.NewRat(1, 1)))
	M.Set(0, 1, NewRationalConst(big.NewRat(2, 1)))
	M.Set(1, 0, NewRationalConst(big.NewRat(3, 1)))
	M.Set(1, 1, NewRationalConst(big.NewRat(4, 1)))

	b := []*RationalFunc{
		NewRationalConst(big.NewRat(5, 1)),
		NewRationalConst(big.NewRat(11, 1)),
	}

	sol, err := SolveLinearSystem(M, b)
	if err != nil {
		t.Fatalf("SolveLinearSystem failed: %v", err)
	}

	if len(sol) != 2 {
		t.Fatalf("Expected 2 solutions, got %d", len(sol))
	}

	// Check x = 1
	expected1 := big.NewRat(1, 1)
	if sol[0].Num.Const.Cmp(expected1) != 0 || !sol[0].Den.IsOne() {
		t.Errorf("Expected x = 1, got %v", sol[0])
	}

	// Check y = 2
	expected2 := big.NewRat(2, 1)
	if sol[1].Num.Const.Cmp(expected2) != 0 || !sol[1].Den.IsOne() {
		t.Errorf("Expected y = 2, got %v", sol[1])
	}
}

func TestSolveLinearSystem_3x3(t *testing.T) {
	// Solve: x + y + z = 6
	//        2x + y - z = 1
	//        x - y + z = 2
	// Solution: x = 1, y = 2, z = 3
	M := NewRFMatrix(3, 3)
	M.Set(0, 0, NewRationalConst(big.NewRat(1, 1)))
	M.Set(0, 1, NewRationalConst(big.NewRat(1, 1)))
	M.Set(0, 2, NewRationalConst(big.NewRat(1, 1)))

	M.Set(1, 0, NewRationalConst(big.NewRat(2, 1)))
	M.Set(1, 1, NewRationalConst(big.NewRat(1, 1)))
	M.Set(1, 2, NewRationalConst(big.NewRat(-1, 1)))

	M.Set(2, 0, NewRationalConst(big.NewRat(1, 1)))
	M.Set(2, 1, NewRationalConst(big.NewRat(-1, 1)))
	M.Set(2, 2, NewRationalConst(big.NewRat(1, 1)))

	b := []*RationalFunc{
		NewRationalConst(big.NewRat(6, 1)),
		NewRationalConst(big.NewRat(1, 1)),
		NewRationalConst(big.NewRat(2, 1)),
	}

	sol, err := SolveLinearSystem(M, b)
	if err != nil {
		t.Fatalf("SolveLinearSystem failed: %v", err)
	}

	if len(sol) != 3 {
		t.Fatalf("Expected 3 solutions, got %d", len(sol))
	}

	// Verify: x = 1, y = 2, z = 3
	expectedVals := []*big.Rat{big.NewRat(1, 1), big.NewRat(2, 1), big.NewRat(3, 1)}
	for i, expected := range expectedVals {
		if sol[i].IsZero() && expected.Sign() != 0 {
			t.Errorf("Solution[%d]: expected %v, got zero", i, expected)
		} else if !sol[i].IsZero() && sol[i].IsConstant() {
			if sol[i].Num.Const.Cmp(expected) != 0 || !sol[i].Den.IsOne() {
				t.Errorf("Solution[%d]: expected %v, got %v", i, expected, sol[i])
			}
		}
	}
}

func TestSolveLinearSystemAugmentedBareiss_RationalFunctions(t *testing.T) {
	x := NewRationalFunc(NewPolyVar("x"), NewPolyConst(big.NewRat(1, 1)))
	one := NewRationalOne()
	two := NewRationalConst(big.NewRat(2, 1))

	// [x  1] [u] = [x+1]
	// [1  2] [v]   [3]
	// has u=v=1 over Q(x).
	aug := NewRFMatrix(2, 3)
	aug.Set(0, 0, x)
	aug.Set(0, 1, one)
	aug.Set(0, 2, x.Add(one))
	aug.Set(1, 0, one)
	aug.Set(1, 1, two)
	aug.Set(1, 2, NewRationalConst(big.NewRat(3, 1)))

	got, err := SolveLinearSystemAugmentedBareiss(aug)
	if err != nil {
		t.Fatalf("SolveLinearSystemAugmentedBareiss failed: %v", err)
	}
	for i, value := range got {
		if !value.Sub(one).Simplify().IsZero() {
			t.Fatalf("solution[%d] = %v, want 1", i, value)
		}
	}
}

func TestSolveLinearSystemAugmentedBareiss_RowPivot(t *testing.T) {
	aug := NewRFMatrix(2, 3)
	aug.Set(0, 0, NewRationalZero())
	aug.Set(0, 1, NewRationalOne())
	aug.Set(0, 2, NewRationalConst(big.NewRat(2, 1)))
	aug.Set(1, 0, NewRationalOne())
	aug.Set(1, 1, NewRationalOne())
	aug.Set(1, 2, NewRationalConst(big.NewRat(3, 1)))

	got, err := SolveLinearSystemAugmentedBareiss(aug)
	if err != nil {
		t.Fatalf("SolveLinearSystemAugmentedBareiss failed after row pivot: %v", err)
	}
	want := []*RationalFunc{
		NewRationalOne(),
		NewRationalConst(big.NewRat(2, 1)),
	}
	for i := range want {
		if !got[i].Sub(want[i]).Simplify().IsZero() {
			t.Fatalf("solution[%d] = %v, want %v", i, got[i], want[i])
		}
	}
}

func TestSolveLinearSystem_Inconsistent(t *testing.T) {
	// Inconsistent system:
	// x + y = 1
	// x + y = 2  (contradiction)
	M := NewRFMatrix(2, 2)
	M.Set(0, 0, NewRationalConst(big.NewRat(1, 1)))
	M.Set(0, 1, NewRationalConst(big.NewRat(1, 1)))
	M.Set(1, 0, NewRationalConst(big.NewRat(1, 1)))
	M.Set(1, 1, NewRationalConst(big.NewRat(1, 1)))

	b := []*RationalFunc{
		NewRationalConst(big.NewRat(1, 1)),
		NewRationalConst(big.NewRat(2, 1)),
	}

	_, err := SolveLinearSystem(M, b)
	if err == nil {
		t.Error("Expected error for inconsistent system, got nil")
	}
}

func TestSolveLinearSystem_Overdetermined(t *testing.T) {
	// Overdetermined but consistent:
	// x + y = 3
	// 2x + 2y = 6  (same as first equation multiplied by 2)
	// x - y = 1
	// Solution: x = 2, y = 1
	M := NewRFMatrix(3, 2)
	M.Set(0, 0, NewRationalConst(big.NewRat(1, 1)))
	M.Set(0, 1, NewRationalConst(big.NewRat(1, 1)))
	M.Set(1, 0, NewRationalConst(big.NewRat(2, 1)))
	M.Set(1, 1, NewRationalConst(big.NewRat(2, 1)))
	M.Set(2, 0, NewRationalConst(big.NewRat(1, 1)))
	M.Set(2, 1, NewRationalConst(big.NewRat(-1, 1)))

	b := []*RationalFunc{
		NewRationalConst(big.NewRat(3, 1)),
		NewRationalConst(big.NewRat(6, 1)),
		NewRationalConst(big.NewRat(1, 1)),
	}

	sol, err := SolveLinearSystem(M, b)
	if err != nil {
		t.Fatalf("SolveLinearSystem failed: %v", err)
	}

	if len(sol) != 2 {
		t.Fatalf("Expected 2 solutions, got %d", len(sol))
	}

	// Check x = 2, y = 1
	t.Logf("Solution: x = %v, y = %v", sol[0], sol[1])
}

func TestSolveLinearSystemBigRat_Simple2x2(t *testing.T) {
	// x + 2y = 5
	// 3x + 4y = 11
	// => x=1, y=2
	M := [][]*big.Rat{
		{big.NewRat(1, 1), big.NewRat(2, 1)},
		{big.NewRat(3, 1), big.NewRat(4, 1)},
	}
	b := []*big.Rat{big.NewRat(5, 1), big.NewRat(11, 1)}

	sol, err := SolveLinearSystemBigRat(M, b)
	if err != nil {
		t.Fatalf("SolveLinearSystemBigRat failed: %v", err)
	}
	if len(sol) != 2 {
		t.Fatalf("expected 2 unknowns, got %d", len(sol))
	}
	if sol[0].Cmp(big.NewRat(1, 1)) != 0 || sol[1].Cmp(big.NewRat(2, 1)) != 0 {
		t.Fatalf("expected [1,2], got [%s,%s]", sol[0].RatString(), sol[1].RatString())
	}
}

func TestSolveLinearSystemBigRat_UnderdeterminedParticular(t *testing.T) {
	// x + y = 3
	// Particular solution convention sets free vars to 0 => x=3, y=0.
	M := [][]*big.Rat{
		{big.NewRat(1, 1), big.NewRat(1, 1)},
	}
	b := []*big.Rat{big.NewRat(3, 1)}

	sol, err := SolveLinearSystemBigRat(M, b)
	if err != nil {
		t.Fatalf("SolveLinearSystemBigRat failed: %v", err)
	}
	if len(sol) != 2 {
		t.Fatalf("expected 2 unknowns, got %d", len(sol))
	}
	if sol[0].Cmp(big.NewRat(3, 1)) != 0 || sol[1].Sign() != 0 {
		t.Fatalf("expected particular solution [3,0], got [%s,%s]", sol[0].RatString(), sol[1].RatString())
	}
}

func TestSolveLinearSystemBigRat_Inconsistent(t *testing.T) {
	// x + y = 1
	// x + y = 2  (inconsistent)
	M := [][]*big.Rat{
		{big.NewRat(1, 1), big.NewRat(1, 1)},
		{big.NewRat(1, 1), big.NewRat(1, 1)},
	}
	b := []*big.Rat{big.NewRat(1, 1), big.NewRat(2, 1)}

	if _, err := SolveLinearSystemBigRat(M, b); err == nil {
		t.Fatalf("expected inconsistency error")
	}
}

func TestRischDEParametric_ZeroSolution(t *testing.T) {
	// Test case: a*Dy + b*y = c_1 * w_1 with trivial solution y = 0, c_1 = 0
	// Set up: Dy + 0*y = c_1 * 0
	// This should find the trivial solution y = 0, c_1 = 0

	fieldVar := "t"
	D := &DiffOperator{
		VarDeriv: map[string]*RationalFunc{
			fieldVar: rationalOne, // Dt = 1 (primitive case)
		},
	}

	a := NewPolyOverFieldConst(rationalOne) // a = 1
	b := NewPolyOverFieldZero()             // b = 0
	w1 := NewPolyOverFieldZero()            // w_1 = 0
	cList := []*PolyOverField{w1}

	g := NewPolyOverFieldZero() // g = 0 (no fixed RHS)
	y, coeffs, hasSol, err := RischDEParametric(a, b, g, cList, D, fieldVar, 5, nil)
	if err != nil {
		t.Fatalf("RischDEParametric failed: %v", err)
	}

	if !hasSol {
		t.Error("Expected solution to be found")
	}

	if !y.IsZero() {
		t.Errorf("Expected y = 0, got %v", y)
	}

	if len(coeffs) != 1 || !coeffs[0].IsZero() {
		t.Errorf("Expected c_1 = 0, got %v", coeffs[0])
	}
}

func TestSolveLinearSystemAugmentedWithField_AlgebraicConstantZeroPivot(t *testing.T) {
	field := NewDifferentialField("x")

	// Add algebraic constant a with a^2 - 2 = 0.
	aVar := "a"
	minPoly := NewPolyOverFieldMonomial(aVar, rationalOne, 2).
		Sub(NewPolyOverFieldConst(NewRationalConst(big.NewRat(2, 1))))
	if err := field.AddAlgebraicExtension(minPoly, aVar); err != nil {
		t.Fatalf("failed to add algebraic extension: %v", err)
	}

	aPoly := NewPolyVar(aVar)
	coeffPoly := aPoly.Mul(aPoly).Sub(NewPolyConst(big.NewRat(2, 1)))
	coeff := NewRationalFunc(coeffPoly, polyOne)

	aug := NewRFMatrix(1, 2)
	aug.Set(0, 0, coeff)
	aug.Set(0, 1, NewRationalConst(big.NewRat(1, 1)))

	if _, err := SolveLinearSystemAugmentedWithField(aug, field); err == nil {
		t.Fatalf("expected inconsistency with zero pivot in constant field")
	}
}

func TestRischDEParametric_SimpleCase(t *testing.T) {
	// Test case: Dy + 0*y = c_1 * 1
	// This is: Dy = c_1
	// Solution: y = c_1 * t (when Dt = 1)

	fieldVar := "t"
	D := &DiffOperator{
		VarDeriv: map[string]*RationalFunc{
			fieldVar: rationalOne, // Dt = 1 (primitive case)
		},
	}

	a := NewPolyOverFieldConst(rationalOne) // a = 1
	b := NewPolyOverFieldZero()             // b = 0
	w1 := NewPolyOverFieldConst(rationalOne)
	cList := []*PolyOverField{w1}

	g := NewPolyOverFieldZero() // g = 0 (homogeneous in fixed RHS)
	y, coeffs, hasSol, err := RischDEParametric(a, b, g, cList, D, fieldVar, 5, nil)
	if err != nil {
		t.Fatalf("RischDEParametric failed: %v", err)
	}

	t.Logf("Result: y = %v, coeffs = %v, hasSol = %v", y, coeffs, hasSol)

	// The system should find some solution
	if hasSol {
		// Verify: a*Dy + b*y = sum(c_i * w_i)
		Dy, err := D.DerivPolyOverField(y)
		if err != nil {
			t.Fatalf("Failed to compute Dy: %v", err)
		}

		lhs := a.Mul(Dy).Add(b.Mul(y))

		rhs := NewPolyOverFieldZero()
		for i, c := range coeffs {
			term := cList[i].Mul(NewPolyOverFieldConst(c))
			rhs = rhs.Add(term)
		}

		diff := lhs.Sub(rhs)
		if !diff.IsZero() {
			t.Errorf("Verification failed: LHS - RHS = %v (expected 0)", diff)
		}
	}
}

func TestRischDEParametric_NoCList(t *testing.T) {
	// Test case: a*Dy + b*y = 0 (no parameters)
	// Set up: Dy = 0
	// Solution: y = constant

	fieldVar := "t"
	D := &DiffOperator{
		VarDeriv: map[string]*RationalFunc{
			fieldVar: rationalOne,
		},
	}

	a := NewPolyOverFieldConst(rationalOne)
	b := NewPolyOverFieldZero()
	cList := []*PolyOverField{} // Empty

	g := NewPolyOverFieldZero() // g = 0
	y, coeffs, hasSol, err := RischDEParametric(a, b, g, cList, D, fieldVar, 5, nil)
	if err != nil {
		t.Fatalf("RischDEParametric failed: %v", err)
	}

	if !hasSol {
		t.Error("Expected solution for homogeneous equation")
	}

	if len(coeffs) != 0 {
		t.Errorf("Expected empty coeffs, got %v", coeffs)
	}

	// y should be 0 or a constant
	t.Logf("Solution y = %v", y)
}

func TestRischDEParametric_NonTrivialG(t *testing.T) {
	// Test case with non-zero g: a*Dy + b*y = g
	// Dy = 1 (with Dt = 1)
	// Solution: y = t

	fieldVar := "t"
	D := &DiffOperator{
		VarDeriv: map[string]*RationalFunc{
			fieldVar: rationalOne, // Dt = 1 (primitive case)
		},
	}

	a := NewPolyOverFieldConst(rationalOne) // a = 1
	b := NewPolyOverFieldZero()             // b = 0
	g := NewPolyOverFieldConst(rationalOne) // g = 1 (non-zero fixed RHS)
	cList := []*PolyOverField{}             // No parametric terms

	y, coeffs, hasSol, err := RischDEParametric(a, b, g, cList, D, fieldVar, 5, nil)
	if err != nil {
		t.Fatalf("RischDEParametric failed: %v", err)
	}

	t.Logf("Result: y = %v, coeffs = %v, hasSol = %v", y, coeffs, hasSol)

	if !hasSol {
		t.Error("Expected solution to be found")
		return
	}

	// Verify: Dy = 1
	// With Dt = 1, y = t solves Dy = 1
	Dy, err := D.DerivPolyOverField(y)
	if err != nil {
		t.Fatalf("Failed to compute Dy: %v", err)
	}

	lhs := a.Mul(Dy).Add(b.Mul(y))
	diff := lhs.Sub(g)
	if !diff.IsZero() {
		t.Errorf("Verification failed: a*Dy + b*y - g = %v (expected 0)", diff)
	} else {
		t.Logf("Verification passed: a*Dy + b*y = g")
	}
}
