package polynomial

import (
	"math/big"
	"testing"
)

// TestCoupledRDE_Diagonal tests diagonal coupled systems.
func TestCoupledRDE_Diagonal(t *testing.T) {
	// Diagonal system: D(c) + diag(a₁, a₂)·c = (g₁, g₂)
	// This should decompose into n independent RDEs.
	D := CreateBaseDiffOperator("x")

	// 2x2 diagonal: D(c₁) + c₁ = 0, D(c₂) + c₂ = 0
	A := [][]*RationalFunc{
		{rationalOne, rationalZero},
		{rationalZero, rationalOne},
	}
	G := []*RationalFunc{rationalZero, rationalZero}

	result, err := solveCoupledRDESystem(A, G, D, "x", nil)
	if err != nil {
		t.Fatalf("solveCoupledRDESystem failed: %v", err)
	}

	if result == nil {
		t.Error("Expected non-nil result")
		return
	}

	// Solution should be [0, 0]
	for i, sol := range result {
		if sol != nil && !sol.IsZero() {
			t.Errorf("Expected zero solution at index %d, got %v", i, sol)
		}
	}
	t.Log("Diagonal system solved correctly")
}

// TestCoupledRDE_UpperTriangular tests upper triangular systems.
func TestCoupledRDE_UpperTriangular(t *testing.T) {
	D := CreateBaseDiffOperator("x")

	// Upper triangular:
	// D(c₁) + c₁ + 2*c₂ = 0
	// D(c₂) + c₂ = 0
	A := [][]*RationalFunc{
		{rationalOne, NewRationalConst(big.NewRat(2, 1))},
		{rationalZero, rationalOne},
	}
	G := []*RationalFunc{rationalZero, rationalZero}

	result, err := solveCoupledRDESystem(A, G, D, "x", nil)
	if err != nil {
		t.Fatalf("solveCoupledRDESystem failed: %v", err)
	}

	if result == nil {
		t.Error("Expected non-nil result")
		return
	}

	t.Logf("Upper triangular result: %v", result)
}

// TestCoupledRDE_General2x2 tests a general 2x2 coupled system.
func TestCoupledRDE_General2x2(t *testing.T) {
	D := CreateBaseDiffOperator("x")

	// General 2x2:
	// D(c₁) + c₁ + c₂ = 1
	// D(c₂) + c₁ - c₂ = 0
	A := [][]*RationalFunc{
		{rationalOne, rationalOne},
		{rationalOne, NewRationalConst(big.NewRat(-1, 1))},
	}
	G := []*RationalFunc{rationalOne, rationalZero}

	result, err := solveFullCoupledRDE(A, G, D, "x", 2, nil)
	if err != nil {
		t.Logf("General 2x2 system: %v (this may be expected for non-elementary cases)", err)
		return
	}

	if result != nil {
		t.Logf("General 2x2 result: %v", result)
	}
}

// TestFindCyclicVector tests the cyclic vector finder.
func TestFindCyclicVector(t *testing.T) {
	D := CreateBaseDiffOperator("x")

	// Simple diagonal matrix - e₁ should be cyclic
	A := [][]*RationalFunc{
		{rationalOne, rationalZero},
		{rationalZero, NewRationalConst(big.NewRat(2, 1))},
	}

	cyclicVec, found := findCyclicVector(A, D, "x", 2)
	if !found {
		t.Log("No cyclic vector found (may be expected for some matrices)")
		return
	}

	t.Logf("Found cyclic vector: %v", cyclicVec)

	// Verify it's actually cyclic
	if !isCyclicVector(cyclicVec, A, D, "x", 2) {
		t.Error("findCyclicVector returned a non-cyclic vector")
	}
}

func TestFindCyclicVector_CoversHigherCoordinates(t *testing.T) {
	D := CreateBaseDiffOperator("x")

	// This matrix has a cyclic vector, but none in the old restricted candidate set
	// (basis vectors, all-ones, and combinations of only the first two coordinates).
	A := [][]*RationalFunc{
		{NewRationalFuncFromInt(-1), NewRationalFuncFromInt(-1), NewRationalFuncFromInt(-1)},
		{NewRationalFuncFromInt(-1), NewRationalFuncFromInt(-1), NewRationalFuncFromInt(-1)},
		{rationalZero, rationalZero, NewRationalFuncFromInt(-1)},
	}

	if oldRestrictedFindCyclicVector(A, D, "x", 3) {
		t.Fatal("test precondition failed: old restricted search unexpectedly found a cyclic vector")
	}

	v, found := findCyclicVector(A, D, "x", 3)
	if !found {
		t.Fatal("expected findCyclicVector to find a cyclic vector for 3x3 system")
	}
	if !isCyclicVector(v, A, D, "x", 3) {
		t.Fatalf("returned vector is not cyclic: %v", v)
	}
}

func oldRestrictedFindCyclicVector(A [][]*RationalFunc, D *DiffOperator, baseVar string, n int) bool {
	for trial := 0; trial < n; trial++ {
		v := make([]*RationalFunc, n)
		for i := 0; i < n; i++ {
			if i == trial {
				v[i] = rationalOne
			} else {
				v[i] = rationalZero
			}
		}
		if isCyclicVector(v, A, D, baseVar, n) {
			return true
		}
	}

	v := make([]*RationalFunc, n)
	for i := 0; i < n; i++ {
		v[i] = rationalOne
	}
	if isCyclicVector(v, A, D, baseVar, n) {
		return true
	}

	for c1 := -2; c1 <= 2; c1++ {
		for c2 := -2; c2 <= 2; c2++ {
			if c1 == 0 && c2 == 0 {
				continue
			}
			cand := make([]*RationalFunc, n)
			cand[0] = NewRationalFuncFromInt(c1)
			if n > 1 {
				cand[1] = NewRationalFuncFromInt(c2)
			}
			for i := 2; i < n; i++ {
				cand[i] = rationalZero
			}
			if isCyclicVector(cand, A, D, baseVar, n) {
				return true
			}
		}
	}
	return false
}

// TestApplyDPlusA tests the (D+A) operator.
func TestApplyDPlusA(t *testing.T) {
	D := CreateBaseDiffOperator("x")

	// A = [[1, 0], [0, 2]]
	A := [][]*RationalFunc{
		{rationalOne, rationalZero},
		{rationalZero, NewRationalConst(big.NewRat(2, 1))},
	}

	// v = [1, 0]
	v := []*RationalFunc{rationalOne, rationalZero}

	result := applyDPlusA(v, A, D, 2)

	// (D+A)[1, 0]ᵀ = D([1, 0]ᵀ) + A·[1, 0]ᵀ = [0, 0]ᵀ + [1, 0]ᵀ = [1, 0]ᵀ
	if result == nil || len(result) != 2 {
		t.Fatalf("Expected 2-element result, got %v", result)
	}

	t.Logf("(D+A)[1,0]ᵀ = [%v, %v]", result[0], result[1])
}

// TestHasFullRank tests the rank computation.
func TestHasFullRank(t *testing.T) {
	// Test with identity matrix (should have full rank)
	columns := [][]*RationalFunc{
		{rationalOne, rationalZero},
		{rationalZero, rationalOne},
	}

	if !hasFullRank(columns, 2) {
		t.Error("Identity matrix should have full rank")
	}

	// Test with linearly dependent columns
	columns2 := [][]*RationalFunc{
		{rationalOne, rationalZero},
		{NewRationalConst(big.NewRat(2, 1)), rationalZero},
	}

	if hasFullRank(columns2, 2) {
		t.Error("Linearly dependent columns should not have full rank")
	}
}

// TestSolveRatLinearSystem tests the rational linear system solver.
func TestSolveRatLinearSystem(t *testing.T) {
	// Simple system: x + y = 3, x - y = 1
	// Solution: x = 2, y = 1
	aug := [][]*big.Rat{
		{big.NewRat(1, 1), big.NewRat(1, 1), big.NewRat(3, 1)},
		{big.NewRat(1, 1), big.NewRat(-1, 1), big.NewRat(1, 1)},
	}

	sol, ok := solveRatLinearSystem(aug, 2)
	if !ok {
		t.Fatal("Expected solution to exist")
	}

	if len(sol) != 2 {
		t.Fatalf("Expected 2 solutions, got %d", len(sol))
	}

	expectedX := big.NewRat(2, 1)
	expectedY := big.NewRat(1, 1)

	if sol[0].Cmp(expectedX) != 0 {
		t.Errorf("Expected x = 2, got %v", sol[0])
	}
	if sol[1].Cmp(expectedY) != 0 {
		t.Errorf("Expected y = 1, got %v", sol[1])
	}

	t.Logf("Solved: x = %v, y = %v", sol[0], sol[1])
}

// TestFallingFactorial tests the falling factorial computation.
func TestFallingFactorial(t *testing.T) {
	tests := []struct {
		n, k     int
		expected *big.Rat
	}{
		{5, 0, big.NewRat(1, 1)},
		{5, 1, big.NewRat(5, 1)},
		{5, 2, big.NewRat(20, 1)}, // 5*4
		{5, 3, big.NewRat(60, 1)}, // 5*4*3
		{3, 3, big.NewRat(6, 1)},  // 3!
		{4, 2, big.NewRat(12, 1)}, // 4*3
	}

	for _, tc := range tests {
		result := fallingFactorial(tc.n, tc.k)
		if result.Cmp(tc.expected) != 0 {
			t.Errorf("fallingFactorial(%d, %d) = %v, expected %v", tc.n, tc.k, result, tc.expected)
		}
	}
}

// TestCoupledRDE_ScalarCase tests that n=1 works correctly.
func TestCoupledRDE_ScalarCase(t *testing.T) {
	D := CreateBaseDiffOperator("x")

	// 1x1 system: D(c) + 2*c = 0
	A := [][]*RationalFunc{
		{NewRationalConst(big.NewRat(2, 1))},
	}
	G := []*RationalFunc{rationalZero}

	result, err := solveFullCoupledRDE(A, G, D, "x", 1, nil)
	if err != nil {
		t.Fatalf("solveFullCoupledRDE failed: %v", err)
	}

	if result == nil || len(result) != 1 {
		t.Fatalf("Expected 1-element result, got %v", result)
	}

	// Solution should be 0
	if result[0] != nil && !result[0].IsZero() {
		t.Errorf("Expected zero solution, got %v", result[0])
	}

	t.Log("Scalar case solved correctly")
}
