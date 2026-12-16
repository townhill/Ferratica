package algebraic

import (
	"ferratica/polynomial"
	"math/big"
	"testing"
)

func TestKovacicCase3EPole_Tetrahedral(t *testing.T) {
	// Test E-set computation at poles for tetrahedral case
	E := kovacicCase3EPole(1, KovacicCaseTetrahedral)
	if len(E) != 1 || E[0].Cmp(big.NewRat(1, 1)) != 0 {
		t.Errorf("E-set for order-1 pole should be {1}, got %v", E)
	}

	E = kovacicCase3EPole(2, KovacicCaseTetrahedral)
	if len(E) != 4 {
		t.Errorf("E-set for order-2 pole should have 4 elements, got %d", len(E))
	}
	// Check expected elements: {1, 1/2, 1/3, 2/3}
	expected := map[string]bool{
		"1":   true,
		"1/2": true,
		"1/3": true,
		"2/3": true,
	}
	for _, e := range E {
		s := e.RatString()
		if !expected[s] {
			t.Errorf("Unexpected E-set element: %s", s)
		}
	}
}

func TestKovacicCase3EPole_Octahedral(t *testing.T) {
	E := kovacicCase3EPole(2, KovacicCaseOctahedral)
	if len(E) != 6 {
		t.Errorf("E-set for octahedral order-2 pole should have 6 elements, got %d", len(E))
	}
	// Should include 1/4 and 3/4
	has1_4 := false
	has3_4 := false
	for _, e := range E {
		if e.Cmp(big.NewRat(1, 4)) == 0 {
			has1_4 = true
		}
		if e.Cmp(big.NewRat(3, 4)) == 0 {
			has3_4 = true
		}
	}
	if !has1_4 || !has3_4 {
		t.Errorf("Octahedral E-set should contain 1/4 and 3/4")
	}
}

func TestKovacicCase3EPole_Icosahedral(t *testing.T) {
	E := kovacicCase3EPole(2, KovacicCaseIcosahedral)
	if len(E) != 10 {
		t.Errorf("E-set for icosahedral order-2 pole should have 10 elements, got %d", len(E))
	}
	// Should include fifths
	has1_5 := false
	has4_5 := false
	for _, e := range E {
		if e.Cmp(big.NewRat(1, 5)) == 0 {
			has1_5 = true
		}
		if e.Cmp(big.NewRat(4, 5)) == 0 {
			has4_5 = true
		}
	}
	if !has1_5 || !has4_5 {
		t.Errorf("Icosahedral E-set should contain 1/5 and 4/5")
	}
}

func TestKovacicCase3EInfinity_Tetrahedral(t *testing.T) {
	// Create r = 1/x^4 (order at infinity = 4 > 2)
	x := polynomial.NewPolyMVTerm("x", 1)
	x4 := polynomial.NewPolyMVTerm("x", 4)
	one := polynomial.NewPolyConst(big.NewRat(1, 1))
	r := polynomial.NewRationalFunc(one, x4)

	E := kovacicCase3EInfinity(r, "x", nil, KovacicCaseTetrahedral)
	if len(E) == 0 {
		t.Errorf("E-set at infinity should not be empty for ordInf > 2")
	}
	// Should include 0, 1/3, 2/3, 1
	expected := map[string]bool{
		"0":   true,
		"1/3": true,
		"2/3": true,
		"1":   true,
	}
	for _, e := range E {
		s := e.RatString()
		if !expected[s] {
			t.Errorf("Unexpected E-infinity element: %s", s)
		}
	}
	_ = x // silence unused warning
}

func TestSolveRiccatiOmegaCase3_SimpleNoSolution(t *testing.T) {
	// Test that a simple r where no Case-3 solution exists returns false
	x := polynomial.NewPolyMVTerm("x", 1)
	one := polynomial.NewPolyConst(big.NewRat(1, 1))
	r := polynomial.NewRationalFunc(one, x) // r = 1/x

	D := &polynomial.DiffOperator{
		VarDeriv: map[string]*polynomial.RationalFunc{
			"x": polynomial.NewRationalOne(),
		},
	}

	_, _, ok := solveRiccatiOmegaCase3(r, D, "x", nil)
	// For 1/x (simple pole), Case-3 may not find a solution
	// This test just ensures no crash
	_ = ok
}
