package polynomial

import "testing"

func TestModString(t *testing.T) {
	got, err := ModString("-17", "5")
	if err != nil {
		t.Fatalf("ModString returned error: %v", err)
	}
	if got != "3" {
		t.Fatalf("ModString returned %q, want 3", got)
	}
}

func TestModInverseString(t *testing.T) {
	got, err := ModInverseString("3", "11")
	if err != nil {
		t.Fatalf("ModInverseString returned error: %v", err)
	}
	if got != "4" {
		t.Fatalf("ModInverseString returned %q, want 4", got)
	}

	noInverse, err := ModInverseString("6", "15")
	if err != nil {
		t.Fatalf("ModInverseString returned error for non-unit: %v", err)
	}
	if noInverse != "no inverse" {
		t.Fatalf("ModInverseString returned %q, want no inverse", noInverse)
	}
}

func TestSolveCongruenceString(t *testing.T) {
	got, err := SolveCongruenceString("6", "8", "14")
	if err != nil {
		t.Fatalf("SolveCongruenceString returned error: %v", err)
	}
	if got != "x ≡ 6 (mod 7)" {
		t.Fatalf("SolveCongruenceString returned %q, want x ≡ 6 (mod 7)", got)
	}

	noSolution, err := SolveCongruenceString("6", "5", "14")
	if err != nil {
		t.Fatalf("SolveCongruenceString returned error for unsolved case: %v", err)
	}
	if noSolution != "no solution" {
		t.Fatalf("SolveCongruenceString returned %q, want no solution", noSolution)
	}
}

func TestCRTString(t *testing.T) {
	got, err := CRTString("[2, 3]", "[3, 5]")
	if err != nil {
		t.Fatalf("CRTString returned error: %v", err)
	}
	if got != "x ≡ 8 (mod 15)" {
		t.Fatalf("CRTString returned %q, want x ≡ 8 (mod 15)", got)
	}

	compatible, err := CRTString("[1, 3]", "[4, 6]")
	if err != nil {
		t.Fatalf("CRTString returned error for compatible non-coprime system: %v", err)
	}
	if compatible != "x ≡ 9 (mod 12)" {
		t.Fatalf("CRTString returned %q, want x ≡ 9 (mod 12)", compatible)
	}

	noSolution, err := CRTString("[1, 2]", "[4, 6]")
	if err != nil {
		t.Fatalf("CRTString returned error for incompatible system: %v", err)
	}
	if noSolution != "no solution" {
		t.Fatalf("CRTString returned %q, want no solution", noSolution)
	}
}

func TestLinearDiophantineString(t *testing.T) {
	got, err := LinearDiophantineString("0", "5", "10")
	if err != nil {
		t.Fatalf("LinearDiophantineString returned error: %v", err)
	}
	if got != "x = k, y = 2, k in Z" {
		t.Fatalf("LinearDiophantineString returned %q, want x = k, y = 2, k in Z", got)
	}

	noSolution, err := LinearDiophantineString("6", "9", "20")
	if err != nil {
		t.Fatalf("LinearDiophantineString returned error for unsolved case: %v", err)
	}
	if noSolution != "no solution" {
		t.Fatalf("LinearDiophantineString returned %q, want no solution", noSolution)
	}
}
