package polynomial

import (
	"strings"
	"testing"
)

func TestWeylCharacterFormulaA2Adjoint(t *testing.T) {
	got, err := WeylCharacterFormulaString("A2", "", "[1,1]")
	if err != nil {
		t.Fatalf("WeylCharacterFormulaString returned error: %v", err)
	}
	for _, want := range []string{
		"family = A2",
		"rho = [1, 1]",
		"weyl_denominator = ",
		"weyl_numerator = ",
		"dimension = 8",
		"Hall Theorem 10.14",
	} {
		if !strings.Contains(got, want) {
			t.Fatalf("expected %q in output:\n%s", want, got)
		}
	}
}

func TestWeylDimensionFormulaA2SymmetricSquare(t *testing.T) {
	got, err := WeylDimensionFormulaString("A2", "", "[2,0]")
	if err != nil {
		t.Fatalf("WeylDimensionFormulaString returned error: %v", err)
	}
	for _, want := range []string{
		"dimension = 6",
		"e1-e2:3/1",
		"e1-e3:4/2",
		"Hall Theorem 10.18",
	} {
		if !strings.Contains(got, want) {
			t.Fatalf("expected %q in output:\n%s", want, got)
		}
	}
}

func TestKostantPartitionA2HighestRoot(t *testing.T) {
	got, err := KostantPartitionString("A2", "", "[1,1]")
	if err != nil {
		t.Fatalf("KostantPartitionString returned error: %v", err)
	}
	for _, want := range []string{
		"simple_root_coordinates = [1, 1]",
		"status = in_positive_root_monoid",
		"kostant_partition = 2",
	} {
		if !strings.Contains(got, want) {
			t.Fatalf("expected %q in output:\n%s", want, got)
		}
	}
}

func TestKostantAndFreudenthalMultiplicityA2AdjointZeroWeight(t *testing.T) {
	kostant, err := WeightMultiplicityString("A2", "", "[1,1]", "[0,0]")
	if err != nil {
		t.Fatalf("WeightMultiplicityString returned error: %v", err)
	}
	for _, want := range []string{
		"multiplicity = 2",
		"weight_present = true",
		"Hall Theorem 10.29",
	} {
		if !strings.Contains(kostant, want) {
			t.Fatalf("expected %q in Kostant output:\n%s", want, kostant)
		}
	}

	freudenthal, err := FreudenthalMultiplicityString("A2", "", "[1,1]", "[0,0]")
	if err != nil {
		t.Fatalf("FreudenthalMultiplicityString returned error: %v", err)
	}
	for _, want := range []string{
		"multiplicity = 2",
		"kostant_cross_check = 2",
		"verified_against_kostant = true",
	} {
		if !strings.Contains(freudenthal, want) {
			t.Fatalf("expected %q in Freudenthal output:\n%s", want, freudenthal)
		}
	}
}
