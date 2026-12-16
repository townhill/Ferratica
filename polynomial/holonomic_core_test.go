package polynomial

import (
	"strings"
	"testing"
)

func TestDFiniteToRecurrenceFactorialGeneratingFunction(t *testing.T) {
	got, err := DFiniteToRecurrenceString("[1, 3*x - 1, x^2]", "x", "n")
	if err != nil {
		t.Fatalf("DFiniteToRecurrenceString failed: %v", err)
	}
	for _, want := range []string{
		"The Concrete Tetrahedron, Theorem 7.1",
		"p_2(n) = n^2 + 6*n + 9",
		"p_3(n) = -n - 3",
		"effective_offset = 2",
		"effective_order = 1",
		"(n^2 + 6*n + 9)*a_(n+2) - (n + 3)*a_(n+3) = 0",
	} {
		if !strings.Contains(got, want) {
			t.Fatalf("expected %q in output:\n%s", want, got)
		}
	}
}

func TestDFiniteToRecurrenceGeometricSeries(t *testing.T) {
	got, err := DFiniteToRecurrenceString("[-1, 1 - x]", "x", "n")
	if err != nil {
		t.Fatalf("DFiniteToRecurrenceString failed: %v", err)
	}
	for _, want := range []string{
		"p_1(n) = -n - 2",
		"p_2(n) = n + 2",
		"recurrence = -(n + 2)*a_(n+1) + (n + 2)*a_(n+2) = 0, n >= 0",
	} {
		if !strings.Contains(got, want) {
			t.Fatalf("expected %q in output:\n%s", want, got)
		}
	}
}

func TestHolonomicDataHarmonicAndClosures(t *testing.T) {
	got, err := HolonomicDataString("harmonic")
	if err != nil {
		t.Fatalf("HolonomicDataString failed: %v", err)
	}
	for _, want := range []string{
		"source = The Concrete Tetrahedron lines 5496-5502",
		"(n + 1)*H_n - (2*n + 3)*H_(n+1) + (n + 2)*H_(n+2) = 0",
		"not C-finite",
	} {
		if !strings.Contains(got, want) {
			t.Fatalf("expected %q in output:\n%s", want, got)
		}
	}

	closures, err := HolonomicClosureString()
	if err != nil {
		t.Fatalf("HolonomicClosureString failed: %v", err)
	}
	for _, want := range []string{
		"Theorem 7.2 lines 5578-5588",
		"linear_combination",
		"cauchy_product",
		"algebraic_composition",
	} {
		if !strings.Contains(closures, want) {
			t.Fatalf("expected %q in closure output:\n%s", want, closures)
		}
	}
}
