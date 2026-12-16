package polynomial

import (
	"strings"
	"testing"
)

func TestCFiniteDataFibonacciGeneratingFunction(t *testing.T) {
	got, err := CFiniteDataString("[-1,-1]", "[0,1]")
	if err != nil {
		t.Fatalf("CFiniteDataString failed: %v", err)
	}
	for _, want := range []string{
		"The Concrete Tetrahedron",
		"order = 2",
		"characteristic_polynomial = x^2 - x - 1",
		"ordinary_generating_function = (x) / (-x^2 - x + 1)",
		"closed_form = not available over Q",
	} {
		if !strings.Contains(got, want) {
			t.Fatalf("expected %q in output:\n%s", want, got)
		}
	}
}

func TestCFiniteTermFibonacci(t *testing.T) {
	got, err := CFiniteTermString("[-1,-1]", "[0,1]", "10")
	if err != nil {
		t.Fatalf("CFiniteTermString failed: %v", err)
	}
	if got != "55" {
		t.Fatalf("F_10 = %s, want 55", got)
	}
}

func TestCFiniteRepeatedRootClosedForm(t *testing.T) {
	got, err := CFiniteDataString("[1,-2]", "[1,3]")
	if err != nil {
		t.Fatalf("CFiniteDataString failed: %v", err)
	}
	for _, want := range []string{
		"characteristic_polynomial = x^2 - 2*x + 1",
		"closed_form =",
		"n^1*(1)^n",
	} {
		if !strings.Contains(got, want) {
			t.Fatalf("expected %q in output:\n%s", want, got)
		}
	}
}

func TestCFiniteFromGeneratingFunctionRoundTrip(t *testing.T) {
	got, err := CFiniteFromGeneratingFunctionString("x", "1-x-x^2", "x")
	if err != nil {
		t.Fatalf("CFiniteFromGeneratingFunctionString failed: %v", err)
	}
	for _, want := range []string{
		"coefficients = [-1, -1]",
		"initial_values = [0, 1]",
		"recurrence = a_(n+2) + (-1)*a_(n+1) + (-1)*a_(n) = 0",
	} {
		if !strings.Contains(got, want) {
			t.Fatalf("expected %q in output:\n%s", want, got)
		}
	}
}

func TestCFiniteClosureSumProductPartialSubsequence(t *testing.T) {
	sum, err := CFiniteClosureString("sum", "[-1,-1]", "[0,1]", "[-1,1]", "[2,1]")
	if err != nil {
		t.Fatalf("sum closure failed: %v", err)
	}
	if !strings.Contains(sum, "closure = sum") || !strings.Contains(sum, "recurrence =") {
		t.Fatalf("unexpected sum closure:\n%s", sum)
	}

	product, err := CFiniteClosureString("product", "[-1,-1]", "[0,1]", "[-1,-1]", "[0,1]")
	if err != nil {
		t.Fatalf("product closure failed: %v", err)
	}
	for _, want := range []string{"closure = product", "order_bound = 4", "recovered_order"} {
		if !strings.Contains(product, want) {
			t.Fatalf("expected %q in product closure:\n%s", want, product)
		}
	}

	partial, err := CFiniteClosureString("partial_sum", "[-1,-1]", "[0,1]")
	if err != nil {
		t.Fatalf("partial sum closure failed: %v", err)
	}
	for _, want := range []string{"closure = partial_sum", "order_bound = 3", "recurrence ="} {
		if !strings.Contains(partial, want) {
			t.Fatalf("expected %q in partial closure:\n%s", want, partial)
		}
	}

	subseq, err := CFiniteClosureString("subsequence", "[-1,-1]", "[0,1]", "2")
	if err != nil {
		t.Fatalf("subsequence closure failed: %v", err)
	}
	for _, want := range []string{"closure = subsequence", "order_bound = 2", "coefficients = [1, -3]"} {
		if !strings.Contains(subseq, want) {
			t.Fatalf("expected %q in subsequence closure:\n%s", want, subseq)
		}
	}
}
