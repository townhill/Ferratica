package polynomial

import (
	"strings"
	"testing"
)

func TestAlgorithmHyperFirstOrderGeometric(t *testing.T) {
	got, err := AlgorithmHyperString("[-2, 1]", "n")
	if err != nil {
		t.Fatalf("AlgorithmHyperString failed: %v", err)
	}
	for _, want := range []string{
		"A=B Algorithm Hyper",
		"solution_1_ratio = 2",
		"solution_1_term = (2)^n",
		"solution_1_verified = true",
	} {
		if !strings.Contains(got, want) {
			t.Fatalf("expected %q in output:\n%s", want, got)
		}
	}
}

func TestAlgorithmHyperFactorialAndZeilbergerRatios(t *testing.T) {
	factorial, err := AlgorithmHyperString("[-(n+1), 1]", "n")
	if err != nil {
		t.Fatalf("factorial AlgorithmHyperString failed: %v", err)
	}
	for _, want := range []string{
		"solution_1_ratio = n + 1",
		"solution_1_term = factorial(n)",
		"solution_1_verified = true",
	} {
		if !strings.Contains(factorial, want) {
			t.Fatalf("expected %q in factorial output:\n%s", want, factorial)
		}
	}

	centralBinomial, err := AlgorithmHyperString("[-2*(2*n+1), n+1]", "n")
	if err != nil {
		t.Fatalf("central-binomial AlgorithmHyperString failed: %v", err)
	}
	for _, want := range []string{
		"solution_1_ratio = (4*n + 2) / (n + 1)",
		"product_{k=0}^{n-1}",
		"solution_1_verified = true",
	} {
		if !strings.Contains(centralBinomial, want) {
			t.Fatalf("expected %q in Zeilberger-ratio output:\n%s", want, centralBinomial)
		}
	}
}

func TestAlgorithmHyperPutnamAllSolutions(t *testing.T) {
	got, err := AlgorithmHyperString("[2*n*(n+1), -(n^2+3*n-2), n-1]", "n", "all")
	if err != nil {
		t.Fatalf("AlgorithmHyperString all failed: %v", err)
	}
	for _, want := range []string{
		"solution_1_ratio = 2",
		"solution_2_ratio = n + 1",
		"solution_1_verified = true",
		"solution_2_verified = true",
	} {
		if !strings.Contains(got, want) {
			t.Fatalf("expected %q in output:\n%s", want, got)
		}
	}
}

func TestAlgorithmHyperRationalFieldGap(t *testing.T) {
	got, err := AlgorithmHyperString("[n^2-2, -(2*n+1), 1]", "n", "all")
	if err != nil {
		t.Fatalf("AlgorithmHyperString failed: %v", err)
	}
	for _, want := range []string{
		"warning = rational-field search only",
		"result = no hypergeometric solution over Q(n) found",
	} {
		if !strings.Contains(got, want) {
			t.Fatalf("expected %q in output:\n%s", want, got)
		}
	}
}
