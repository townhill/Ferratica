package polynomial

import (
	"strings"
	"testing"
)

func requireContainsAllMultivariatePoisson(t *testing.T, got string, wants ...string) {
	t.Helper()
	for _, want := range wants {
		if !strings.Contains(got, want) {
			t.Fatalf("output %q missing %q", got, want)
		}
	}
}

func TestMultivariatePoissonSplit(t *testing.T) {
	got, err := MultivariatePoissonSplitString("100", "[3/5,3/10,2/25,1/50]")
	if err != nil {
		t.Fatalf("unexpected split error: %v", err)
	}
	requireContainsAllMultivariatePoisson(t, got, "total_rate = 100", "type_rates = [60, 30, 8, 2]", "lambda_i = lambda*p_i")
}

func TestMultivariatePoissonSuperposition(t *testing.T) {
	got, err := MultivariatePoissonSuperposeString("[2/3,1/3,1]")
	if err != nil {
		t.Fatalf("unexpected superposition error: %v", err)
	}
	requireContainsAllMultivariatePoisson(t, got, "total_rate = 2", "type_probabilities = [1/3, 1/6, 1/2]", "Poisson_process(2)")
}

func TestMultivariatePoissonTypePMF(t *testing.T) {
	got, err := MultivariatePoissonTypePMFString("100", "[3/5,3/10,2/25,1/50]", "2", "1/6", "4")
	if err != nil {
		t.Fatalf("unexpected type pmf error: %v", err)
	}
	if got != "625/24*exp(-5)" {
		t.Fatalf("expected lorry count pmf 625/24*exp(-5), got %q", got)
	}
}

func TestMultivariatePoissonJointPMF(t *testing.T) {
	got, err := MultivariatePoissonJointPMFString("10", "[3/5,3/10,1/10]", "1", "[6,3,0]")
	if err != nil {
		t.Fatalf("unexpected joint pmf error: %v", err)
	}
	if got != "1458/5*exp(-10)" {
		t.Fatalf("expected joint pmf 1458/5*exp(-10), got %q", got)
	}
}

func TestMultivariatePoissonValidation(t *testing.T) {
	if _, err := MultivariatePoissonSplitString("10", "[1/2,1/3]"); err == nil {
		t.Fatalf("expected non-unit probability vector to be rejected")
	}
	if _, err := MultivariatePoissonSuperposeString("[2,0]"); err == nil {
		t.Fatalf("expected non-positive component rate to be rejected")
	}
	if _, err := MultivariatePoissonTypePMFString("10", "[1/2,1/2]", "3", "1", "0"); err == nil {
		t.Fatalf("expected out-of-range type index to be rejected")
	}
	if _, err := MultivariatePoissonJointPMFString("10", "[1/2,1/2]", "1", "[0]"); err == nil {
		t.Fatalf("expected mismatched count vector length to be rejected")
	}
}
