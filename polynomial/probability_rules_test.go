package polynomial

import (
	"strings"
	"testing"
)

func TestProbabilityRulesDataExactIdentities(t *testing.T) {
	out, err := ProbabilityRulesDataString("0.45", "0.75", "0.3")
	if err != nil {
		t.Fatalf("ProbabilityRulesDataString returned error: %v", err)
	}
	for _, want := range []string{
		"P(A_union_B) = 9/10",
		"P(neither) = 1/10",
		"P(A_and_not_B) = 3/20",
		"P(not_A_and_B) = 9/20",
		"independent = false",
	} {
		if !strings.Contains(out, want) {
			t.Fatalf("expected %q in %q", want, out)
		}
	}
}

func TestConditionalJointAndBayesProbability(t *testing.T) {
	conditional, err := ConditionalProbabilityString("1/6", "1/2")
	if err != nil {
		t.Fatalf("ConditionalProbabilityString returned error: %v", err)
	}
	if conditional != "1/3" {
		t.Fatalf("conditional probability = %q, want 1/3", conditional)
	}

	joint, err := JointProbabilityString("7/10", "3/5")
	if err != nil {
		t.Fatalf("JointProbabilityString returned error: %v", err)
	}
	if joint != "21/50" {
		t.Fatalf("joint probability = %q, want 21/50", joint)
	}

	posterior, err := BayesProbabilityString("0.55", "0.4", "0.25")
	if err != nil {
		t.Fatalf("BayesProbabilityString returned error: %v", err)
	}
	if posterior != "22/25" {
		t.Fatalf("Bayes posterior = %q, want 22/25", posterior)
	}
}

func TestTotalProbabilityExactPartition(t *testing.T) {
	total, err := TotalProbabilityString("[4/5, 3/20]", "[9/10, 1/10]")
	if err != nil {
		t.Fatalf("TotalProbabilityString returned error: %v", err)
	}
	if total != "147/200" {
		t.Fatalf("total probability = %q, want 147/200", total)
	}

	out, err := TotalProbabilityDataString("[4/5, 3/20]", "[9/10, 1/10]")
	if err != nil {
		t.Fatalf("TotalProbabilityDataString returned error: %v", err)
	}
	for _, want := range []string{
		"branch_products = [18/25, 3/200]",
		"partition_sum = 1",
		"total = 147/200",
	} {
		if !strings.Contains(out, want) {
			t.Fatalf("expected %q in %q", want, out)
		}
	}
}

func TestIndependentEventsAndValidation(t *testing.T) {
	independent, err := IndependentEventsString("1/2", "1/2", "1/4")
	if err != nil {
		t.Fatalf("IndependentEventsString returned error: %v", err)
	}
	if independent != "true" {
		t.Fatalf("independent = %q, want true", independent)
	}

	if _, err := TotalProbabilityString("[1/2, 1/2]", "[1/3, 1/3]"); err == nil {
		t.Fatalf("expected partition-sum validation error")
	}
	if _, err := ProbabilityRulesDataString("3/4", "3/4", "1/3"); err == nil {
		t.Fatalf("expected union validation error")
	}
}
