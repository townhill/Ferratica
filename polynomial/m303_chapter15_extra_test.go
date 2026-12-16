package polynomial

import (
	"strings"
	"testing"
)

func TestM303Chapter15SequenceDiagnostics(t *testing.T) {
	got, err := SequenceLimitString("1/n", "n")
	if err != nil {
		t.Fatalf("SequenceLimitString returned error: %v", err)
	}
	if got != "0" {
		t.Fatalf("SequenceLimitString = %q, want 0", got)
	}

	got, err = IsNullSequenceString("1/n", "n")
	if err != nil {
		t.Fatalf("IsNullSequenceString returned error: %v", err)
	}
	if !strings.Contains(got, "null_sequence = true") {
		t.Fatalf("IsNullSequenceString = %q", got)
	}

	got, err = SequenceConvergenceDataString("(n+1)/n", "n")
	if err != nil {
		t.Fatalf("SequenceConvergenceDataString returned error: %v", err)
	}
	if !strings.Contains(got, "converges = true") || !strings.Contains(got, "limit = 1") {
		t.Fatalf("SequenceConvergenceDataString = %q", got)
	}

	got, err = MetricSequenceConvergesString("1/n", "euclidean", "0", "n")
	if err != nil {
		t.Fatalf("MetricSequenceConvergesString returned error: %v", err)
	}
	if !strings.Contains(got, "converges = true") {
		t.Fatalf("MetricSequenceConvergesString = %q", got)
	}

	got, err = EventuallyConstantString("5", "n")
	if err != nil {
		t.Fatalf("EventuallyConstantString returned error: %v", err)
	}
	if !strings.Contains(got, "eventually_constant = true") {
		t.Fatalf("EventuallyConstantString = %q", got)
	}

	got, err = ProductSequenceConvergenceDataString("[1/n, (n+1)/n]", "n")
	if err != nil {
		t.Fatalf("ProductSequenceConvergenceDataString returned error: %v", err)
	}
	if !strings.Contains(got, "limit = [0, 1]") {
		t.Fatalf("ProductSequenceConvergenceDataString = %q", got)
	}
}

func TestM303Chapter15CantorAndLipschitzDiagnostics(t *testing.T) {
	got, err := CantorDistanceString("0101", "0111")
	if err != nil {
		t.Fatalf("CantorDistanceString returned error: %v", err)
	}
	if got != "1/8" {
		t.Fatalf("CantorDistanceString = %q, want 1/8", got)
	}

	got, err = CantorBallString("0101", "1/4")
	if err != nil {
		t.Fatalf("CantorBallString returned error: %v", err)
	}
	if !strings.Contains(got, "starts with \"01\"") {
		t.Fatalf("CantorBallString = %q", got)
	}

	got, err = ShiftMapString("0101")
	if err != nil {
		t.Fatalf("ShiftMapString returned error: %v", err)
	}
	if got != "101" {
		t.Fatalf("ShiftMapString = %q, want 101", got)
	}

	got, err = LipschitzCheckString("2*x+1", "0", "1")
	if err != nil {
		t.Fatalf("LipschitzCheckString returned error: %v", err)
	}
	if !strings.Contains(got, "lipschitz = true") || !strings.Contains(got, "constant = 2") {
		t.Fatalf("LipschitzCheckString = %q", got)
	}

	got, err = EquivalentMetricsDataString("e2", "e1")
	if err != nil {
		t.Fatalf("EquivalentMetricsDataString returned error: %v", err)
	}
	if !strings.Contains(got, "e2 <= e1 <= sqrt(2)*e2") {
		t.Fatalf("EquivalentMetricsDataString = %q", got)
	}
}
