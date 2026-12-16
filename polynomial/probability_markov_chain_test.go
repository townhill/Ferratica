package polynomial

import (
	"strings"
	"testing"
)

func TestMarkovTransitionPowersAndAbsoluteDistribution(t *testing.T) {
	matrix := "[[4/5,1/5],[3/10,7/10]]"

	data, err := MarkovTransitionMatrixDataString(matrix)
	if err != nil {
		t.Fatalf("MarkovTransitionMatrixDataString returned error: %v", err)
	}
	for _, want := range []string{
		"states = 2",
		"row_sums = [1, 1]",
		"irreducible = true",
		"closed_classes = [[0, 1]]",
	} {
		if !strings.Contains(data, want) {
			t.Fatalf("transition data missing %q:\n%s", want, data)
		}
	}

	p2, err := MarkovNStepMatrixString(matrix, "2")
	if err != nil {
		t.Fatalf("MarkovNStepMatrixString returned error: %v", err)
	}
	if p2 != "[[7/10, 3/10], [9/20, 11/20]]" {
		t.Fatalf("unexpected P^2: %s", p2)
	}

	prob, err := MarkovNStepProbabilityString(matrix, "1", "0", "2")
	if err != nil {
		t.Fatalf("MarkovNStepProbabilityString returned error: %v", err)
	}
	if prob != "9/20" {
		t.Fatalf("unexpected two-step probability: %s", prob)
	}

	abs, err := MarkovAbsoluteDistributionString(matrix, "[1,0]", "2")
	if err != nil {
		t.Fatalf("MarkovAbsoluteDistributionString returned error: %v", err)
	}
	if !strings.Contains(abs, "absolute_distribution = [7/10, 3/10]") {
		t.Fatalf("unexpected absolute distribution:\n%s", abs)
	}
}

func TestMarkovPathStationaryAndLimitingDistribution(t *testing.T) {
	matrix := "[[4/5,1/5],[3/10,7/10]]"

	path, err := MarkovPathProbabilityString(matrix, "[0,1,0]")
	if err != nil {
		t.Fatalf("MarkovPathProbabilityString returned error: %v", err)
	}
	if !strings.Contains(path, "probability = 3/50") {
		t.Fatalf("unexpected path probability:\n%s", path)
	}

	stationary, err := MarkovStationaryDistributionString(matrix)
	if err != nil {
		t.Fatalf("MarkovStationaryDistributionString returned error: %v", err)
	}
	if !strings.Contains(stationary, "stationary_distribution = [3/5, 2/5]") {
		t.Fatalf("unexpected stationary distribution:\n%s", stationary)
	}

	limiting, err := MarkovLimitingDistributionString(matrix)
	if err != nil {
		t.Fatalf("MarkovLimitingDistributionString returned error: %v", err)
	}
	if !strings.Contains(limiting, "limiting_distribution = [3/5, 2/5]") {
		t.Fatalf("unexpected limiting distribution:\n%s", limiting)
	}
}

func TestMarkovClassifyAbsorbingAndPeriodicChains(t *testing.T) {
	absorbing := "[[1,0,0],[1/2,0,1/2],[0,0,1]]"
	classified, err := MarkovClassifyString(absorbing)
	if err != nil {
		t.Fatalf("MarkovClassifyString returned error: %v", err)
	}
	for _, want := range []string{
		"absorbing_states = [0, 2]",
		"closed_classes = [[0], [2]]",
		"unique_stationary_distribution = false",
	} {
		if !strings.Contains(classified, want) {
			t.Fatalf("absorbing classification missing %q:\n%s", want, classified)
		}
	}
	stationary, err := MarkovStationaryDistributionString(absorbing)
	if err != nil {
		t.Fatalf("absorbing MarkovStationaryDistributionString returned error: %v", err)
	}
	if !strings.Contains(stationary, "stationary_distribution = not_unique") {
		t.Fatalf("expected non-unique stationary distribution:\n%s", stationary)
	}

	periodic := "[[0,1],[1,0]]"
	periodicLimit, err := MarkovLimitingDistributionString(periodic)
	if err != nil {
		t.Fatalf("periodic MarkovLimitingDistributionString returned error: %v", err)
	}
	if !strings.Contains(periodicLimit, "does_not_exist_by_periodicity") || !strings.Contains(periodicLimit, "period = 2") {
		t.Fatalf("expected periodic limiting obstruction:\n%s", periodicLimit)
	}
}

func TestMarkovRejectsInvalidTransitionMatrix(t *testing.T) {
	if _, err := MarkovTransitionMatrixDataString("[[1/2,1/2],[1/3,1/3]]"); err == nil {
		t.Fatalf("expected row-sum validation error")
	}
	if _, err := MarkovTransitionMatrixDataString("[[1]]"); err != nil {
		t.Fatalf("one-state absorbing chain should be valid: %v", err)
	}
}
