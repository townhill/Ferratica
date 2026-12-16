package polynomial

import (
	"strings"
	"testing"
)

func TestBranchingOffspringPGFAndMoments(t *testing.T) {
	got, err := BranchingOffspringDataString("[1/4,1/2,1/4]")
	if err != nil {
		t.Fatalf("BranchingOffspringDataString error: %v", err)
	}
	for _, want := range []string{"pgf = 1/4 + 1/2*s + 1/4*s^2", "mean = 1", "variance = 1/2"} {
		if !strings.Contains(got, want) {
			t.Fatalf("expected %q in\n%s", want, got)
		}
	}
}

func TestBranchingRandomSumAndGenerationPGF(t *testing.T) {
	randomSum, err := BranchingRandomSumPGFString("[1/2,1/2]", "[1/4,3/4]")
	if err != nil {
		t.Fatalf("BranchingRandomSumPGFString error: %v", err)
	}
	if !strings.Contains(randomSum, "random_sum_pgf = 5/8 + 3/8*s") {
		t.Fatalf("unexpected random-sum pgf:\n%s", randomSum)
	}

	gen2, err := BranchingGenerationPGFString("[1/4,1/2,1/4]", "2")
	if err != nil {
		t.Fatalf("BranchingGenerationPGFString error: %v", err)
	}
	if !strings.Contains(gen2, "generation_pgf = 25/64 + 5/16*s + 7/32*s^2 + 1/16*s^3 + 1/64*s^4") {
		t.Fatalf("unexpected generation pgf:\n%s", gen2)
	}

	dist, err := BranchingGenerationDistributionString("[1/4,1/2,1/4]", "2")
	if err != nil {
		t.Fatalf("BranchingGenerationDistributionString error: %v", err)
	}
	if !strings.Contains(dist, "probabilities = [25/64, 5/16, 7/32, 1/16, 1/64]") {
		t.Fatalf("unexpected generation distribution:\n%s", dist)
	}
}

func TestBranchingExtinctionAndGenerationMoments(t *testing.T) {
	ext, err := BranchingExtinctionString("[1/4,1/2,1/4]", "2")
	if err != nil {
		t.Fatalf("BranchingExtinctionString error: %v", err)
	}
	for _, want := range []string{"theta_n = 25/64", "extinction_at_generation_n = 9/64"} {
		if !strings.Contains(ext, want) {
			t.Fatalf("expected %q in\n%s", want, ext)
		}
	}

	moments, err := BranchingGenerationMomentsString("[1/4,1/2,1/4]", "3")
	if err != nil {
		t.Fatalf("BranchingGenerationMomentsString error: %v", err)
	}
	for _, want := range []string{"generation_mean = 1", "generation_variance = 3/2"} {
		if !strings.Contains(moments, want) {
			t.Fatalf("expected %q in\n%s", want, moments)
		}
	}
}

func TestBranchingEventualExtinction(t *testing.T) {
	critical, err := BranchingEventualExtinctionString("[1/4,1/2,1/4]")
	if err != nil {
		t.Fatalf("BranchingEventualExtinctionString critical error: %v", err)
	}
	if !strings.Contains(critical, "eventual_extinction_probability = 1") || !strings.Contains(critical, "eventual_extinction_certain = true") {
		t.Fatalf("unexpected critical extinction:\n%s", critical)
	}

	supercritical, err := BranchingEventualExtinctionString("[1/4,0,3/4]")
	if err != nil {
		t.Fatalf("BranchingEventualExtinctionString supercritical error: %v", err)
	}
	if !strings.Contains(supercritical, "eventual_extinction_probability = 1/3") || !strings.Contains(supercritical, "eventual_extinction_certain = false") {
		t.Fatalf("unexpected supercritical extinction:\n%s", supercritical)
	}
}
