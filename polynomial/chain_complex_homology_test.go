package polynomial

import (
	"strings"
	"testing"
)

func TestChainComplexHomologyInterval(t *testing.T) {
	got, err := ChainComplexHomologyString([]string{"[[-1],[1]]"}, false)
	if err != nil {
		t.Fatalf("ChainComplexHomologyString returned error: %v", err)
	}
	for _, want := range []string{"chain_ranks = [2, 1]", "betti = [1, 0]", "euler_characteristic = 1", "H_0 = Z", "H_1 = 0"} {
		if !strings.Contains(got, want) {
			t.Fatalf("output %q missing %q", got, want)
		}
	}
}

func TestChainComplexHomologyCircleAndReducedH0(t *testing.T) {
	got, err := ChainComplexHomologyString([]string{"[[0]]"}, false)
	if err != nil {
		t.Fatalf("ChainComplexHomologyString returned error: %v", err)
	}
	for _, want := range []string{"chain_ranks = [1, 1]", "betti = [1, 1]", "H_0 = Z", "H_1 = Z"} {
		if !strings.Contains(got, want) {
			t.Fatalf("output %q missing %q", got, want)
		}
	}
	reduced, err := ChainComplexHomologyString([]string{"[[0]]"}, true)
	if err != nil {
		t.Fatalf("reduced ChainComplexHomologyString returned error: %v", err)
	}
	for _, want := range []string{"reduced = true", "betti = [0, 1]", "H_0 = 0", "H_1 = Z"} {
		if !strings.Contains(reduced, want) {
			t.Fatalf("reduced output %q missing %q", reduced, want)
		}
	}
}

func TestChainComplexHomologyTorsionFromNextBoundary(t *testing.T) {
	got, err := ChainComplexHomologyString([]string{"[[0]]", "[[2]]"}, false)
	if err != nil {
		t.Fatalf("ChainComplexHomologyString returned error: %v", err)
	}
	for _, want := range []string{"chain_ranks = [1, 1, 1]", "betti = [1, 0, 0]", "H_0 = Z", "H_1 = Z/2Z", "H_2 = 0"} {
		if !strings.Contains(got, want) {
			t.Fatalf("output %q missing %q", got, want)
		}
	}
}

func TestChainComplexHomologyRejectsBadBoundaryComposition(t *testing.T) {
	if _, err := ChainComplexHomologyString([]string{"[[1]]", "[[1]]"}, false); err == nil {
		t.Fatalf("accepted a chain complex with d1*d2 != 0")
	}
}
