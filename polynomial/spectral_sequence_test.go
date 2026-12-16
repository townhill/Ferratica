package polynomial

import (
	"strings"
	"testing"
)

func TestSpectralSequencePageKillsTwoEntries(t *testing.T) {
	got, err := SpectralSequencePageString("[[0,0,1],[1,0,1]]", "1", "[[1,0,[[1]]]]")
	if err != nil {
		t.Fatalf("SpectralSequencePageString returned error: %v", err)
	}
	for _, want := range []string{"d_1_squared = verified", "E_2(0,0)=0", "E_2(1,0)=0"} {
		if !strings.Contains(got, want) {
			t.Fatalf("spectral sequence output %q missing %q", got, want)
		}
	}
}

func TestSpectralSequencePageZeroDifferentialPreservesDimensions(t *testing.T) {
	got, err := SpectralSequencePageString("[[0,0,2],[1,0,1]]", "1", "[]")
	if err != nil {
		t.Fatalf("SpectralSequencePageString returned error: %v", err)
	}
	for _, want := range []string{"E_2(0,0)=2", "E_2(1,0)=1", "differentials = [none]"} {
		if !strings.Contains(got, want) {
			t.Fatalf("zero-differential output %q missing %q", got, want)
		}
	}
}

func TestSpectralSequencePageRejectsNonzeroD2(t *testing.T) {
	_, err := SpectralSequencePageString("[[0,0,1],[1,0,1],[2,0,1]]", "1", "[[2,0,[[1]]],[1,0,[[1]]]]")
	if err == nil {
		t.Fatalf("accepted differentials with nonzero square")
	}
}
