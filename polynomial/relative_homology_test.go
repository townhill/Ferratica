package polynomial

import (
	"strings"
	"testing"
)

func TestRelativeChainHomologyIntervalModuloBoundary(t *testing.T) {
	got, err := RelativeChainHomologyString("[[[-1],[1]]]", "[[0,1],[]]", false)
	if err != nil {
		t.Fatalf("RelativeChainHomologyString returned error: %v", err)
	}
	for _, want := range []string{
		"short_exact_chain_sequence = verified",
		"quotient_chain_ranks = [0, 1]",
		"connecting_delta_1 = [[-1], [1]]",
		"relative_H_0 = 0",
		"relative_H_1 = Z",
	} {
		if !strings.Contains(got, want) {
			t.Fatalf("relative interval output %q missing %q", got, want)
		}
	}
}

func TestRelativeSimplicialHomologyDiskBoundary(t *testing.T) {
	got, err := RelativeSimplicialHomologyString("[[0,1,2]]", "[[0,1],[1,2],[0,2]]", false)
	if err != nil {
		t.Fatalf("RelativeSimplicialHomologyString returned error: %v", err)
	}
	for _, want := range []string{
		"X_simplex_counts = [3, 3, 1]",
		"A_simplex_counts = [3, 3]",
		"relative_H_0 = 0",
		"relative_H_1 = 0",
		"relative_H_2 = Z",
	} {
		if !strings.Contains(got, want) {
			t.Fatalf("relative disk output %q missing %q", got, want)
		}
	}
}

func TestRelativeSimplicialRejectsNonSubcomplex(t *testing.T) {
	if _, err := RelativeSimplicialHomologyString("[[0,1]]", "[[0,2]]", false); err == nil {
		t.Fatalf("accepted A with a simplex not in X")
	}
}

func TestMayerVietorisSimplicialCircleCover(t *testing.T) {
	got, err := MayerVietorisSimplicialString("[[0,1],[1,2]]", "[[0,2]]", false)
	if err != nil {
		t.Fatalf("MayerVietorisSimplicialString returned error: %v", err)
	}
	for _, want := range []string{
		"cover_chain_exact = verified",
		"intersection_simplex_counts = [2]",
		"X_simplex_counts = [3, 3]",
		"intersection_H_0 = Z^2",
		"X_H_0 = Z",
		"X_H_1 = Z",
	} {
		if !strings.Contains(got, want) {
			t.Fatalf("Mayer-Vietoris output %q missing %q", got, want)
		}
	}
}

func TestSimplicialHomologyZeroDimensionalComplex(t *testing.T) {
	got, err := SimplicialHomologyString("[[0],[1]]", false)
	if err != nil {
		t.Fatalf("SimplicialHomologyString returned error: %v", err)
	}
	for _, want := range []string{"simplex_counts = [2]", "H_0 = Z^2"} {
		if !strings.Contains(got, want) {
			t.Fatalf("0-dimensional output %q missing %q", got, want)
		}
	}
}
