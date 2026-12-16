package polynomial

import (
	"strings"
	"testing"
)

func TestChainMapValidateIdentityInterval(t *testing.T) {
	got, err := ChainMapValidateString("[[[-1],[1]]]", "[[[-1],[1]]]", "[[[1,0],[0,1]], [[1]]]")
	if err != nil {
		t.Fatalf("ChainMapValidateString returned error: %v", err)
	}
	for _, want := range []string{"chain_map = verified", "source_chain_ranks = [2, 1]", "target_chain_ranks = [2, 1]"} {
		if !strings.Contains(got, want) {
			t.Fatalf("chain-map output %q missing %q", got, want)
		}
	}
}

func TestChainMapValidateRejectsNonCommutingSquare(t *testing.T) {
	_, err := ChainMapValidateString("[[[-1],[1]]]", "[[[-1],[1]]]", "[[[1,0],[0,1]], [[2]]]")
	if err == nil {
		t.Fatalf("accepted a non-chain-map degree-1 scaling on the interval")
	}
}

func TestInducedHomologyMapCircleDegreeTwo(t *testing.T) {
	got, err := InducedHomologyMapString("[[[0]]]", "[[[0]]]", "[[[1]], [[2]]]")
	if err != nil {
		t.Fatalf("InducedHomologyMapString returned error: %v", err)
	}
	for _, want := range []string{"H_0_map = [[1]]", "H_1_source = Z", "H_1_target = Z", "H_1_map = [[2]]"} {
		if !strings.Contains(got, want) {
			t.Fatalf("induced-map output %q missing %q", got, want)
		}
	}
}

func TestInducedHomologyMapTorsionPresentation(t *testing.T) {
	got, err := InducedHomologyMapString("[[[0]], [[2]]]", "[[[0]], [[2]]]", "[[[1]], [[1]], [[1]]]")
	if err != nil {
		t.Fatalf("InducedHomologyMapString returned error: %v", err)
	}
	for _, want := range []string{"H_1_source = Z/2Z", "H_1_target = Z/2Z", "H_1_source_relations = [[2]]", "H_1_map = [[1]]"} {
		if !strings.Contains(got, want) {
			t.Fatalf("torsion induced-map output %q missing %q", got, want)
		}
	}
}

func TestChainHomotopyValidateIntervalIdentityToConstant(t *testing.T) {
	got, err := ChainHomotopyValidateString(
		"[[[-1],[1]]]",
		"[[[-1],[1]]]",
		"[[[1,0],[0,1]], [[1]]]",
		"[[[1,1],[0,0]], [[0]]]",
		"[[[0,1]]]",
	)
	if err != nil {
		t.Fatalf("ChainHomotopyValidateString returned error: %v", err)
	}
	if !strings.Contains(got, "chain_homotopy = verified") {
		t.Fatalf("chain-homotopy output %q missing verification marker", got)
	}
}
