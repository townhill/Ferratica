package polynomial

import (
	"strings"
	"testing"
)

func TestGraphMatricesAndComponents(t *testing.T) {
	data, err := GraphDataString("[(a,b),(b,c),(d,e)]")
	if err != nil {
		t.Fatalf("GraphDataString returned error: %v", err)
	}
	for _, want := range []string{"vertices=[a, b, c, d, e]", "edge_count=3", "component_count=2"} {
		if !strings.Contains(data, want) {
			t.Fatalf("GraphDataString returned %q, missing %q", data, want)
		}
	}

	adj, err := GraphAdjacencyMatrixString("[a,b,c]", "[(a,b),(b,c)]")
	if err != nil {
		t.Fatalf("GraphAdjacencyMatrixString returned error: %v", err)
	}
	if adj != "[[0, 1, 0], [1, 0, 1], [0, 1, 0]]" {
		t.Fatalf("GraphAdjacencyMatrixString returned %q", adj)
	}

	components, err := GraphComponentsString("[(a,b),(c,d)]")
	if err != nil {
		t.Fatalf("GraphComponentsString returned error: %v", err)
	}
	if components != "[[a, b], [c, d]]" {
		t.Fatalf("GraphComponentsString returned %q", components)
	}
}

func TestGraphTraversalAndShortestPath(t *testing.T) {
	edges := "[(a,b),(a,c),(b,d),(c,d)]"
	bfs, err := GraphBFSString(edges, "a")
	if err != nil {
		t.Fatalf("GraphBFSString returned error: %v", err)
	}
	if bfs != "[a, b, c, d]" {
		t.Fatalf("GraphBFSString returned %q", bfs)
	}

	dfs, err := GraphDFSString(edges, "a")
	if err != nil {
		t.Fatalf("GraphDFSString returned error: %v", err)
	}
	if dfs != "[a, b, d, c]" {
		t.Fatalf("GraphDFSString returned %q", dfs)
	}

	path, err := GraphShortestPathString(edges, "a", "d")
	if err != nil {
		t.Fatalf("GraphShortestPathString returned error: %v", err)
	}
	if path != "distance=2; path=[a, b, d]" {
		t.Fatalf("GraphShortestPathString returned %q", path)
	}
}

func TestGraphMSTChromaticMatchingAndFlow(t *testing.T) {
	mst, err := GraphMSTString("[a,b,c,d]", "[(a,b,1),(b,c,2),(a,c,4),(c,d,3),(b,d,5)]")
	if err != nil {
		t.Fatalf("GraphMSTString returned error: %v", err)
	}
	wantMST := "weight=6; edges=[(a, b, 1), (b, c, 2), (c, d, 3)]"
	if mst != wantMST {
		t.Fatalf("GraphMSTString returned %q, want %q", mst, wantMST)
	}

	chromatic, err := GraphChromaticNumberString("[(a,b),(b,c),(a,c)]")
	if err != nil {
		t.Fatalf("GraphChromaticNumberString returned error: %v", err)
	}
	if !strings.Contains(chromatic, "chromatic_number=3") {
		t.Fatalf("GraphChromaticNumberString returned %q", chromatic)
	}

	matching, err := GraphMaxMatchingString("[(a,b),(b,c),(c,d)]")
	if err != nil {
		t.Fatalf("GraphMaxMatchingString returned error: %v", err)
	}
	if matching != "size=2; edges=[(a, b), (c, d)]" {
		t.Fatalf("GraphMaxMatchingString returned %q", matching)
	}

	flow, err := GraphMaxFlowString("[s,a,b,t]", "[(s,a,3),(s,b,2),(a,t,2),(b,t,4)]", "s", "t")
	if err != nil {
		t.Fatalf("GraphMaxFlowString returned error: %v", err)
	}
	for _, want := range []string{"max_flow=4", "(a, t, 2)", "(s, b, 2)"} {
		if !strings.Contains(flow, want) {
			t.Fatalf("GraphMaxFlowString returned %q, missing %q", flow, want)
		}
	}
}
