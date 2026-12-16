package polynomial

import (
	"strings"
	"testing"
)

func TestSimplicialBoundaryEdge(t *testing.T) {
	got, err := SimplicialBoundaryString("[[0,1]]", "1")
	if err != nil {
		t.Fatalf("SimplicialBoundaryString returned error: %v", err)
	}
	if got != "[[-1], [1]]" {
		t.Fatalf("boundary = %s, want [[-1], [1]]", got)
	}
}

func TestSimplicialHomologyCircle(t *testing.T) {
	got, err := SimplicialHomologyString("[[0,1],[1,2],[0,2]]", false)
	if err != nil {
		t.Fatalf("SimplicialHomologyString returned error: %v", err)
	}
	for _, want := range []string{"simplex_counts = [3, 3]", "H_0 = Z", "H_1 = Z"} {
		if !strings.Contains(got, want) {
			t.Fatalf("circle output %q missing %q", got, want)
		}
	}
}

func TestSimplicialHomologyFilledTriangle(t *testing.T) {
	got, err := SimplicialHomologyString("[[0,1,2]]", false)
	if err != nil {
		t.Fatalf("SimplicialHomologyString returned error: %v", err)
	}
	for _, want := range []string{"simplex_counts = [3, 3, 1]", "H_0 = Z", "H_1 = 0", "H_2 = 0"} {
		if !strings.Contains(got, want) {
			t.Fatalf("triangle output %q missing %q", got, want)
		}
	}
}

func TestSimplicialHomologyDisconnectedEdges(t *testing.T) {
	got, err := SimplicialHomologyString("[[0,1],[2,3]]", false)
	if err != nil {
		t.Fatalf("SimplicialHomologyString returned error: %v", err)
	}
	for _, want := range []string{"H_0 = Z^2", "H_1 = 0"} {
		if !strings.Contains(got, want) {
			t.Fatalf("disconnected output %q missing %q", got, want)
		}
	}
}
