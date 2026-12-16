package polynomial

import (
	"strings"
	"testing"
)

func TestCubicalBoundaryInterval(t *testing.T) {
	got, err := CubicalBoundaryString("[[0]]", "1")
	if err != nil {
		t.Fatalf("CubicalBoundaryString returned error: %v", err)
	}
	if got != "[[-1], [1]]" {
		t.Fatalf("boundary = %s, want [[-1], [1]]", got)
	}
}

func TestCubicalHomologyIntervalAndDisconnectedIntervals(t *testing.T) {
	interval, err := CubicalHomologyString("[[0]]", false)
	if err != nil {
		t.Fatalf("CubicalHomologyString interval error: %v", err)
	}
	for _, want := range []string{"cells = [2, 1]", "connected_components = 1", "H_0 = Z", "H_1 = 0"} {
		if !strings.Contains(interval, want) {
			t.Fatalf("interval output %q missing %q", interval, want)
		}
	}

	disconnected, err := CubicalHomologyString("[[0],[2]]", false)
	if err != nil {
		t.Fatalf("CubicalHomologyString disconnected error: %v", err)
	}
	for _, want := range []string{"connected_components = 2", "H_0 = Z^2", "H_1 = 0"} {
		if !strings.Contains(disconnected, want) {
			t.Fatalf("disconnected output %q missing %q", disconnected, want)
		}
	}
}

func TestCubicalHomologyFilledSquareIsContractible(t *testing.T) {
	got, err := CubicalHomologyString("[[0,0]]", false)
	if err != nil {
		t.Fatalf("CubicalHomologyString square error: %v", err)
	}
	for _, want := range []string{"cells = [4, 4, 1]", "connected_components = 1", "H_0 = Z", "H_1 = 0", "H_2 = 0"} {
		if !strings.Contains(got, want) {
			t.Fatalf("square output %q missing %q", got, want)
		}
	}
}

func TestCubicalHomologyPlanarAnnulusHasOneCycle(t *testing.T) {
	ring := "[[0,0],[1,0],[2,0],[0,1],[2,1],[0,2],[1,2],[2,2]]"
	got, err := CubicalHomologyString(ring, false)
	if err != nil {
		t.Fatalf("CubicalHomologyString ring error: %v", err)
	}
	for _, want := range []string{"connected_components = 1", "H_0 = Z", "H_1 = Z", "H_2 = 0"} {
		if !strings.Contains(got, want) {
			t.Fatalf("ring output %q missing %q", got, want)
		}
	}
}

func TestCubicalHomologySingleVoxelIsContractible(t *testing.T) {
	got, err := CubicalHomologyString("[[0,0,0]]", false)
	if err != nil {
		t.Fatalf("CubicalHomologyString voxel error: %v", err)
	}
	for _, want := range []string{"cells = [8, 12, 6, 1]", "connected_components = 1", "H_0 = Z", "H_1 = 0", "H_2 = 0", "H_3 = 0"} {
		if !strings.Contains(got, want) {
			t.Fatalf("voxel output %q missing %q", got, want)
		}
	}
}
