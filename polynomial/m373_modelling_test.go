package polynomial

import (
	"strings"
	"testing"
)

func TestM373ModellingStationaryAndNormalEquations(t *testing.T) {
	stat, err := StationaryPointClassifyString("x^2+y^2", "0", "0", 6)
	if err != nil {
		t.Fatalf("StationaryPointClassifyString returned error: %v", err)
	}
	if !strings.Contains(stat, "classification = local_minimum") {
		t.Fatalf("unexpected stationary output: %s", stat)
	}

	normal, err := NormalEquationsDataString("[0,1,2]", "[1,2,5]", "1", 6)
	if err != nil {
		t.Fatalf("NormalEquationsDataString returned error: %v", err)
	}
	for _, want := range []string{"normal_matrix = [[3, 3], [3, 5]]", "normal_rhs = [8, 12]"} {
		if !strings.Contains(normal, want) {
			t.Fatalf("normal-equation output missing %q: %s", want, normal)
		}
	}
}

func TestM373ModellingSensitivityDimensionsAndInventory(t *testing.T) {
	sens, err := ModelSensitivityDataString("x^2", "10", "0.1", 6)
	if err != nil {
		t.Fatalf("ModelSensitivityDataString returned error: %v", err)
	}
	if !strings.Contains(sens, "observed_amplification") {
		t.Fatalf("unexpected sensitivity output: %s", sens)
	}

	dim, err := DimensionalConsistencyDataString("L/T", "L*T^-1")
	if err != nil {
		t.Fatalf("DimensionalConsistencyDataString returned error: %v", err)
	}
	if !strings.Contains(dim, "consistent = true") {
		t.Fatalf("unexpected dimension output: %s", dim)
	}

	eoq, err := InventoryEOQDataString("1000", "50", "2", 6)
	if err != nil {
		t.Fatalf("InventoryEOQDataString returned error: %v", err)
	}
	if !strings.Contains(eoq, "economic_order_quantity = 223.606798") {
		t.Fatalf("unexpected EOQ output: %s", eoq)
	}
}
