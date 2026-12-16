package polynomial

import (
	"strings"
	"testing"
)

func TestCodingTheoryWeightDistanceAndEncoding(t *testing.T) {
	if got, err := HammingWeightString("[1,0,2,0]", "3"); err != nil || got != "2" {
		t.Fatalf("HammingWeightString returned %q, %v; want 2", got, err)
	}
	if got, err := HammingDistanceString("[1,0,1]", "[0,0,1]", "2"); err != nil || got != "1" {
		t.Fatalf("HammingDistanceString returned %q, %v; want 1", got, err)
	}
	if got, err := LinearCodeEncodeString("[[1,0,1],[0,1,1]]", "[1,1]", "2"); err != nil || got != "[1, 1, 0]" {
		t.Fatalf("LinearCodeEncodeString returned %q, %v; want [1, 1, 0]", got, err)
	}
}

func TestLinearCodeDataString(t *testing.T) {
	got, err := LinearCodeDataString("[[1,0,1],[0,1,1]]", "2")
	if err != nil {
		t.Fatalf("LinearCodeDataString returned error: %v", err)
	}
	for _, want := range []string{
		"field = GF(2)",
		"length_n = 3",
		"dimension_k = 2",
		"parity_check_matrix = [[1, 1, 1]]",
		"code_size = 4",
		"minimum_distance = 2",
	} {
		if !strings.Contains(got, want) {
			t.Fatalf("LinearCodeDataString missing %q in %q", want, got)
		}
	}
}

func TestSyndromeDecodeStringHammingSingleError(t *testing.T) {
	H := "[[0,0,0,1,1,1,1],[0,1,1,0,0,1,1],[1,0,1,0,1,0,1]]"
	got, err := SyndromeDecodeString(H, "[1,0,0,0,0,0,0]", "2", "1")
	if err != nil {
		t.Fatalf("SyndromeDecodeString returned error: %v", err)
	}
	for _, want := range []string{
		"syndrome = [0, 0, 1]",
		"decoded = true",
		"error_weight = 1",
		"error_vector = [1, 0, 0, 0, 0, 0, 0]",
		"corrected = [0, 0, 0, 0, 0, 0, 0]",
	} {
		if !strings.Contains(got, want) {
			t.Fatalf("SyndromeDecodeString missing %q in %q", want, got)
		}
	}
}

func TestHammingReedSolomonAndBCHData(t *testing.T) {
	hamming, err := HammingCodeDataString("3", "2")
	if err != nil {
		t.Fatalf("HammingCodeDataString returned error: %v", err)
	}
	for _, want := range []string{
		"type = q-ary Hamming code",
		"length_n = 7",
		"dimension_k = 4",
		"minimum_distance = 3",
		"parity_check_matrix = [[0, 0, 0, 1, 1, 1, 1], [0, 1, 1, 0, 0, 1, 1], [1, 0, 1, 0, 1, 0, 1]]",
	} {
		if !strings.Contains(hamming, want) {
			t.Fatalf("HammingCodeDataString missing %q in %q", want, hamming)
		}
	}

	rs, err := ReedSolomonDataString("5", "3", "7")
	if err != nil {
		t.Fatalf("ReedSolomonDataString returned error: %v", err)
	}
	for _, want := range []string{
		"type = Reed-Solomon evaluation code",
		"minimum_distance = 3",
		"mds = true",
		"evaluation_points = [0, 1, 2, 3, 4]",
		"generator_matrix = [[1, 1, 1, 1, 1], [0, 1, 2, 3, 4], [0, 1, 4, 2, 2]]",
	} {
		if !strings.Contains(rs, want) {
			t.Fatalf("ReedSolomonDataString missing %q in %q", want, rs)
		}
	}

	bch, err := BCHCodeDataString("7", "3", "2")
	if err != nil {
		t.Fatalf("BCHCodeDataString returned error: %v", err)
	}
	for _, want := range []string{
		"type = narrow-sense BCH code summary",
		"guaranteed_minimum_distance >= 3",
		"primitive_binary_length = true",
		"extension_degree_m = 3",
		"construction_status = summary_only",
	} {
		if !strings.Contains(bch, want) {
			t.Fatalf("BCHCodeDataString missing %q in %q", want, bch)
		}
	}
}
