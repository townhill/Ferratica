package polynomial

import (
	"strings"
	"testing"
)

func TestSpatialDispersionStatisticSourceExample(t *testing.T) {
	stat, err := SpatialDispersionStatisticString("[9,7,10,9]")
	if err != nil {
		t.Fatalf("SpatialDispersionStatisticString returned error: %v", err)
	}
	if stat != "19/35" {
		t.Fatalf("unexpected statistic: got %q, want 19/35", stat)
	}

	out, err := SpatialDispersionTestString("[9,7,10,9]", "27/125", "187/20")
	if err != nil {
		t.Fatalf("SpatialDispersionTestString returned error: %v", err)
	}
	for _, want := range []string{
		"T = 19/35",
		"null_distribution = chi_square(3)",
		"valid_conditions = true",
		"decision = do_not_reject_randomness",
	} {
		if !strings.Contains(out, want) {
			t.Fatalf("output %q missing %q", out, want)
		}
	}
}

func TestSpatialDispersionTestRejectsClusteredTail(t *testing.T) {
	out, err := SpatialDispersionTestString("[0,0,0,30]", "1/10", "10")
	if err != nil {
		t.Fatalf("SpatialDispersionTestString returned error: %v", err)
	}
	for _, want := range []string{
		"T = 90",
		"valid_conditions = true",
		"decision = reject_randomness_clustered",
	} {
		if !strings.Contains(out, want) {
			t.Fatalf("output %q missing %q", out, want)
		}
	}
}

func TestSpatialDispersionValidationFailures(t *testing.T) {
	if _, err := SpatialDispersionStatisticString("[1]"); err == nil {
		t.Fatalf("expected singleton count list to fail")
	}
	if _, err := SpatialDispersionStatisticString("[0,0]"); err == nil {
		t.Fatalf("expected zero total count to fail")
	}

	out, err := SpatialDispersionTestString("[1,2,3]")
	if err != nil {
		t.Fatalf("SpatialDispersionTestString returned error: %v", err)
	}
	if !strings.Contains(out, "valid_conditions = false") {
		t.Fatalf("expected invalid asymptotic conditions, got %q", out)
	}
}

func TestHopkinsStatisticSourceExample(t *testing.T) {
	r := "[14/10,4/10,15/10,9/10,12/10,8/10]"
	s := "[2,13/10,23/10,33/10,15/10,2]"
	stat, err := HopkinsStatisticString(r, s)
	if err != nil {
		t.Fatalf("HopkinsStatisticString returned error: %v", err)
	}
	if stat != "363/1406" {
		t.Fatalf("unexpected statistic: got %q, want 363/1406", stat)
	}

	out, err := HopkinsTestString(r, s, "61/200", "3277/1000")
	if err != nil {
		t.Fatalf("HopkinsTestString returned error: %v", err)
	}
	for _, want := range []string{
		"H = 363/1406",
		"sum_R_i_squared = 363/50",
		"sum_S_i_squared = 703/25",
		"null_distribution = F(12,12)",
		"decision = reject_randomness_regular",
	} {
		if !strings.Contains(out, want) {
			t.Fatalf("output %q missing %q", out, want)
		}
	}
}

func TestHopkinsTestRejectsClusteredTail(t *testing.T) {
	out, err := HopkinsTestString("[3,4]", "[1,1]", "1/3", "3")
	if err != nil {
		t.Fatalf("HopkinsTestString returned error: %v", err)
	}
	for _, want := range []string{
		"H = 25/2",
		"null_distribution = F(4,4)",
		"decision = reject_randomness_clustered",
	} {
		if !strings.Contains(out, want) {
			t.Fatalf("output %q missing %q", out, want)
		}
	}
}

func TestHopkinsValidationFailures(t *testing.T) {
	if _, err := HopkinsStatisticString("[1,2]", "[1]"); err == nil {
		t.Fatalf("expected mismatched samples to fail")
	}
	if _, err := HopkinsStatisticString("[1]", "[0]"); err == nil {
		t.Fatalf("expected zero S-distance denominator to fail")
	}
	if _, err := HopkinsTestString("[1]", "[1]", "3", "1"); err == nil {
		t.Fatalf("expected reversed critical values to fail")
	}
}
