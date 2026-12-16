package polynomial

import (
	"strings"
	"testing"
)

func TestAssumptionsDriveSignSensitiveSimplification(t *testing.T) {
	ClearAssumptions()
	t.Cleanup(ClearAssumptions)

	if _, err := AssumeString("x > 0"); err != nil {
		t.Fatalf("AssumeString failed: %v", err)
	}

	got, err := SimplifyString("sqrt(x^2)", "x")
	if err != nil {
		t.Fatalf("SimplifyString sqrt failed: %v", err)
	}
	if got != "x" {
		t.Fatalf("sqrt(x^2) under x>0 = %q, want x", got)
	}

	got, err = SimplifyString("abs(x)", "x")
	if err != nil {
		t.Fatalf("SimplifyString abs failed: %v", err)
	}
	if got != "x" {
		t.Fatalf("abs(x) under x>0 = %q, want x", got)
	}

	got, err = SimplifyString("sgn(x)", "x")
	if err != nil {
		t.Fatalf("SimplifyString sgn failed: %v", err)
	}
	if got != "1" {
		t.Fatalf("sgn(x) under x>0 = %q, want 1", got)
	}
}

func TestAssumptionsHandleNegativeAndReversedRelations(t *testing.T) {
	ClearAssumptions()
	t.Cleanup(ClearAssumptions)

	if _, err := AssumeString("0 > y"); err != nil {
		t.Fatalf("AssumeString failed: %v", err)
	}

	got, err := SimplifyString("sqrt(y^2)", "y")
	if err != nil {
		t.Fatalf("SimplifyString sqrt failed: %v", err)
	}
	if got != "-y" && got != "(-1)*y" {
		t.Fatalf("sqrt(y^2) under y<0 = %q, want -y", got)
	}

	got, err = SimplifyString("sgn(y)", "y")
	if err != nil {
		t.Fatalf("SimplifyString sgn failed: %v", err)
	}
	if got != "-1" {
		t.Fatalf("sgn(y) under y<0 = %q, want -1", got)
	}
}

func TestAssumptionsRegistryFormattingAndConflicts(t *testing.T) {
	ClearAssumptions()
	t.Cleanup(ClearAssumptions)

	if _, err := AssumeString("n", "integer"); err != nil {
		t.Fatalf("AssumeString integer failed: %v", err)
	}
	if _, err := AssumeString("a", "unit_interval"); err != nil {
		t.Fatalf("AssumeString unit_interval failed: %v", err)
	}

	listed := AssumptionsString()
	for _, want := range []string{"a: real, unit_interval", "n: real, integer"} {
		if !strings.Contains(listed, want) {
			t.Fatalf("assumptions listing %q missing %q", listed, want)
		}
	}
	if !assumptionSymbolIsUnitInterval("a") {
		t.Fatalf("unit interval predicate was not recorded")
	}

	if _, err := AssumeString("n < 0"); err != nil {
		t.Fatalf("negative integer assumption should be compatible: %v", err)
	}
	if _, err := AssumeString("n > 0"); err == nil {
		t.Fatalf("expected conflict when adding positive after negative")
	}
}
