package polynomial

import (
	"strings"
	"testing"
)

func TestEulerPhiString(t *testing.T) {
	got, err := EulerPhiString("36")
	if err != nil {
		t.Fatalf("EulerPhiString returned error: %v", err)
	}
	if got != "12" {
		t.Fatalf("EulerPhiString returned %q, want 12", got)
	}
}

func TestUnitsModString(t *testing.T) {
	got, err := UnitsModString("10")
	if err != nil {
		t.Fatalf("UnitsModString returned error: %v", err)
	}
	if got != "[1, 3, 7, 9]" {
		t.Fatalf("UnitsModString returned %q, want [1, 3, 7, 9]", got)
	}
}

func TestOrderModString(t *testing.T) {
	got, err := OrderModString("3", "7")
	if err != nil {
		t.Fatalf("OrderModString returned error: %v", err)
	}
	if got != "6" {
		t.Fatalf("OrderModString returned %q, want 6", got)
	}

	undefined, err := OrderModString("2", "4")
	if err != nil {
		t.Fatalf("OrderModString returned error for non-unit: %v", err)
	}
	if undefined != "undefined (not a unit modulo 4)" {
		t.Fatalf("OrderModString returned %q, want undefined (not a unit modulo 4)", undefined)
	}
}

func TestIsCyclicUnitGroupString(t *testing.T) {
	got, err := IsCyclicUnitGroupString("14")
	if err != nil {
		t.Fatalf("IsCyclicUnitGroupString returned error: %v", err)
	}
	if got != "true (n = 2*7^1 with odd prime 7)" {
		t.Fatalf("IsCyclicUnitGroupString returned %q, want true (n = 2*7^1 with odd prime 7)", got)
	}

	notCyclic, err := IsCyclicUnitGroupString("8")
	if err != nil {
		t.Fatalf("IsCyclicUnitGroupString returned error for non-cyclic case: %v", err)
	}
	if notCyclic != "false (U(n) is cyclic iff n = 1, 2, 4, p^k, or 2*p^k for an odd prime p)" {
		t.Fatalf("IsCyclicUnitGroupString returned %q, want theorem criterion", notCyclic)
	}
}

func TestPrimitiveRootsString(t *testing.T) {
	got, err := PrimitiveRootsString("14")
	if err != nil {
		t.Fatalf("PrimitiveRootsString returned error: %v", err)
	}
	if got != "[3, 5]" {
		t.Fatalf("PrimitiveRootsString returned %q, want [3, 5]", got)
	}

	noRoots, err := PrimitiveRootsString("8")
	if err != nil {
		t.Fatalf("PrimitiveRootsString returned error for non-cyclic case: %v", err)
	}
	if noRoots != "no primitive roots" {
		t.Fatalf("PrimitiveRootsString returned %q, want no primitive roots", noRoots)
	}
}

func TestUnitsModString_OmitsLargeEnumeration(t *testing.T) {
	got, err := UnitsModString("541")
	if err != nil {
		t.Fatalf("UnitsModString returned error for large unit group: %v", err)
	}
	if !strings.Contains(got, "unit list omitted") {
		t.Fatalf("UnitsModString returned %q, want omission notice", got)
	}
	if !strings.Contains(got, "count=540") {
		t.Fatalf("UnitsModString returned %q, want exact count", got)
	}
}

func TestPrimitiveRootsString_OmitsLargeEnumeration(t *testing.T) {
	got, err := PrimitiveRootsString("2003")
	if err != nil {
		t.Fatalf("PrimitiveRootsString returned error for large cyclic unit group: %v", err)
	}
	if !strings.Contains(got, "primitive root list omitted") {
		t.Fatalf("PrimitiveRootsString returned %q, want omission notice", got)
	}
	if !strings.Contains(got, "count=720") {
		t.Fatalf("PrimitiveRootsString returned %q, want exact primitive root count", got)
	}
}
