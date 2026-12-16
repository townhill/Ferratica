package polynomial

import (
	"strings"
	"testing"
)

func TestM303Chapter19ConstructibilityToolkit(t *testing.T) {
	if got, err := IsConstructibleNumberString("sqrt(2)"); err != nil || got != "true" {
		t.Fatalf("IsConstructibleNumberString returned %q, %v; want true", got, err)
	}
	if got, err := ConstructibilityObstructionString("cuberoot(2)"); err != nil || !strings.Contains(got, "degree obstruction") {
		t.Fatalf("ConstructibilityObstructionString returned %q, %v; want degree obstruction", got, err)
	}
	if got, err := ClassicalConstructionImpossibleString("cube_duplication"); err != nil || !strings.Contains(got, "degree 3") {
		t.Fatalf("ClassicalConstructionImpossibleString returned %q, %v; want cube obstruction", got, err)
	}
	if got, err := AlgebraicElementDataString("sqrt(2)"); err != nil || !strings.Contains(got, "minimal_polynomial = x^2 - 2") {
		t.Fatalf("AlgebraicElementDataString returned %q, %v; want minimal polynomial", got, err)
	}
}

func TestM303Chapter20EllipticToolkit(t *testing.T) {
	if got, err := EllipticAddString("2", "3", "[1,1]", "[1,1]", "5"); err != nil || got != "[3, 4]" {
		t.Fatalf("EllipticAddString returned %q, %v; want [3, 4]", got, err)
	}
	if got, err := EllipticMulString("2", "3", "2", "[1,1]", "5"); err != nil || got != "[3, 4]" {
		t.Fatalf("EllipticMulString returned %q, %v; want [3, 4]", got, err)
	}
	if got, err := EllipticGroupDataString("2", "3", "5"); err != nil || !strings.Contains(got, "order = ") {
		t.Fatalf("EllipticGroupDataString returned %q, %v; want order data", got, err)
	}
	if got, err := EllipticFindPointString("2", "3", "5"); err != nil || !strings.HasPrefix(got, "[") {
		t.Fatalf("EllipticFindPointString returned %q, %v; want point", got, err)
	}
}

func TestM303Chapter21ConnectednessToolkit(t *testing.T) {
	if got, err := IsConnectedSetString("[0,1]"); err != nil || got != "true" {
		t.Fatalf("IsConnectedSetString returned %q, %v; want true", got, err)
	}
	if got, err := IsConnectedSetString("(0,1) U (2,3)"); err != nil || got != "false" {
		t.Fatalf("IsConnectedSetString returned %q, %v; want false", got, err)
	}
	if got, err := ComponentsString("(0,1) U (2,3)"); err != nil || !strings.Contains(got, "(0, 1)") || !strings.Contains(got, "(2, 3)") {
		t.Fatalf("ComponentsString returned %q, %v; want two components", got, err)
	}
	if got, err := IsTotallyDisconnectedString("{1,2,3}"); err != nil || got != "true" {
		t.Fatalf("IsTotallyDisconnectedString returned %q, %v; want true", got, err)
	}
}

func TestM303Chapter22CompactnessToolkit(t *testing.T) {
	if got, err := IsCompactSetString("[0,1]"); err != nil || got != "true" {
		t.Fatalf("IsCompactSetString returned %q, %v; want true", got, err)
	}
	if got, err := IsCompactSetString("(0,inf)"); err != nil || got != "false" {
		t.Fatalf("IsCompactSetString returned %q, %v; want false for unbounded ray", got, err)
	}
	if got, err := IsTotallyBoundedString("[0,1]"); err != nil || got != "true" {
		t.Fatalf("IsTotallyBoundedString returned %q, %v; want true", got, err)
	}
	if got, err := IsTotallyBoundedString("(-inf,1]"); err != nil || got != "false" {
		t.Fatalf("IsTotallyBoundedString returned %q, %v; want false for unbounded ray", got, err)
	}
	if got, err := IsTotallyBoundedString("[0,1] U (2,inf)"); err != nil || got != "false" {
		t.Fatalf("IsTotallyBoundedString returned %q, %v; want false for unbounded union", got, err)
	}
	if _, err := EpsilonNetString("(0,inf)", "1"); err == nil {
		t.Fatalf("EpsilonNetString accepted an unbounded ray")
	}
	if got, err := LebesgueNumberDataString("[(0,2)]", "[0,1]"); err != nil || !strings.Contains(got, "exists = true") {
		t.Fatalf("LebesgueNumberDataString returned %q, %v; want exists", got, err)
	}
}

func TestM303Chapter23CompletenessToolkit(t *testing.T) {
	if got, err := IsCauchySequenceString("1/n", "n"); err != nil || got != "true" {
		t.Fatalf("IsCauchySequenceString returned %q, %v; want true", got, err)
	}
	if got, err := IsCompleteMetricSpaceString("R"); err != nil || got != "true" {
		t.Fatalf("IsCompleteMetricSpaceString returned %q, %v; want true", got, err)
	}
	if got, err := ContractionRatioString("x/2", "[0,1]"); err != nil || got != "1/2" {
		t.Fatalf("ContractionRatioString returned %q, %v; want 1/2", got, err)
	}
}

func TestM303Chapter24FractalToolkit(t *testing.T) {
	if got, err := HausdorffDistanceString("[0,1]", "[2,3]"); err != nil || got != "2" {
		t.Fatalf("HausdorffDistanceString returned %q, %v; want 2", got, err)
	}
	if got, err := SimilarityDimensionString("[1/3,1/3]"); err != nil || got != "log(2)/log(3)" {
		t.Fatalf("SimilarityDimensionString returned %q, %v; want log(2)/log(3)", got, err)
	}
	if got, err := BoxDimensionDataString("sierpinski"); err != nil || !strings.Contains(got, "log(3)/log(2)") {
		t.Fatalf("BoxDimensionDataString returned %q, %v; want Sierpinski dimension", got, err)
	}
	if got, err := IFSDataString("von_koch"); err != nil || !strings.Contains(got, "maps = 4") {
		t.Fatalf("IFSDataString returned %q, %v; want four maps", got, err)
	}
}
