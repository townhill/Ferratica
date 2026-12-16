package polynomial

import (
	"strings"
	"testing"
)

func TestMobiusString_CoreFamilies(t *testing.T) {
	got, err := MobiusString("0", "1", "1", "0", "z")
	if err != nil {
		t.Fatalf("MobiusString returned error: %v", err)
	}
	assertComplexTextEqual(t, got, "1/z")

	got, err = MobiusString("0", "1", "1", "0", "0")
	if err != nil {
		t.Fatalf("MobiusString at pole returned error: %v", err)
	}
	if got != "inf" {
		t.Fatalf("MobiusString(..., 0) = %q, want inf", got)
	}

	got, err = MobiusInverseString("0", "1", "1", "0", "2")
	if err != nil {
		t.Fatalf("MobiusInverseString returned error: %v", err)
	}
	assertComplexTextEqual(t, got, "1/2")
}

func TestCrossRatioAndMobiusFromPoints(t *testing.T) {
	got, err := CrossRatioString("0", "1", "2", "inf")
	if err != nil {
		t.Fatalf("CrossRatioString returned error: %v", err)
	}
	assertComplexTextEqual(t, got, "2")

	got, err = MobiusFromPointsString("0", "1", "inf", "2", "3", "inf", "z")
	if err != nil {
		t.Fatalf("MobiusFromPointsString returned error: %v", err)
	}
	assertComplexTextEqual(t, got, "z+2")
}

func TestMobiusComposeAndFixedPoints(t *testing.T) {
	got, err := MobiusComposeString("0", "1", "1", "0", "1", "1", "0", "1", "z")
	if err != nil {
		t.Fatalf("MobiusComposeString returned error: %v", err)
	}
	lines := strings.Split(got, "\n")
	if len(lines) == 0 {
		t.Fatalf("MobiusComposeString returned empty output")
	}
	last := lines[len(lines)-1]
	if !strings.HasPrefix(last, "mobius = ") {
		t.Fatalf("unexpected compose output %q", got)
	}
	assertComplexTextEqual(t, strings.TrimPrefix(last, "mobius = "), "1/(z+1)")

	got, err = MobiusFixedPointsString("0", "1", "1", "0")
	if err != nil {
		t.Fatalf("MobiusFixedPointsString returned error: %v", err)
	}
	if got != "fixed_points = [1, -1]" {
		t.Fatalf("MobiusFixedPointsString = %q, want %q", got, "fixed_points = [1, -1]")
	}
}

func TestMobiusGeneralizedCircleImages(t *testing.T) {
	got, err := CircleImageString("0", "1", "1", "0", "0", "1")
	if err != nil {
		t.Fatalf("CircleImageString(unit circle) returned error: %v", err)
	}
	for _, want := range []string{"type = circle", "center = 0", "radius = 1"} {
		if !strings.Contains(got, want) {
			t.Fatalf("CircleImageString(unit circle) output %q missing %q", got, want)
		}
	}

	got, err = CircleImageString("0", "1", "1", "0", "1", "1")
	if err != nil {
		t.Fatalf("CircleImageString(circle through origin) returned error: %v", err)
	}
	for _, want := range []string{"type = line", "equation = x", "1/2"} {
		if !strings.Contains(got, want) {
			t.Fatalf("CircleImageString(circle through origin) output %q missing %q", got, want)
		}
	}

	got, err = LineImageString("0", "1", "1", "0", "1+i", "1-i")
	if err != nil {
		t.Fatalf("LineImageString returned error: %v", err)
	}
	for _, want := range []string{"type = circle", "center = 1/2", "radius = 1/2"} {
		if !strings.Contains(got, want) {
			t.Fatalf("LineImageString output %q missing %q", got, want)
		}
	}
}
