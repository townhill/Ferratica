package polynomial

import (
	"strings"
	"testing"
)

func TestQuadraticDynamicsNormalFormAndEscapeRadius(t *testing.T) {
	got, err := QuadraticNormalFormString("1", "0", "c", "z")
	if err != nil {
		t.Fatalf("QuadraticNormalFormString returned error: %v", err)
	}
	for _, want := range []string{"normal_form = w^2 + c", "conjugacy = w", "inverse = z"} {
		if !strings.Contains(got, want) {
			t.Fatalf("QuadraticNormalFormString output %q missing %q", got, want)
		}
	}

	got, err = EscapeRadiusString("c")
	if err != nil {
		t.Fatalf("EscapeRadiusString returned error: %v", err)
	}
	for _, want := range []string{"1/2", "abs(c)"} {
		if !strings.Contains(got, want) {
			t.Fatalf("EscapeRadiusString output %q missing %q", got, want)
		}
	}
}

func TestQuadraticDynamicsOrbitAndCycleData(t *testing.T) {
	got, err := OrbitString("z^2-1", "0", "4", "z")
	if err != nil {
		t.Fatalf("OrbitString returned error: %v", err)
	}
	if got != "[0, -1, 0, -1, 0]" {
		t.Fatalf("OrbitString = %q, want %q", got, "[0, -1, 0, -1, 0]")
	}

	got, err = IterateString("z^2-1", "0", "3", "z")
	if err != nil {
		t.Fatalf("IterateString returned error: %v", err)
	}
	if got != "-1" {
		t.Fatalf("IterateString = %q, want %q", got, "-1")
	}

	got, err = FixedPointsString("z^2-1", "z")
	if err != nil {
		t.Fatalf("FixedPointsString returned error: %v", err)
	}
	if !strings.Contains(got, "fixed_points = [") || !strings.Contains(got, "sqrt(5)") {
		t.Fatalf("unexpected FixedPointsString output: %q", got)
	}

	got, err = PeriodicPointsString("z^2-1", "z", "2")
	if err != nil {
		t.Fatalf("PeriodicPointsString returned error: %v", err)
	}
	if got != "periodic_points = [0, -1]" {
		t.Fatalf("PeriodicPointsString = %q, want %q", got, "periodic_points = [0, -1]")
	}

	got, err = CycleMultiplierString("z^2-1", "0", "2", "z")
	if err != nil {
		t.Fatalf("CycleMultiplierString returned error: %v", err)
	}
	if got != "multiplier = 0" {
		t.Fatalf("CycleMultiplierString = %q, want %q", got, "multiplier = 0")
	}

	got, err = CycleTypeString("z^2-1", "0", "2", "z")
	if err != nil {
		t.Fatalf("CycleTypeString returned error: %v", err)
	}
	for _, want := range []string{"cycle_type = attracting", "multiplier = 0"} {
		if !strings.Contains(got, want) {
			t.Fatalf("CycleTypeString output %q missing %q", got, want)
		}
	}
}

func TestQuadraticDynamicsMandelbrotAndJuliaDiagnostics(t *testing.T) {
	got, err := MandelbrotEscapeTimeString("1", "10")
	if err != nil {
		t.Fatalf("MandelbrotEscapeTimeString returned error: %v", err)
	}
	if got != "escape_time = 3" {
		t.Fatalf("MandelbrotEscapeTimeString = %q, want %q", got, "escape_time = 3")
	}

	got, err = MandelbrotMemberString("0", "10")
	if err != nil {
		t.Fatalf("MandelbrotMemberString returned error: %v", err)
	}
	for _, want := range []string{"member = bounded through 10 steps", "escape_time = >10"} {
		if !strings.Contains(got, want) {
			t.Fatalf("MandelbrotMemberString output %q missing %q", got, want)
		}
	}

	got, err = JuliaOrbitString("-1", "0", "4")
	if err != nil {
		t.Fatalf("JuliaOrbitString returned error: %v", err)
	}
	if got != "[0, -1, 0, -1, 0]" {
		t.Fatalf("JuliaOrbitString = %q, want %q", got, "[0, -1, 0, -1, 0]")
	}

	got, err = JuliaBackwardIteratesString("-1", "0", "2")
	if err != nil {
		t.Fatalf("JuliaBackwardIteratesString returned error: %v", err)
	}
	for _, want := range []string{"level_0 = [0]", "level_1 = [1, -1]"} {
		if !strings.Contains(got, want) {
			t.Fatalf("JuliaBackwardIteratesString output %q missing %q", got, want)
		}
	}
}
