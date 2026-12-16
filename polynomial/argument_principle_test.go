package polynomial

import (
	"strings"
	"testing"
)

func TestCountZerosDiskString_PolynomialFamilies(t *testing.T) {
	tests := []struct {
		expr   string
		center string
		radius string
		want   string
	}{
		{expr: "z^3-z^2", center: "0", radius: "2", want: "3"},
		{expr: "z^3-z^2", center: "0", radius: "1/2", want: "2"},
		{expr: "z^2+1", center: "0", radius: "2", want: "2"},
		{expr: "z^2+1", center: "0", radius: "1/2", want: "0"},
	}
	for _, tc := range tests {
		got, err := CountZerosDiskString(tc.expr, "z", tc.center, tc.radius)
		if err != nil {
			t.Fatalf("CountZerosDiskString(%q) returned error: %v", tc.expr, err)
		}
		if got != tc.want {
			t.Fatalf("CountZerosDiskString(%q, z, %s, %s) = %q, want %q", tc.expr, tc.center, tc.radius, got, tc.want)
		}
	}
}

func TestCountZerosDiskString_RejectsInteriorPole(t *testing.T) {
	_, err := CountZerosDiskString("1/(z-1)", "z", "0", "2")
	if err == nil || !strings.Contains(err.Error(), "analytic on the closed disk") {
		t.Fatalf("expected analytic-disk rejection, got %v", err)
	}
}

func TestArgumentPrincipleString_MeromorphicDisk(t *testing.T) {
	got, err := ArgumentPrincipleString("(z^2)/(z-2)", "z", "0", "3")
	if err != nil {
		t.Fatalf("ArgumentPrincipleString returned error: %v", err)
	}
	for _, want := range []string{"zeros = 2", "poles = 1", "winding = 1"} {
		if !strings.Contains(got, want) {
			t.Fatalf("ArgumentPrincipleString output %q missing %q", got, want)
		}
	}
}

func TestWindingNumberString_CircleAndImagePath(t *testing.T) {
	got, err := WindingNumberString("circle_path(0,2)", "t", "0")
	if err != nil {
		t.Fatalf("WindingNumberString(circle) returned error: %v", err)
	}
	if got != "1" {
		t.Fatalf("WindingNumberString(circle_path(0,2), t, 0) = %q, want 1", got)
	}

	got, err = WindingNumberString("circle_path(0,2)", "t", "3")
	if err != nil {
		t.Fatalf("WindingNumberString(circle outside) returned error: %v", err)
	}
	if got != "0" {
		t.Fatalf("WindingNumberString(circle_path(0,2), t, 3) = %q, want 0", got)
	}

	got, err = WindingNumberString("image_path(z^3-z^2, circle_path(0,2), z, t)", "t", "0")
	if err != nil {
		t.Fatalf("WindingNumberString(image_path) returned error: %v", err)
	}
	if got != "3" {
		t.Fatalf("WindingNumberString(image_path(...), t, 0) = %q, want 3", got)
	}
}
