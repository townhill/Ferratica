package polynomial

import "strings"
import "testing"

func TestComplexPathStrings_StandardParametrizations(t *testing.T) {
	lineRaw, err := LinePathString("-2", "i")
	line := mustPath(t, lineRaw, err)
	segmentRaw, err := SegmentPathString("1", "1+i")
	segment := mustPath(t, segmentRaw, err)
	circleRaw, err := CirclePathString("1+i", "2")
	circle := mustPath(t, circleRaw, err)
	ellipseRaw, err := EllipsePathString("2", "5")
	ellipse := mustPath(t, ellipseRaw, err)
	parabolaRaw, err := ParabolaPathString("1")
	parabola := mustPath(t, parabolaRaw, err)
	hyperbolaRaw, err := HyperbolaPathString("2", "3")
	hyperbola := mustPath(t, hyperbolaRaw, err)

	cases := []struct {
		name     string
		got      string
		contains []string
	}{
		{name: "Line", got: line, contains: []string{"gamma(t)", "(1 - t)*(-2)", "t*i", "t in R"}},
		{name: "Segment", got: segment, contains: []string{"gamma(t)", "t in [0,1]"}},
		{name: "Circle", got: circle, contains: []string{"1 + i", "2*(cos(t) + i*sin(t))", "t in [0,2*pi]"}},
		{name: "Ellipse", got: ellipse, contains: []string{"2*cos(t)", "5*sin(t)", "t in [0,2*pi]"}},
		{name: "Parabola", got: parabola, contains: []string{"t^2", "2*i*t", "t in R"}},
		{name: "Hyperbola", got: hyperbola, contains: []string{"2*cosh(t)", "3*sinh(t)", "t in R"}},
	}
	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			for _, want := range tc.contains {
				if !strings.Contains(tc.got, want) {
					t.Fatalf("%s: output %q missing %q", tc.name, tc.got, want)
				}
			}
		})
	}
}

func TestImagePathString_ComposesAndSplitsRealImag(t *testing.T) {
	got, err := ImagePathString("z^2", "cos(t)+i*sin(t)", "z", "t")
	if err != nil {
		t.Fatalf("unexpected image path error: %v", err)
	}
	for _, want := range []string{
		"gamma(t) = cos(t) + i*sin(t)",
		"w(t) = (cos(t) + i*sin(t))^2",
		"u(t) = cos(2*t)",
		"v(t) = sin(2*t)",
	} {
		if !strings.Contains(got, want) {
			t.Fatalf("image path output %q missing %q", got, want)
		}
	}
}

func mustPath(t *testing.T, got string, err error) string {
	t.Helper()
	if err != nil {
		t.Fatalf("unexpected path error: %v", err)
	}
	return got
}
