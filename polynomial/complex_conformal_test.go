package polynomial

import (
	"strings"
	"testing"
)

func TestPathTangentString_RegularCurve(t *testing.T) {
	got, err := PathTangentString("exp(i*t)", "t", "0")
	if err != nil {
		t.Fatalf("PathTangentString error: %v", err)
	}
	if !strings.Contains(got, "gamma'(0) = i") {
		t.Fatalf("expected tangent value in output, got %q", got)
	}
	if !strings.Contains(got, "regular = true") {
		t.Fatalf("expected regular tangent, got %q", got)
	}
}

func TestImageTangentString_ChainRule(t *testing.T) {
	got, err := ImageTangentString("z^2", "exp(i*t)", "z", "t", "0")
	if err != nil {
		t.Fatalf("ImageTangentString error: %v", err)
	}
	for _, want := range []string{
		"gamma(0) =",
		"f'(z) = 2*z",
		"(f∘gamma)'(0) =",
	} {
		if !strings.Contains(got, want) {
			t.Fatalf("expected %q in %q", want, got)
		}
	}
}

func TestPathTangentString_RejectsNonRealParameter(t *testing.T) {
	_, err := PathTangentString("exp(t)", "t", "i")
	if err == nil {
		t.Fatalf("expected path tangent to reject non-real evaluation point")
	}
	if !strings.Contains(err.Error(), "must be real") {
		t.Fatalf("unexpected path tangent error: %v", err)
	}
}

func TestImageTangentString_RejectsNonRealParameter(t *testing.T) {
	_, err := ImageTangentString("z^2", "exp(t)", "z", "t", "i")
	if err == nil {
		t.Fatalf("expected image tangent to reject non-real evaluation point")
	}
	if !strings.Contains(err.Error(), "must be real") {
		t.Fatalf("unexpected image tangent error: %v", err)
	}
}

func TestPathAngleString_ComputesPrincipalAngle(t *testing.T) {
	got, err := PathAngleString("exp(t)+i*(1+3*t)", "(t+2)+i*t^2", "t", "t", "0", "-1")
	if err != nil {
		t.Fatalf("PathAngleString error: %v", err)
	}
	if !strings.Contains(got, "gamma2'(-1) = 1 - (2)*i") {
		t.Fatalf("expected simplified second tangent, got %q", got)
	}
	if !strings.Contains(got, "angle = -3*pi/4") {
		t.Fatalf("expected principal angle -3*pi/4, got %q", got)
	}
}

func TestIsConformalString_TrueAndFalseCases(t *testing.T) {
	tests := []struct {
		expr  string
		point string
		want  string
	}{
		{"z^2", "1+i", "true (holomorphic at 1+i"},
		{"z^2", "0", "false (f'(0) = 0)"},
		{"conjugate(z)", "1+i", "false (contains non-holomorphic operator conjugate)"},
	}
	for _, tt := range tests {
		got, err := IsConformalString(tt.expr, "z", tt.point)
		if err != nil {
			t.Fatalf("%s @ %s: IsConformalString error: %v", tt.expr, tt.point, err)
		}
		if !strings.Contains(got, tt.want) {
			t.Fatalf("%s @ %s: got %q, want substring %q", tt.expr, tt.point, got, tt.want)
		}
	}
}
