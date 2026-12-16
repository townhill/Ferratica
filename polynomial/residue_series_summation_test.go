package polynomial

import (
	"strings"
	"testing"
)

func TestResidueSumString_EvenRationalFamilies(t *testing.T) {
	tests := []struct {
		expr string
		want string
	}{
		{"1/z^2", "pi^2/6"},
		{"1/z^4", "pi^4/90"},
		{"1/(4*z^2-1)", "1/2"},
		{"1/(z^2+1)", "(pi*coth(pi)-1)/2"},
	}
	for _, tt := range tests {
		got, err := ResidueSumString(tt.expr, "z")
		if err != nil {
			t.Fatalf("%s: ResidueSumString returned error: %v", tt.expr, err)
		}
		diff, err := SimplifyString("(("+got+")-("+tt.want+"))", "z")
		if err != nil {
			t.Fatalf("%s: SimplifyString returned error: %v", tt.expr, err)
		}
		if strings.TrimSpace(diff) != "0" {
			t.Fatalf("%s: ResidueSumString = %q, want %q", tt.expr, got, tt.want)
		}
	}
}

func TestResidueSumAltString_EvenRationalFamilies(t *testing.T) {
	tests := []struct {
		expr string
		want string
	}{
		{"1/z^2", "-pi^2/12"},
		{"1/(4*z^2-1)", "1/2 - pi/4"},
		{"1/(z^2+1)", "(pi*csch(pi)-1)/2"},
	}
	for _, tt := range tests {
		got, err := ResidueSumAltString(tt.expr, "z")
		if err != nil {
			t.Fatalf("%s: ResidueSumAltString returned error: %v", tt.expr, err)
		}
		diff, err := SimplifyString("(("+got+")-("+tt.want+"))", "z")
		if err != nil {
			t.Fatalf("%s: SimplifyString returned error: %v", tt.expr, err)
		}
		if strings.TrimSpace(diff) != "0" {
			t.Fatalf("%s: ResidueSumAltString = %q, want %q", tt.expr, got, tt.want)
		}
	}
}

func TestResidueSumString_RejectsUnsupportedFamilies(t *testing.T) {
	_, err := ResidueSumString("1/(z^2-1)", "z")
	if err == nil || !strings.Contains(err.Error(), "nonzero integer poles") {
		t.Fatalf("expected integer-pole rejection, got %v", err)
	}

	_, err = ResidueSumString("z/(z^2+1)^2", "z")
	if err == nil || !strings.Contains(err.Error(), "even rational") {
		t.Fatalf("expected evenness rejection, got %v", err)
	}

	_, err = ResidueSumString("1/(z^2+1)^2", "z")
	if err == nil || !strings.Contains(err.Error(), "simple nonzero poles only") {
		t.Fatalf("expected repeated nonzero pole rejection, got %v", err)
	}
}
