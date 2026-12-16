package polynomial

import (
	"strings"
	"testing"
)

func TestSimplifyTanHalfAngle(t *testing.T) {
	tests := []struct {
		input    string
		variable string
		want     string
	}{
		{
			input:    "(-2)/(tan(x/2)^2+1)",
			variable: "x",
			want:     "-cos(x)",
		},
		{
			input:    "(2)/(tan(x/2)^2+1)",
			variable: "x",
			want:     "cos(x)",
		},
		{
			input:    "log(x)+5",
			variable: "x",
			want:     "log(x)+5",
		},
	}

	for _, tt := range tests {
		got := simplifyTanHalfAngle(tt.input, tt.variable)
		if got != tt.want {
			t.Errorf("simplifyTanHalfAngle(%q, %q) = %q, want %q", tt.input, tt.variable, got, tt.want)
		}
	}
}

func TestSimplifyTanHalfAngle_NoContextFreeNestedRewrites(t *testing.T) {
	got := simplifyTanHalfAngle("(-2)/(tan(x/2)^2+1)+log(-(1+cos(x)))", "x")
	compact := strings.ReplaceAll(got, " ", "")
	if !strings.Contains(compact, "log(-((1+cos(x))))") && !strings.Contains(compact, "log(-(1+cos(x)))") {
		t.Fatalf("expected nested log argument to remain unchanged, got %q", got)
	}
	if !strings.Contains(compact, "-cos(x)") {
		t.Fatalf("expected top-level additive tan-half rewrite to -cos(x), got %q", got)
	}

	got = simplifyTanHalfAngle("1/(-(1+cos(x)))+(-2)/(tan(x/2)^2+1)", "x")
	compact = strings.ReplaceAll(got, " ", "")
	if !strings.Contains(compact, "1/(-(1+cos(x)))") && !strings.Contains(compact, "1/(-((1+cos(x))))") {
		t.Fatalf("expected denominator context to remain unchanged, got %q", got)
	}
	if !strings.Contains(compact, "-cos(x)") {
		t.Fatalf("expected top-level additive tan-half rewrite to -cos(x), got %q", got)
	}

	got = simplifyTanHalfAngle("(-(1+cos(x)))*y+(-2)/(tan(x/2)^2+1)", "x")
	compact = strings.ReplaceAll(got, " ", "")
	if !strings.Contains(compact, "1+cos(x)") {
		t.Fatalf("expected product context to remain unchanged, got %q", got)
	}
}
