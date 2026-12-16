package polynomial

import (
	"strings"
	"testing"
)

func assertTrigIdentityEquivalent(t *testing.T, got, want, variable string) {
	t.Helper()
	diff, err := SimplifyString("(("+got+")-("+want+"))", variable)
	if err != nil {
		t.Fatalf("failed to compare %q and %q: %v", got, want, err)
	}
	if strings.TrimSpace(diff) != "0" {
		t.Fatalf("expected %q equivalent to %q, diff %q", got, want, diff)
	}
}

func TestTrigExpandString(t *testing.T) {
	cases := []struct {
		expr string
		want string
	}{
		{"sin(x+y)", "sin(x)*cos(y) + cos(x)*sin(y)"},
		{"cos(x-y)", "cos(x)*cos(y) + sin(x)*sin(y)"},
		{"sin(2*x)", "2*sin(x)*cos(x)"},
		{"sin(x)^2", "(1-cos(2*x))/2"},
	}

	for _, tc := range cases {
		got, err := TrigExpandString(tc.expr, "x")
		if err != nil {
			t.Fatalf("TrigExpandString(%q) returned error: %v", tc.expr, err)
		}
		assertTrigIdentityEquivalent(t, got, tc.want, "x")
	}
}

func TestTrigSimplifyString(t *testing.T) {
	cases := []struct {
		expr string
		want string
	}{
		{"sin(x)^2 + cos(x)^2", "1"},
		{"cos(x)^2 - sin(x)^2", "cos(2*x)"},
		{"sin(x)*cos(y) + cos(x)*sin(y)", "sin(x+y)"},
		{"(1-cos(2*x))/2", "sin(x)^2"},
		{"(sin(x+y)+sin(x-y))/2", "sin(x)*cos(y)"},
	}

	for _, tc := range cases {
		got, err := TrigSimplifyString(tc.expr, "x")
		if err != nil {
			t.Fatalf("TrigSimplifyString(%q) returned error: %v", tc.expr, err)
		}
		assertTrigIdentityEquivalent(t, got, tc.want, "x")
	}
}

func TestTrigSimplifyString_SecantIdentity(t *testing.T) {
	got, err := TrigSimplifyString("1 + tan(x)^2", "x")
	if err != nil {
		t.Fatalf("TrigSimplifyString returned error: %v", err)
	}
	trimmed := strings.ReplaceAll(got, " ", "")
	if trimmed != "sec(x)^2" {
		t.Fatalf("expected sec(x)^2, got %q", got)
	}
}
