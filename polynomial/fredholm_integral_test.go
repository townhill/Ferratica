package polynomial

import (
	"strings"
	"testing"
)

func TestFredholmResolventString_SeparableKernel(t *testing.T) {
	got, err := FredholmResolventString("x*t", "x", "t", "0", "1", "lambda")
	if err != nil {
		t.Fatalf("FredholmResolventString returned error: %v", err)
	}
	if !strings.Contains(got, "kernel_type = separable") {
		t.Fatalf("expected separable-kernel classification, got %q", got)
	}
	resolvent := fredholmExtractLineValue(t, got, "reciprocal_kernel = ")
	fredholmAssertEquivalent(t, resolvent, "x*t/(1 - lambda/3)", "z")
	if !strings.Contains(got, "poles = [3]") {
		t.Fatalf("expected pole diagnostic in %q", got)
	}
}

func TestFredholmSolveString_SeparableKernel(t *testing.T) {
	got, err := FredholmSolveString("x*t", "1", "x", "0", "1", "lambda")
	if err != nil {
		t.Fatalf("FredholmSolveString returned error: %v", err)
	}
	solution := fredholmExtractLineValue(t, got, "solution = ")
	fredholmAssertEquivalent(t, solution, "1 + (lambda*x/2)/(1 - lambda/3)", "z")
	if !strings.Contains(got, "forcing_projection = 1/2") {
		t.Fatalf("expected forcing projection in %q", got)
	}
}

func TestFredholmResolventString_TruncatedGeneralKernel(t *testing.T) {
	got, err := FredholmResolventString("x + t", "x", "t", "0", "1", "lambda", "2")
	if err != nil {
		t.Fatalf("FredholmResolventString truncation returned error: %v", err)
	}
	for _, want := range []string{
		"kernel_type = general",
		"truncation_order = 2",
		"K_2(x, t) =",
		"int(",
		"reciprocal_kernel_truncation =",
	} {
		if !strings.Contains(got, want) {
			t.Fatalf("expected %q in %q", want, got)
		}
	}
}

func TestFredholmResolventString_NonseparableNeedsOrder(t *testing.T) {
	if _, err := FredholmResolventString("x + t", "x", "t", "0", "1", "lambda"); err == nil {
		t.Fatalf("expected missing-order error for nonseparable kernel")
	}
}

func fredholmExtractLineValue(t *testing.T, block, prefix string) string {
	t.Helper()
	for _, line := range strings.Split(block, "\n") {
		if strings.HasPrefix(line, prefix) {
			return strings.TrimSpace(strings.TrimPrefix(line, prefix))
		}
	}
	t.Fatalf("missing line with prefix %q in %q", prefix, block)
	return ""
}

func fredholmAssertEquivalent(t *testing.T, got, want, variable string) {
	t.Helper()
	diff, err := SimplifyString("(("+got+")-("+want+"))", variable)
	if err != nil {
		t.Fatalf("SimplifyString failed while comparing %q and %q: %v", got, want, err)
	}
	if strings.TrimSpace(diff) != "0" {
		t.Fatalf("expressions differ: got %q want %q diff %q", got, want, diff)
	}
}
