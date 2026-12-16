package polynomial

import (
	"strings"
	"testing"
)

func TestAbelSummationString_ExplicitPartialSum(t *testing.T) {
	got, err := AbelSummationString("1", "1/(k+1)", "k", "0", "n")
	if err != nil {
		t.Fatalf("AbelSummationString returned error: %v", err)
	}
	if !strings.Contains(got, "A(k) = k + 1") {
		t.Fatalf("missing explicit partial sum in %q", got)
	}
	if !strings.Contains(got, "sum_{k=0}^{n}") {
		t.Fatalf("missing transformed sum header in %q", got)
	}
}

func TestAbelSummationString_FiniteAbelLemmaBound(t *testing.T) {
	got, err := AbelSummationString("(-1)^k", "1/(k+1)", "k", "0", "n", "1")
	if err != nil {
		t.Fatalf("AbelSummationString bound returned error: %v", err)
	}
	if !strings.Contains(got, "certified nonnegative decreasing as a reciprocal power tail") {
		t.Fatalf("missing monotone certification in %q", got)
	}
	if !strings.Contains(got, "|sum_{k=0}^{n} (a(k))*(b(k))| <= (1)*(1)") {
		t.Fatalf("missing Abel bound in %q", got)
	}
}
