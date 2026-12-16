package polynomial

import (
	"strings"
	"testing"
)

func TestSolveString_LinearSystemSingleSolution(t *testing.T) {
	got, err := SolveString("[x+y-3, x-y-1]", "[x,y]")
	if err != nil {
		t.Fatalf("SolveString returned error: %v", err)
	}
	want := "[{x = 2, y = 1}]"
	if got != want {
		t.Fatalf("SolveString linear system = %q, want %q", got, want)
	}
}

func TestSolveString_QuadraticSystemFiniteSolutions(t *testing.T) {
	got, err := SolveString("[x^2-1, y-x]", "[x,y]")
	if err != nil {
		t.Fatalf("SolveString returned error: %v", err)
	}
	if !strings.HasPrefix(got, "[") || !strings.HasSuffix(got, "]") {
		t.Fatalf("SolveString should return a solution list, got %q", got)
	}
	if !strings.Contains(got, "{x = -1, y = -1}") || !strings.Contains(got, "{x = 1, y = 1}") {
		t.Fatalf("SolveString quadratic system missing expected solutions, got %q", got)
	}
}

func TestSolveString_InconsistentSystemReturnsEmptySet(t *testing.T) {
	got, err := SolveString("[x+y-1, x+y-2]", "[x,y]")
	if err != nil {
		t.Fatalf("SolveString returned error: %v", err)
	}
	if got != "[]" {
		t.Fatalf("SolveString inconsistent system = %q, want []", got)
	}
}
