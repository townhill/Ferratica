package polynomial

import (
	"strings"
	"testing"
)

func TestSchwarzChristoffelDerivativeTriangle(t *testing.T) {
	got, err := SchwarzChristoffelDerivativeString("[-1, 0, 1]", "[pi/3, pi/3, pi/3]", "w")
	if err != nil {
		t.Fatalf("unexpected error: %v", err)
	}
	for _, want := range []string{"A*", "(w + 1)^(-2/3)", "w^(-2/3)", "(w - 1)^(-2/3)"} {
		if !strings.Contains(got, want) {
			t.Fatalf("derivative missing %q in %q", want, got)
		}
	}
}

func TestSchwarzChristoffelHalfStripExactCase(t *testing.T) {
	got, err := SchwarzChristoffelString("[-1, 1]", "[pi/2, pi/2]", "w")
	if err != nil {
		t.Fatalf("unexpected error: %v", err)
	}
	for _, want := range []string{
		"derivative = A*(w + 1)^(-1/2)*(w - 1)^(-1/2)",
		"mapping = A*integral_{w0}^{w}",
		"exact_case = Dettman Example 6.5.4 half-strip",
		"exact_mapping = A*arcsin(w) + B",
		"inverse = w = sin((z - B)/A)",
	} {
		if !strings.Contains(got, want) {
			t.Fatalf("output missing %q in %q", want, got)
		}
	}
}

func TestSchwarzChristoffelVertexAtInfinity(t *testing.T) {
	got, err := SchwarzChristoffelString("[-1, 1]", "[pi/4, pi/4, pi/2]", "w")
	if err != nil {
		t.Fatalf("unexpected error: %v", err)
	}
	for _, want := range []string{
		"vertex_at_infinity = true",
		"angle_sum_check = ok",
		"(w + 1)^(-3/4)",
		"(w - 1)^(-3/4)",
	} {
		if !strings.Contains(got, want) {
			t.Fatalf("output missing %q in %q", want, got)
		}
	}
}

func TestSchwarzChristoffelRejectsBadShape(t *testing.T) {
	if _, err := SchwarzChristoffelString("[-1, 1]", "[pi/2]", "w"); err == nil {
		t.Fatalf("expected mismatched list lengths to be rejected")
	}
	if _, err := SchwarzChristoffelString("[1, -1]", "[pi/2, pi/2]", "w"); err != nil {
		t.Fatalf("unordered finite prevertices should be reported, not rejected: %v", err)
	}
}
