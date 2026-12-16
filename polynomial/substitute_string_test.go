package polynomial

import (
	"strings"
	"testing"
)

func TestSubstituteStringSymbolReplacement(t *testing.T) {
	got, err := SubstituteString("x^2 + y + exp(x)", "x", "z+1", "x")
	if err != nil {
		t.Fatalf("SubstituteString returned error: %v", err)
	}
	assertNormalStandaloneEquivalent(t, got, "(z+1)^2 + y + exp(z+1)", "x")
	if strings.Contains(got, "x1") {
		t.Fatalf("unexpected capture-like rewrite in %q", got)
	}
}

func TestSubstituteStringStructuralSubexpression(t *testing.T) {
	got, err := SubstituteString("exp(x) + exp(x)^2", "exp(x)", "u", "x")
	if err != nil {
		t.Fatalf("SubstituteString structural replacement returned error: %v", err)
	}
	assertNormalStandaloneEquivalent(t, got, "u + u^2", "x")

	full, err := SubstituteString("sin(x)^2 + cos(x)^2", "sin(x)^2 + cos(x)^2", "1", "x")
	if err != nil {
		t.Fatalf("SubstituteString full-expression replacement returned error: %v", err)
	}
	if strings.TrimSpace(full) != "1" {
		t.Fatalf("expected exact full-expression substitution to yield 1, got %q", full)
	}
}

func TestSubstituteStringParserSafeSymbolBoundary(t *testing.T) {
	got, err := SubstituteString("x1 + x + log(x)", "x", "y", "x")
	if err != nil {
		t.Fatalf("SubstituteString symbol-boundary case returned error: %v", err)
	}
	assertNormalStandaloneEquivalent(t, got, "x1 + y + log(y)", "x")
	if strings.Contains(got, "y1") {
		t.Fatalf("symbol substitution should not rewrite x1 into y1, got %q", got)
	}
}
