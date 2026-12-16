package polynomial

import (
	"strings"
	"testing"
)

func TestFactorString_ScaledSplitOutputReparses_Regression(t *testing.T) {
	got, err := FactorString("4*x^2 - 9", "x")
	if err != nil {
		t.Fatalf("FactorString failed: %v", err)
	}
	gotClean := strings.ReplaceAll(got, " ", "")
	for _, want := range []string{"(2*x-3)", "(2*x+3)"} {
		if !strings.Contains(gotClean, want) {
			t.Fatalf("expected %q in %q", want, got)
		}
	}

	gotPoly, err := parseStandalonePoly(got, "x")
	if err != nil {
		t.Fatalf("factored output did not reparse as a polynomial: %v", err)
	}
	wantPoly, err := parseStandalonePoly("4*x^2 - 9", "x")
	if err != nil {
		t.Fatalf("failed to parse expected polynomial: %v", err)
	}
	if !gotPoly.Sub(wantPoly).IsZero() {
		t.Fatalf("factored output reparsed to %q, want %q", gotPoly.String(), wantPoly.String())
	}
}

func TestGroebnerString_ClearsDisplayDenominators_Regression(t *testing.T) {
	got, err := GroebnerString("[x^2 + y^2 - 1, x - y]", "[x, y]", "lex")
	if err != nil {
		t.Fatalf("GroebnerString failed: %v", err)
	}
	gotClean := strings.ReplaceAll(got, " ", "")
	if !strings.Contains(gotClean, "2*y^2-1") {
		t.Fatalf("expected primitive integer display in %q", got)
	}
	if strings.Contains(gotClean, "y^2-1/2") {
		t.Fatalf("unexpected raw reduced-basis denominator display in %q", got)
	}
}
