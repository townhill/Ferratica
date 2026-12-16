package polynomial

import (
	"math/big"
	"testing"
)

func TestDefiniteIntegrateString_UnitMonomialRecurrence(t *testing.T) {
	got, err := DefiniteIntegrateString("x^n", "x", "0", "1")
	if err != nil {
		t.Fatalf("unexpected error: %v", err)
	}
	if got != "1/((n+1))" {
		t.Fatalf("unexpected symbolic recurrence result: %q", got)
	}

	got, err = DefiniteIntegrateString("x^3", "x", "0", "1")
	if err != nil {
		t.Fatalf("unexpected error for numeric monomial: %v", err)
	}
	if got != "1/(4)" {
		t.Fatalf("unexpected numeric recurrence result: %q", got)
	}
}

func TestUnitMonomialRecurrenceValue_ClosedFormRange(t *testing.T) {
	for n := 0; n <= 12; n++ {
		got := unitMonomialRecurrenceValue(n)
		want := big.NewRat(1, int64(n+1))
		if got == nil || got.Cmp(want) != 0 {
			t.Fatalf("n=%d recurrence mismatch: got=%v want=%v", n, got, want)
		}
	}
}

func TestDefiniteIntegrateString_UnitMonomialRecurrenceFallback(t *testing.T) {
	// Non-monomial family should fall back to other evaluators (beta family here).
	got, err := DefiniteIntegrateString("x^(-1/2)*(1-x)^(-1/3)", "x", "0", "1")
	if err != nil {
		t.Fatalf("unexpected error: %v", err)
	}
	want := "Gamma(1/2)*Gamma(2/3)*(Gamma((1/2)+(2/3)))^(-1)"
	if got != want {
		t.Fatalf("unexpected fallback result:\n got: %s\nwant: %s", got, want)
	}
}
