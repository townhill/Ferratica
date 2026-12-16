package polynomial

import (
	"strings"
	"testing"
)

func TestFractionToDecimalString(t *testing.T) {
	got, err := FractionToDecimalString("1", "28")
	if err != nil {
		t.Fatalf("FractionToDecimalString returned error: %v", err)
	}
	want := "0.03(571428) [reduced=1/28, terminating=false, preperiod=2, period=6, split=2^2 * 5^0 * 7]"
	if got != want {
		t.Fatalf("FractionToDecimalString returned %q, want %q", got, want)
	}
}

func TestDecimalPeriodString(t *testing.T) {
	got, err := DecimalPeriodString("1", "28")
	if err != nil {
		t.Fatalf("DecimalPeriodString returned error: %v", err)
	}
	if got != "6" {
		t.Fatalf("DecimalPeriodString returned %q, want 6", got)
	}

	terminating, err := RepetendLengthString("1", "40")
	if err != nil {
		t.Fatalf("RepetendLengthString returned error: %v", err)
	}
	if terminating != "0" {
		t.Fatalf("RepetendLengthString returned %q, want 0", terminating)
	}
}

func TestDecimalToFractionString(t *testing.T) {
	got, err := DecimalToFractionString("0.(3)")
	if err != nil {
		t.Fatalf("DecimalToFractionString returned error: %v", err)
	}
	if got != "1/3" {
		t.Fatalf("DecimalToFractionString returned %q, want 1/3", got)
	}

	recurring, err := DecimalToFractionString("0.28(145)")
	if err != nil {
		t.Fatalf("DecimalToFractionString returned error for recurring decimal: %v", err)
	}
	if recurring != "28117/99900" {
		t.Fatalf("DecimalToFractionString returned %q, want 28117/99900", recurring)
	}
}

func TestFractionToDecimalString_OmitsLargeRepetend(t *testing.T) {
	got, err := FractionToDecimalString("1", "541")
	if err != nil {
		t.Fatalf("FractionToDecimalString returned error for long period: %v", err)
	}
	if !strings.Contains(got, "decimal expansion omitted") {
		t.Fatalf("FractionToDecimalString returned %q, want omission notice", got)
	}
	if !strings.Contains(got, "period=540") {
		t.Fatalf("FractionToDecimalString returned %q, want exact period metadata", got)
	}
}
