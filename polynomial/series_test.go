package polynomial

import (
	"strings"
	"testing"
)

func TestSeriesString_RationalLaurent_PrincipalPart(t *testing.T) {
	got, err := SeriesString("x/(x-1)^2", "x", "1", "2")
	if err != nil {
		t.Fatalf("SeriesString returned error: %v", err)
	}
	if !strings.Contains(got, "1/(x-1)^2") {
		t.Fatalf("expected second-order principal part in %q", got)
	}
	if !strings.Contains(got, "1/(x-1)") {
		t.Fatalf("expected first-order principal part in %q", got)
	}
}

func TestSeriesString_RationalTaylor_Geometric(t *testing.T) {
	got, err := SeriesString("1/(1-x)", "x", "0", "4")
	if err != nil {
		t.Fatalf("SeriesString returned error: %v", err)
	}
	wantTokens := []string{"1", "x", "x^2", "x^3", "x^4"}
	for _, tok := range wantTokens {
		if !strings.Contains(got, tok) {
			t.Fatalf("expected token %q in %q", tok, got)
		}
	}
}

func TestSeriesString_TaylorFallback_Exp(t *testing.T) {
	got, err := SeriesString("exp(x)", "x", "0", "4")
	if err != nil {
		t.Fatalf("SeriesString returned error: %v", err)
	}
	wantTokens := []string{"1", "x", "1/2*x^2", "1/6*x^3", "1/24*x^4"}
	for _, tok := range wantTokens {
		if !strings.Contains(got, tok) {
			t.Fatalf("expected token %q in %q", tok, got)
		}
	}
}

func TestSeriesString_FinitePoleNonRational_ExpOverXSquared(t *testing.T) {
	got, err := SeriesString("exp(x)/x^2", "x", "0", "2")
	if err != nil {
		t.Fatalf("SeriesString returned error: %v", err)
	}
	for _, want := range []string{
		"1/x^2",
		"1/x",
		"1/2",
	} {
		if !strings.Contains(got, want) {
			t.Fatalf("missing %q in %q", want, got)
		}
	}
}

func TestSeriesString_FinitePoleNonRational_ShiftedPoint(t *testing.T) {
	got, err := SeriesString("exp(x)/(x-1)^2", "x", "1", "2")
	if err != nil {
		t.Fatalf("SeriesString returned error: %v", err)
	}
	for _, want := range []string{
		"exp(1)",
		"/(x-1)^2",
		"/(x-1)",
	} {
		if !strings.Contains(got, want) {
			t.Fatalf("missing %q in %q", want, got)
		}
	}
}

func TestSeriesString_FinitePoleNonRational_HigherPole(t *testing.T) {
	got, err := SeriesString("exp(x)/x^10", "x", "0", "1")
	if err != nil {
		t.Fatalf("SeriesString returned error: %v", err)
	}
	for _, want := range []string{
		"1/x^10",
		"1/x^9",
	} {
		if !strings.Contains(got, want) {
			t.Fatalf("missing %q in %q", want, got)
		}
	}
}

func TestSeriesString_RejectsPointContainingVariable(t *testing.T) {
	_, err := SeriesString("x^2", "x", "x+1", "3")
	if err == nil {
		t.Fatalf("expected error when expansion point depends on variable")
	}
}

func TestSeriesString_RejectsNonIntegerOrder(t *testing.T) {
	_, err := SeriesString("x^2", "x", "0", "1/2")
	if err == nil {
		t.Fatalf("expected error for non-integer order")
	}
}
