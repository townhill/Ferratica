package polynomial

import (
	"strings"
	"testing"
)

func TestInverseSeriesString_ExpAroundZero(t *testing.T) {
	got, err := InverseSeriesString("exp(z)", "z", "0", "w", "4")
	if err != nil {
		t.Fatalf("InverseSeriesString returned error: %v", err)
	}
	gotCompact := strings.ReplaceAll(got, " ", "")
	for _, want := range []string{
		"w-1",
		"-1/2*(w-1)^2",
		"1/3*(w-1)^3",
		"-1/4*(w-1)^4",
	} {
		if !strings.Contains(gotCompact, strings.ReplaceAll(want, " ", "")) {
			t.Fatalf("InverseSeriesString(exp(z),...) = %q, want term containing %q", got, want)
		}
	}
}

func TestInverseSeriesString_QuadraticReversion(t *testing.T) {
	got, err := InverseSeriesString("z-z^2", "z", "0", "w", "4")
	if err != nil {
		t.Fatalf("InverseSeriesString returned error: %v", err)
	}
	gotCompact := strings.ReplaceAll(got, " ", "")
	for _, want := range []string{"w", "w^2", "2*w^3", "5*w^4"} {
		if !strings.Contains(gotCompact, strings.ReplaceAll(want, " ", "")) {
			t.Fatalf("InverseSeriesString(z-z^2,...) = %q, want term containing %q", got, want)
		}
	}
}

func TestInverseSeriesString_RejectsNonInvertiblePoint(t *testing.T) {
	_, err := InverseSeriesString("z^2", "z", "0", "w", "4")
	if err == nil || !strings.Contains(err.Error(), "f'(0) != 0") {
		t.Fatalf("expected noninvertible-point error, got %v", err)
	}
}

func TestLocalInverseString_ReportsInvertibility(t *testing.T) {
	got, err := LocalInverseString("z^2", "z", "0", "4")
	if err != nil {
		t.Fatalf("LocalInverseString returned error: %v", err)
	}
	for _, want := range []string{"value = 0", "derivative = 0", "invertible = false"} {
		if !strings.Contains(got, want) {
			t.Fatalf("LocalInverseString(z^2,...) = %q, want %q", got, want)
		}
	}

	got, err = LocalInverseString("exp(z)", "z", "0", "3")
	if err != nil {
		t.Fatalf("LocalInverseString(exp(z),...) returned error: %v", err)
	}
	for _, want := range []string{"value = 1", "derivative = 1", "invertible = true", "inverse_series = "} {
		if !strings.Contains(got, want) {
			t.Fatalf("LocalInverseString(exp(z),...) = %q, want %q", got, want)
		}
	}
}
