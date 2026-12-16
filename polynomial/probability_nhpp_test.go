package polynomial

import (
	"strings"
	"testing"
)

func requireContainsAllNHPP(t *testing.T, got string, wants ...string) {
	t.Helper()
	for _, want := range wants {
		if !strings.Contains(got, want) {
			t.Fatalf("output %q missing %q", got, want)
		}
	}
}

func TestNHPPIntensityPolynomialRate(t *testing.T) {
	got, err := NHPPIntensityString("2*t", "t", "t")
	if err != nil {
		t.Fatalf("unexpected error: %v", err)
	}
	requireContainsAllNHPP(t, got, "t^2")

	interval, err := NHPPIntervalIntensityString("3*t^2", "t", "1", "3")
	if err != nil {
		t.Fatalf("unexpected interval error: %v", err)
	}
	if interval != "26" {
		t.Fatalf("expected exact interval intensity 26, got %q", interval)
	}
}

func TestNHPPIntensityTranscendentalRates(t *testing.T) {
	exponential, err := NHPPIntensityString("8*exp(-t)", "t", "t")
	if err != nil {
		t.Fatalf("unexpected exponential-rate error: %v", err)
	}
	requireContainsAllNHPP(t, exponential, "8", "exp", "-t")

	rational, err := NHPPIntensityString("2*t/(1+t^2)", "t", "t")
	if err != nil {
		t.Fatalf("unexpected rational-rate error: %v", err)
	}
	requireContainsAllNHPP(t, rational, "log", "t^2")
}

func TestNHPPCountAndEventFormulas(t *testing.T) {
	data, err := NHPPCountDataString("2*t", "t", "t")
	if err != nil {
		t.Fatalf("unexpected count data error: %v", err)
	}
	requireContainsAllNHPP(t, data, "process = non_homogeneous_Poisson", "distribution = Poisson(t^2)", "variance = t^2")

	pmf, err := NHPPCountPMFString("3*t^2", "t", "2", "0")
	if err != nil {
		t.Fatalf("unexpected pmf error: %v", err)
	}
	if pmf != "exp(-8)" {
		t.Fatalf("expected exp(-8), got %q", pmf)
	}

	first, err := NHPPFirstEventDataString("2*t", "t", "t")
	if err != nil {
		t.Fatalf("unexpected first-event error: %v", err)
	}
	requireContainsAllNHPP(t, first, "survival = P(T1 > t) = exp(-t^2)", "cdf = P(T1 <= t) = 1 - exp(-t^2)")

	next, err := NHPPNextEventDataString("3*t^2", "t", "1", "3")
	if err != nil {
		t.Fatalf("unexpected next-event error: %v", err)
	}
	requireContainsAllNHPP(t, next, "mu(1,3) = 26", "survival = P(T > 3) = exp(-26)")
}

func TestNHPPSimulationRecurrence(t *testing.T) {
	got, err := NHPPSimulationRecurrenceString("log(1+w^2)", "w", "w_j", "u")
	if err != nil {
		t.Fatalf("unexpected symbolic recurrence error: %v", err)
	}
	requireContainsAllNHPP(t, got, "recurrence = mu(w_next) = mu(w_j) - log(1-u)", "uniform_u = u", "log(1 + w_next^2)")

	numeric, err := NHPPSimulationRecurrenceString("w^2", "w", "2", "1/4")
	if err != nil {
		t.Fatalf("unexpected numeric recurrence error: %v", err)
	}
	requireContainsAllNHPP(t, numeric, "mu(2) = 4", "uniform_u = 1/4", "w_next^2 = 4 - log(1 - 1/4)")
}

func TestNHPPValidation(t *testing.T) {
	if _, err := NHPPCountPMFString("2*t", "t", "t", "-1"); err == nil {
		t.Fatalf("expected negative count to be rejected")
	}
	if _, err := NHPPSimulationRecurrenceString("w^2", "w", "0", "1"); err == nil {
		t.Fatalf("expected u=1 to be rejected")
	}
	if _, err := NHPPIntensityString("", "t", "t"); err == nil {
		t.Fatalf("expected empty rate expression to be rejected")
	}
}
