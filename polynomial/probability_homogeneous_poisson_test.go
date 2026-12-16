package polynomial

import (
	"strings"
	"testing"
)

func requireContainsAllHomogeneousPoisson(t *testing.T, got string, wants ...string) {
	t.Helper()
	for _, want := range wants {
		if !strings.Contains(got, want) {
			t.Fatalf("output %q missing %q", got, want)
		}
	}
}

func TestPoissonProcessCountData(t *testing.T) {
	got, err := PoissonProcessCountDataString("1/10", "60")
	if err != nil {
		t.Fatalf("unexpected count data error: %v", err)
	}
	requireContainsAllHomogeneousPoisson(t, got, "process = homogeneous_Poisson", "parameter = 6", "distribution = Poisson(6)")

	interval, err := PoissonProcessIntervalDataString("2", "1", "3")
	if err != nil {
		t.Fatalf("unexpected interval data error: %v", err)
	}
	requireContainsAllHomogeneousPoisson(t, interval, "interval = (1,3]", "length = 2", "parameter = 4")
}

func TestPoissonProcessCountProbabilities(t *testing.T) {
	pmf, err := PoissonProcessCountPMFString("1/10", "60", "3")
	if err != nil {
		t.Fatalf("unexpected pmf error: %v", err)
	}
	if pmf != "36*exp(-6)" {
		t.Fatalf("expected 36*exp(-6), got %q", pmf)
	}

	intervalPMF, err := PoissonProcessIntervalPMFString("2", "1", "3", "0")
	if err != nil {
		t.Fatalf("unexpected interval pmf error: %v", err)
	}
	if intervalPMF != "exp(-4)" {
		t.Fatalf("expected exp(-4), got %q", intervalPMF)
	}

	tail, err := PoissonProcessCountAtLeastString("1/10", "60", "2")
	if err != nil {
		t.Fatalf("unexpected tail error: %v", err)
	}
	requireContainsAllHomogeneousPoisson(t, tail, "1 - 7*exp(-6)")
}

func TestPoissonWaitingAndArrivalData(t *testing.T) {
	waiting, err := PoissonWaitingTimeDataString("1/10")
	if err != nil {
		t.Fatalf("unexpected waiting data error: %v", err)
	}
	requireContainsAllHomogeneousPoisson(t, waiting, "distribution = Exponential(1/10)", "mean = 10", "variance = 100")

	survival, err := PoissonWaitingSurvivalString("1/10", "10")
	if err != nil {
		t.Fatalf("unexpected survival error: %v", err)
	}
	if survival != "exp(-1)" {
		t.Fatalf("expected exp(-1), got %q", survival)
	}

	arrival, err := PoissonNthArrivalDataString("1/10", "3")
	if err != nil {
		t.Fatalf("unexpected nth-arrival data error: %v", err)
	}
	requireContainsAllHomogeneousPoisson(t, arrival, "distribution = Gamma(shape=3, rate=1/10)", "mean = 30", "variance = 300")
}

func TestPoissonSimulationScale(t *testing.T) {
	got, err := PoissonSimulationScaleString("1/10", "[2316/10000,18293/10000,11956/10000]")
	if err != nil {
		t.Fatalf("unexpected simulation scale error: %v", err)
	}
	requireContainsAllHomogeneousPoisson(t, got, "mean_interval = 10", "waiting_times = [579/250, 18293/1000, 2989/250]", "arrival_times = [579/250, 20609/1000, 6513/200]")
}

func TestPoissonRateMeanConversionsAndValidation(t *testing.T) {
	rate, err := PoissonRateFromMeanIntervalString("10")
	if err != nil {
		t.Fatalf("unexpected rate conversion error: %v", err)
	}
	if rate != "1/10" {
		t.Fatalf("expected rate 1/10, got %q", rate)
	}
	mean, err := PoissonMeanIntervalString("1/10")
	if err != nil {
		t.Fatalf("unexpected mean conversion error: %v", err)
	}
	if mean != "10" {
		t.Fatalf("expected mean 10, got %q", mean)
	}
	if _, err := PoissonProcessIntervalDataString("1", "3", "1"); err == nil {
		t.Fatalf("expected decreasing interval to be rejected")
	}
	if _, err := PoissonNthArrivalDataString("1", "0"); err == nil {
		t.Fatalf("expected non-positive arrival index to be rejected")
	}
}
