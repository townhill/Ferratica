package polynomial

import (
	"strings"
	"testing"
)

func TestQueueNotationString(t *testing.T) {
	got, err := QueueNotationString("M", "D", "2")
	if err != nil {
		t.Fatalf("QueueNotationString returned error: %v", err)
	}
	if !strings.Contains(got, "specification = M/D/2") {
		t.Fatalf("expected M/D/2 specification, got %q", got)
	}
}

func TestMM1QueueDataStringExample(t *testing.T) {
	got, err := MM1QueueDataString("1/12", "1/8")
	if err != nil {
		t.Fatalf("MM1QueueDataString returned error: %v", err)
	}
	for _, want := range []string{
		"rho_exact = 2/3",
		"mean_queue_size = 2",
		"p_0 = 1/3",
		"mean_queueing_time_exact = 24",
		"mean_customers_per_busy_period_exact = 3",
	} {
		if !strings.Contains(got, want) {
			t.Fatalf("expected %q in output, got %q", want, got)
		}
	}
}

func TestMMnQueueDataStringExample(t *testing.T) {
	got, err := MMnQueueDataString("40", "20", "3")
	if err != nil {
		t.Fatalf("MMnQueueDataString returned error: %v", err)
	}
	for _, want := range []string{
		"rho_exact = 2/3",
		"K_exact = 9",
		"p_0 = 1/9",
		"immediate_service_probability = 5/9",
	} {
		if !strings.Contains(got, want) {
			t.Fatalf("expected %q in output, got %q", want, got)
		}
	}
}

func TestMMInfQueueDataString(t *testing.T) {
	got, err := MMInfQueueDataString("lambda", "epsilon", "t")
	if err != nil {
		t.Fatalf("MMInfQueueDataString returned error: %v", err)
	}
	if !strings.Contains(got, "Poisson(lambda / epsilon)") {
		t.Fatalf("expected equilibrium Poisson law, got %q", got)
	}
	compact := strings.ReplaceAll(got, " ", "")
	if !strings.Contains(compact, "1-exp(-(epsilon)*(t))") && !strings.Contains(compact, "1-exp(-epsilon*t)") {
		t.Fatalf("expected transient mean with exp(-epsilon*t), got %q", got)
	}
}

func TestMarkovQueueFiniteEquilibriumString(t *testing.T) {
	got, err := MarkovQueueFiniteEquilibriumString("[2,1,2/3]", "[1,1,1]")
	if err != nil {
		t.Fatalf("MarkovQueueFiniteEquilibriumString returned error: %v", err)
	}
	for _, want := range []string{
		"K_exact = 19/3",
		"p_0=3/19",
		"p_1=6/19",
		"p_2=6/19",
		"p_3=4/19",
	} {
		if !strings.Contains(got, want) {
			t.Fatalf("expected %q in output, got %q", want, got)
		}
	}
}

func TestMG1PollaczekStringExample(t *testing.T) {
	got, err := MG1PollaczekString("1/90", "60", "300")
	if err != nil {
		t.Fatalf("MG1PollaczekString returned error: %v", err)
	}
	for _, want := range []string{
		"rho_exact = 2/3",
		"mean_queue_size_exact = 25/18",
	} {
		if !strings.Contains(got, want) {
			t.Fatalf("expected %q in output, got %q", want, got)
		}
	}
}
