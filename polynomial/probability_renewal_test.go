package polynomial

import (
	"strings"
	"testing"
)

func TestDiscreteRenewalOccurrenceAndLimit(t *testing.T) {
	pgf, err := RenewalOccurrencePGFString("[1,2]", "[1/2,1/2]", "s")
	if err != nil {
		t.Fatalf("RenewalOccurrencePGFString returned error: %v", err)
	}
	for _, want := range []string{
		"F(s) = 1/2*s + 1/2*s^2",
		"U(s) = 1/(1 - (1/2*s + 1/2*s^2))",
		"formula = U(s)=1/(1-F(s))",
	} {
		if !strings.Contains(pgf, want) {
			t.Fatalf("expected %q in renewal p.g.f. output:\n%s", want, pgf)
		}
	}

	u3, err := RenewalOccurrenceProbabilityString("[1,2]", "[1/2,1/2]", "3")
	if err != nil {
		t.Fatalf("RenewalOccurrenceProbabilityString returned error: %v", err)
	}
	if !strings.Contains(u3, "u_n = 5/8") || !strings.Contains(u3, "u_2=3/4") {
		t.Fatalf("expected Example 6.7 occurrence coefficients, got:\n%s", u3)
	}

	u10, err := RenewalOccurrenceProbabilityString("[1,2]", "[1/2,1/2]", "10")
	if err != nil {
		t.Fatalf("RenewalOccurrenceProbabilityString returned error: %v", err)
	}
	if !strings.Contains(u10, "u_n = 683/1024") {
		t.Fatalf("expected Example 6.8 tenth occurrence probability, got:\n%s", u10)
	}

	limit, err := RenewalLimitString("[1,2]", "[1/2,1/2]")
	if err != nil {
		t.Fatalf("RenewalLimitString returned error: %v", err)
	}
	if !strings.Contains(limit, "mu_T = 3/2") || !strings.Contains(limit, "lim_u_n = 2/3") {
		t.Fatalf("expected renewal limit theorem data, got:\n%s", limit)
	}
}

func TestDiscreteRenewalWaitingAndCounts(t *testing.T) {
	waitingPGF, err := RenewalRthWaitingPGFString("[1,2]", "[1/2,1/2]", "7", "s")
	if err != nil {
		t.Fatalf("RenewalRthWaitingPGFString returned error: %v", err)
	}
	if !strings.Contains(waitingPGF, "Pi_W_7(s) = (1/2*s + 1/2*s^2)^7") {
		t.Fatalf("expected Example 6.9 waiting-time p.g.f., got:\n%s", waitingPGF)
	}

	w7, err := RenewalRthWaitingPMFString("[1,2]", "[1/2,1/2]", "7", "12")
	if err != nil {
		t.Fatalf("RenewalRthWaitingPMFString returned error: %v", err)
	}
	if !strings.Contains(w7, "P(W_7 = 12) = 21/128") {
		t.Fatalf("expected Example 6.9 P(W_7=12), got:\n%s", w7)
	}

	atLeast, err := RenewalCountAtLeastString("[1,2]", "[1/2,1/2]", "5", "7")
	if err != nil {
		t.Fatalf("RenewalCountAtLeastString returned error: %v", err)
	}
	if !strings.Contains(atLeast, "P(X_7 >= 5) = 1/2") {
		t.Fatalf("expected Example 6.11 count tail, got:\n%s", atLeast)
	}

	exact, err := RenewalCountExactString("[1,2]", "[1/2,1/2]", "5", "7")
	if err != nil {
		t.Fatalf("RenewalCountExactString returned error: %v", err)
	}
	if !strings.Contains(exact, "P(X_7 = 5) = 25/64") {
		t.Fatalf("expected Activity 6.8 exact count relation, got:\n%s", exact)
	}
}

func TestDiscreteRenewalExercise16_5(t *testing.T) {
	occurrence, err := RenewalOccurrenceProbabilityString("[1,4]", "[0.3,0.7]", "5")
	if err != nil {
		t.Fatalf("RenewalOccurrenceProbabilityString returned error: %v", err)
	}
	for _, want := range []string{
		"u_1=3/10",
		"u_2=9/100",
		"u_3=27/1000",
		"u_4=7081/10000",
		"u_n = 42243/100000",
	} {
		if !strings.Contains(occurrence, want) {
			t.Fatalf("expected %q in Exercise 16.5 occurrence data:\n%s", want, occurrence)
		}
	}

	w7, err := RenewalRthWaitingPMFString("[1,4]", "[0.3,0.7]", "7", "22")
	if err != nil {
		t.Fatalf("RenewalRthWaitingPMFString returned error: %v", err)
	}
	if !strings.Contains(w7, "P(W_7 = 22) = 3176523/10000000") {
		t.Fatalf("expected Exercise 16.5 P(W_7=22), got:\n%s", w7)
	}

	limit, err := RenewalLimitString("[1,4]", "[0.3,0.7]")
	if err != nil {
		t.Fatalf("RenewalLimitString returned error: %v", err)
	}
	if !strings.Contains(limit, "mu_T = 31/10") || !strings.Contains(limit, "lim_u_n = 10/31") {
		t.Fatalf("expected Exercise 16.5 renewal-limit approximation, got:\n%s", limit)
	}
}
