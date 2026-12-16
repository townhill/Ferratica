package polynomial

import (
	"strings"
	"testing"
)

func TestCreativeTelescopingBinomialSquare(t *testing.T) {
	got, err := CreativeTelescopingString("binomial(n,k)^2", "n", "k")
	if err != nil {
		t.Fatalf("CreativeTelescopingString failed: %v", err)
	}
	for _, want := range []string{
		"A=B Zeilberger creative telescoping",
		"order = 1",
		"certificate_verified = true",
		"residual = 0",
		"recurrence_for_sum =",
		"S(n+1)",
		"boundary_obligations",
	} {
		if !strings.Contains(got, want) {
			t.Fatalf("expected %q in output:\n%s", want, got)
		}
	}
	if !strings.Contains(got, "4*n") && !strings.Contains(got, "4 * n") {
		t.Fatalf("expected central-binomial recurrence coefficient in output:\n%s", got)
	}
}

func TestCreativeTelescopingBinomialIndefiniteFailsButDefiniteTelescopes(t *testing.T) {
	if _, ok, err := GosperSummationString("binomial(n,k)", "k"); err == nil && ok {
		t.Fatalf("Gosper unexpectedly found an indefinite sum for binomial(n,k)")
	}
	got, err := CreativeTelescopingString("binomial(n,k)", "n", "k")
	if err != nil {
		t.Fatalf("CreativeTelescopingString failed: %v", err)
	}
	for _, want := range []string{
		"order = 1",
		"certificate_verified = true",
		"residual = 0",
		"recurrence_for_sum = (-2)*S(n) + (1)*S(n+1) = 0",
	} {
		if !strings.Contains(got, want) {
			t.Fatalf("expected %q in output:\n%s", want, got)
		}
	}
}

func TestCreativeTelescopingVandermondeStyle(t *testing.T) {
	got, err := CreativeTelescopingString("binomial(n,k)*binomial(n,n-k)", "n", "k")
	if err != nil {
		t.Fatalf("CreativeTelescopingString failed: %v", err)
	}
	for _, want := range []string{
		"order = 1",
		"certificate_verified = true",
		"residual = 0",
		"S(n+1)",
		"binomial(n, n-k)",
	} {
		if !strings.Contains(got, want) {
			t.Fatalf("expected %q in output:\n%s", want, got)
		}
	}
}
