package polynomial

import (
	"math/big"
	"strings"
	"testing"
)

func TestFactorIntMCA_BasicCases(t *testing.T) {
	tests := []struct {
		n    *big.Int
		want string
	}{
		{big.NewInt(360), "2^3 * 3^2 * 5"},
		{big.NewInt(8051), "83 * 97"},
		{big.NewInt(97), "97"},
		{big.NewInt(-84), "-1 * 2^2 * 3 * 7"},
	}

	for _, tc := range tests {
		factors, err := FactorIntMCA(tc.n)
		if err != nil {
			t.Fatalf("FactorIntMCA(%s) failed: %v", tc.n.String(), err)
		}
		got := formatIntFactorization(factors)
		if got != tc.want {
			t.Fatalf("FactorIntMCA(%s) = %q, want %q", tc.n.String(), got, tc.want)
		}
	}
}

func TestFactorIntString(t *testing.T) {
	out, err := FactorIntString("255")
	if err != nil {
		t.Fatalf("FactorIntString failed: %v", err)
	}
	if out != "3 * 5 * 17" {
		t.Fatalf("FactorIntString(255) = %q, want %q", out, "3 * 5 * 17")
	}
}

func TestFactorIntMCA_RejectsZero(t *testing.T) {
	_, err := FactorIntMCA(big.NewInt(0))
	if err == nil || !strings.Contains(strings.ToLower(err.Error()), "zero") {
		t.Fatalf("expected zero rejection, got err=%v", err)
	}
}
