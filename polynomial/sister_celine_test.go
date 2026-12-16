package polynomial

import (
	"strings"
	"testing"
)

func TestSisterCelineBinomialSquare(t *testing.T) {
	got, err := SisterCelineString("binomial(n,k)^2", "n", "k", "2")
	if err != nil {
		t.Fatalf("SisterCelineString binomial square failed: %v", err)
	}
	for _, want := range []string{
		"source = A=B Sister Celine",
		"proper_term_bound",
		"residual_verified = true",
		"sum_recurrence =",
		"S(n",
	} {
		if !strings.Contains(got, want) {
			t.Fatalf("binomial-square output missing %q:\n%s", want, got)
		}
	}
}

func TestSisterCelineLaguerreAndReedDawson(t *testing.T) {
	cases := []struct {
		name    string
		summand string
		wants   []string
	}{
		{
			name:    "laguerre",
			summand: "(-1)^k*binomial(n,k)*x^k/factorial(k)",
			wants:   []string{"residual_verified = true", "boundary_obligations", "x"},
		},
		{
			name:    "reed-dawson",
			summand: "binomial(n,k)*binomial(2*k,k)*(-2)^(n-k)",
			wants:   []string{"residual_verified = true", "sum_recurrence =", "boundary_obligations"},
		},
	}
	for _, tc := range cases {
		got, err := SisterCelineString(tc.summand, "n", "k", "2")
		if err != nil {
			t.Fatalf("%s SisterCelineString failed: %v", tc.name, err)
		}
		for _, want := range tc.wants {
			if !strings.Contains(got, want) {
				t.Fatalf("%s output missing %q:\n%s", tc.name, want, got)
			}
		}
	}
}

func TestSisterCelineBoundedSearchReportsNoRelation(t *testing.T) {
	got, err := SisterCelineString("1/(n^2+k^2+1)", "n", "k", "1")
	if err != nil {
		t.Fatalf("SisterCelineString unsupported rational failed: %v", err)
	}
	for _, want := range []string{"result = no k-free Sister Celine recurrence", "proper_term_bound = unavailable"} {
		if !strings.Contains(got, want) {
			t.Fatalf("unsupported output missing %q:\n%s", want, got)
		}
	}
}
