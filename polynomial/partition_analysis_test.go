package polynomial

import (
	"strings"
	"testing"
)

func TestPartitionGeneratingFunctionString(t *testing.T) {
	cases := []struct {
		name string
		args []string
		want []string
	}{
		{
			name: "parts_le_m",
			args: []string{"parts_le_m", "4"},
			want: []string{"p_4(n)", "1/((1-q)*(1-q^2)*(1-q^3)*(1-q^4))"},
		},
		{
			name: "exact_distinct_m",
			args: []string{"exact_distinct_m", "3"},
			want: []string{"Q_3(n)", "q^6/((1-q)*(1-q^2)*(1-q^3))"},
		},
		{
			name: "gap_exact_m",
			args: []string{"gap_exact_m", "3", "2", "1"},
			want: []string{"Q_3^(2,1)(n)", "q^9/((1-q)*(1-q^2)*(1-q^3))"},
		},
		{
			name: "rogers_ramanujan_1",
			args: []string{"rogers_ramanujan_1"},
			want: []string{"sum_{r>=0} q^(r^2)/(q;q)_r", "1/((q;q^5)_infty*(q^4;q^5)_infty)"},
		},
	}
	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			got, err := PartitionGeneratingFunctionString(tc.args[0], tc.args[1:]...)
			if err != nil {
				t.Fatalf("PartitionGeneratingFunctionString returned error: %v", err)
			}
			for _, want := range tc.want {
				if !strings.Contains(got, want) {
					t.Fatalf("expected %q in output:\n%s", want, got)
				}
			}
		})
	}
}

func TestPartitionIdentityString(t *testing.T) {
	got, err := PartitionIdentityString("euler_odd_distinct")
	if err != nil {
		t.Fatalf("PartitionIdentityString returned error: %v", err)
	}
	for _, want := range []string{"Euler odd-distinct", "prod_{r>=1}(1+q^r)", "coefficients are equal"} {
		if !strings.Contains(got, want) {
			t.Fatalf("expected %q in output:\n%s", want, got)
		}
	}

	got, err = PartitionIdentityString("not_divisible_by_m_vs_multiplicity", "3")
	if err != nil {
		t.Fatalf("PartitionIdentityString bounded multiplicity returned error: %v", err)
	}
	for _, want := range []string{"m = 3", "no part occurs more than 2 times", "prod_{r>=1} (1-q^(3*r))/(1-q^r)"} {
		if !strings.Contains(got, want) {
			t.Fatalf("expected %q in output:\n%s", want, got)
		}
	}
}

func TestPartitionOmegaRuleString(t *testing.T) {
	got, err := PartitionOmegaRuleString("two_positive_one_negative")
	if err != nil {
		t.Fatalf("PartitionOmegaRuleString returned error: %v", err)
	}
	for _, want := range []string{"Omega_ge", "(1-x*y*z)", "Proposition 11.3.1(b)"} {
		if !strings.Contains(got, want) {
			t.Fatalf("expected %q in output:\n%s", want, got)
		}
	}
}

func TestPartitionOmegaReduceString(t *testing.T) {
	got, err := PartitionOmegaReduceString("1/((1-lambda*x)*(1-y/lambda))")
	if err != nil {
		t.Fatalf("PartitionOmegaReduceString basic returned error: %v", err)
	}
	for _, want := range []string{"omega_rule = basic", "1/((1-x)*(1-x*y))", "Lemma 11.2.1"} {
		if !strings.Contains(got, want) {
			t.Fatalf("expected %q in output:\n%s", want, got)
		}
	}

	got, err = PartitionOmegaReduceString("1/((1-lambda*x)*(1-y1/lambda)*(1-y2/lambda))")
	if err != nil {
		t.Fatalf("PartitionOmegaReduceString many-negative returned error: %v", err)
	}
	for _, want := range []string{"many_negative_j2", "1/((1-x)*(1-x*y1)*(1-x*y2))"} {
		if !strings.Contains(got, want) {
			t.Fatalf("expected %q in output:\n%s", want, got)
		}
	}

	if _, err := PartitionOmegaReduceString("1/(1-lambda*x-y/lambda)"); err == nil {
		t.Fatalf("expected unsupported Omega form to fail")
	}
}

func TestPartitionGFCheckString(t *testing.T) {
	cases := []struct {
		name  string
		args  []string
		wants []string
	}{
		{name: "parts_le_m", args: []string{"parts_le_m", "10", "3"}, wants: []string{"verified_through = q^10", "q^6:7"}},
		{name: "exact_distinct_m", args: []string{"exact_distinct_m", "12", "3"}, wants: []string{"exactly 3 distinct parts", "q^6:1"}},
		{name: "gap_exact_m", args: []string{"gap_exact_m", "12", "3", "2", "1"}, wants: []string{"adjacent gaps >= 2", "q^9:1"}},
		{name: "triangle_perimeter", args: []string{"triangle_perimeter", "12"}, wants: []string{"integer triangles", "q^3:1"}},
	}
	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			got, err := PartitionGFCheckString(tc.args[0], tc.args[1], tc.args[2:]...)
			if err != nil {
				t.Fatalf("PartitionGFCheckString returned error: %v", err)
			}
			for _, want := range tc.wants {
				if !strings.Contains(got, want) {
					t.Fatalf("expected %q in output:\n%s", want, got)
				}
			}
		})
	}
}

func TestPartitionGraphicalDataString(t *testing.T) {
	for topic, wants := range map[string][]string{
		"conjugate": {"Ferrers diagram conjugation", "exactly m parts <-> partitions of n with largest part m"},
		"durfee":    {"Durfee-square decomposition", "q^(r^2)/((q;q)_r*(q;q)_r)"},
		"frobenius": {"Frobenius symbol", "constant term of (-x*q;q)_infty*(-x^(-1);q)_infty"},
	} {
		got, err := PartitionGraphicalDataString(topic)
		if err != nil {
			t.Fatalf("PartitionGraphicalDataString(%s) returned error: %v", topic, err)
		}
		for _, want := range wants {
			if !strings.Contains(got, want) {
				t.Fatalf("expected %q in output:\n%s", want, got)
			}
		}
	}
}

func TestPartitionCongruenceString(t *testing.T) {
	got, err := PartitionCongruenceString("5")
	if err != nil {
		t.Fatalf("PartitionCongruenceString returned error: %v", err)
	}
	for _, want := range []string{"p(5*n+4) == 0 mod 5", "(q^5;q^5)_infty^5", "explicit factor 5"} {
		if !strings.Contains(got, want) {
			t.Fatalf("expected %q in output:\n%s", want, got)
		}
	}

	if _, err := PartitionCongruenceString("11"); err == nil {
		t.Fatalf("expected unsupported congruence modulus to fail")
	}
}
