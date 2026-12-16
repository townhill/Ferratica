package polynomial

import (
	"strings"
	"testing"
)

func TestInverseCotExponentialReciprocal(t *testing.T) {
	cases := []struct {
		name       string
		integrand  string
		wantTokens []string
		verify     bool
	}{
		{
			name:       "rubi_e_power",
			integrand:  "acot(e^x)/e^x",
			wantTokens: []string{"acot(e^x)", "- x", "log(1 + e^(2*x))"},
		},
		{
			name:       "exp_call",
			integrand:  "arccot(exp(x))/exp(x)",
			wantTokens: []string{"arccot(exp(x))", "- x", "log(1+exp(2*x))"},
			verify:     true,
		},
		{
			name:       "scaled_exp_call",
			integrand:  "arccot(exp(2*x))/exp(2*x)",
			wantTokens: []string{"arccot(exp(2*x))", "- x", "log(1+exp(4*x))"},
			verify:     true,
		},
	}

	for _, tc := range cases {
		tc := tc
		t.Run(tc.name, func(t *testing.T) {
			got, err := IntegrateString(tc.integrand, "x")
			if err != nil {
				t.Fatalf("IntegrateString(%q) error: %v", tc.integrand, err)
			}
			if IsNoElementaryAnswerOutput(got) {
				t.Fatalf("IntegrateString(%q) = %q, want elementary primitive", tc.integrand, got)
			}
			for _, token := range tc.wantTokens {
				if !strings.Contains(got, token) {
					t.Fatalf("IntegrateString(%q) = %q, missing %q", tc.integrand, got, token)
				}
			}
			if tc.verify {
				verifyResult(t, tc.integrand, got, "x")
			}
		})
	}
}
