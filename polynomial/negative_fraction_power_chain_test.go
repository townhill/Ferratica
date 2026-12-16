package polynomial

import (
	"strings"
	"testing"
)

// Regression for Ferratica-wstt.  The two-linear-radicand quotient
// route historically exposed a raw t-space chain containing a rational
// expression raised to a negative integer power.  The expression is just a
// rational function in t over the parameter field, so the core integrator must
// handle it exactly; it must not depend on the caller expanding the same
// expression into one denominator first.
func TestIntegrateString_NegativeFractionPowerChain(t *testing.T) {
	cases := []struct {
		name      string
		integrand string
		variable  string
		params    []string
	}{
		{
			name:      "two-linear-radicand-transformed-chain",
			integrand: "1/t^3*((a*d - b*c)/(d*t^2 - b))^(-4)*((-((a*d - b*c)))*2*t)/(d*t^2 - b)^2",
			variable:  "t",
			params:    []string{"a", "b", "c", "d"},
		},
		{
			name:      "same-chain-canonical-rational-form",
			integrand: "(-2*b^2 + 4*t^2*d*b - 2*t^4*d^2)/(t^2*d^3*a^3 - 3*t^2*d^2*c*b*a^2 + 3*t^2*d*c^2*b^2*a - t^2*c^3*b^3)",
			variable:  "t",
			params:    []string{"a", "b", "c", "d"},
		},
		{
			name:      "minimal-negative-fraction-power",
			integrand: "((t+1)/(t+2))^(-4)",
			variable:  "t",
		},
	}

	for _, tc := range cases {
		tc := tc
		t.Run(tc.name, func(t *testing.T) {
			got, err := IntegrateStringWithParams(tc.integrand, tc.variable, tc.params)
			if err != nil {
				t.Fatalf("IntegrateStringWithParams error: %v", err)
			}
			if strings.TrimSpace(got) == "" || IsNoElementaryAnswerOutput(got) {
				t.Fatalf("expected elementary primitive, got %q", got)
			}
			if ver := VerifyByDifferentiation(tc.integrand, got, tc.variable); ver == nil || !ver.Valid {
				details := "<nil>"
				if ver != nil {
					details = ver.Details
				}
				t.Fatalf("primitive failed exact differentiation check:\nintegrand=%s\nprimitive=%s\ndetails=%s", tc.integrand, got, details)
			}
		})
	}
}
