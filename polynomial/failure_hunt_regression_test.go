package polynomial_test

import (
	"strings"
	"testing"

	_ "ferratica/algebraic"
	"ferratica/polynomial"
)

func TestFailureHuntRegressions_WrongOrMalformedOutputs(t *testing.T) {
	cases := []struct {
		name string
		expr string
	}{
		{
			name: "SinMinusSqrtQuadratic",
			expr: "sin(x)-sqrt(x^2+1)",
		},
		{
			name: "CosMinusNestedSinMinusSqrtQuadratic",
			expr: "cos(x)-(sin(x)-sqrt(x^2+1))",
		},
		{
			name: "ArctanMinusCos_NoSentinelLeak",
			expr: "1/(x^2+1)-cos(x)",
		},
		{
			name: "SinMinusCosMinusInvQuartic_NoSentinelLeak",
			expr: "((sin(x))-(cos(x)))-((1/(x^2+1))*(1/(x^2+1)))",
		},
		{
			name: "ExpTimesPolyPlusCos",
			expr: "exp(x)*(x^3+cos(x))",
		},
		{
			name: "ExpPlusPolyTimesSin",
			expr: "exp(x)+x^3*sin(x)",
		},
	}

	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			got, err := polynomial.IntegrateString(tc.expr, "x")
			if err != nil {
				t.Fatalf("IntegrateString(%q) error: %v", tc.expr, err)
			}
			if polynomial.IsNoElementaryAnswerOutput(got) {
				t.Fatalf("IntegrateString(%q) returned non-elementary marker: %q", tc.expr, got)
			}
			if strings.Contains(got, "Non -") || strings.Contains(got, "elementary*integral") {
				t.Fatalf("IntegrateString(%q) leaked malformed sentinel into output: %q", tc.expr, got)
			}

			ver := polynomial.VerifyByDifferentiation(tc.expr, got, "x")
			if ver == nil {
				t.Fatalf("VerifyByDifferentiation returned nil for expr=%q result=%q", tc.expr, got)
			}
			if !ver.Valid {
				t.Fatalf("VerifyByDifferentiation failed for expr=%q result=%q: %s", tc.expr, got, ver.Details)
			}
		})
	}
}
