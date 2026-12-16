package polynomial

import (
	"strings"
	"testing"
)

func TestIntegrateString_Degree6RealBinomialRationalFastPath(t *testing.T) {
	testCases := []struct {
		name string
		expr string
	}{
		{name: "UnitScale", expr: "1/(x^6+1)"},
		{name: "ScaledDenominator", expr: "3/(2*x^6+2)"},
	}

	for _, tc := range testCases {
		t.Run(tc.name, func(t *testing.T) {
			got, err := IntegrateStringWithDisplayMode(tc.expr, "x", AlgebraicLogDisplayExplicit)
			if err != nil {
				t.Fatalf("IntegrateStringWithDisplayMode(%q) error: %v", tc.expr, err)
			}
			if strings.Contains(got, "Σ_{") {
				t.Fatalf("expected explicit real closed form, got %q", got)
			}
			if !strings.Contains(got, "arctan(") || !strings.Contains(got, "log(") {
				t.Fatalf("expected arctan/log output, got %q", got)
			}
			verifyIntegralNoSkip(t, tc.expr, got)
		})
	}
}
