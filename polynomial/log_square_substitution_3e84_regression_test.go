package polynomial

import (
	"testing"
)

func Test3e84_LogSquareSubstitutionAvoidsResidueReduceFailure(t *testing.T) {
	cases := []string{
		"1/(x*(1+log(x)^2))",
		"1/(x*(log(x)^2+1))",
		"1/(x*(1-log(x)^2))",
		"log(x)/(x*(1+log(x)^2))",
		"2*log(x)/(x*(1+log(x)^2))",
		"log(x)/(x*(1-log(x)^2))",
		"log(x)/(x*(log(x)^2-1))",
	}

	for _, expr := range cases {
		expr := expr
		t.Run(expr, func(t *testing.T) {
			got, err := IntegrateString(expr, "x")
			if err != nil {
				t.Fatalf("IntegrateString(%q) error: %v", expr, err)
			}
			if IsNoElementaryAnswerOutput(got) {
				t.Fatalf("expected elementary antiderivative for %q, got %q", expr, got)
			}
			verifyIntegralNoSkip(t, expr, got)
		})
	}
}
