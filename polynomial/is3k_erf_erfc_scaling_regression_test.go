package polynomial

import (
	"testing"
)

func TestIntegrateString_Is3k_ErfErfcScalingRegressions(t *testing.T) {
	testCases := []string{
		"erf(x)",
		"erf(2*x)",
		"erfc(x)",
		"erfc(2*x)",
		"x*erf(x)",
		"x*erfc(x)",
	}

	for _, expr := range testCases {
		t.Run(expr, func(t *testing.T) {
			got, err := IntegrateString(expr, "x")
			if err != nil {
				t.Fatalf("IntegrateString(%q) returned error: %v", expr, err)
			}
			if IsNoElementaryAnswerOutput(got) {
				t.Fatalf("IntegrateString(%q) unexpectedly returned non-elementary: %s", expr, got)
			}

			ver := VerifyByDifferentiation(expr, got, "x")
			if ver == nil {
				t.Fatalf("VerifyByDifferentiation returned nil for expr=%q result=%q", expr, got)
			}
			if !ver.Valid {
				t.Fatalf("verification failed for expr=%q result=%q: %s", expr, got, ver.Details)
			}
		})
	}
}
