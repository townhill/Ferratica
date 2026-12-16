package polynomial

import (
	"strings"
	"testing"
)

func TestIntegrateString_DghbElementaryRegressions(t *testing.T) {
	testCases := []struct {
		expr          string
		expectedExact string
		verifyDiff    bool
	}{
		{expr: "sin(2*pi)", expectedExact: "0", verifyDiff: false},
		{expr: "cos(2*pi)", expectedExact: "x", verifyDiff: false},
		{expr: "x*exp(x)*sin(x)", verifyDiff: true},
		{expr: "x*exp(x)*cos(x)", verifyDiff: true},
		{expr: "exp(x)*sinh(x)", verifyDiff: true},
		{expr: "exp(x)*cosh(x)", verifyDiff: true},
		{expr: "exp(2*x)*sinh(x)", verifyDiff: true},
		{expr: "exp(2*x)*cosh(x)", verifyDiff: true},
	}

	for _, tc := range testCases {
		t.Run(tc.expr, func(t *testing.T) {
			got, err := IntegrateString(tc.expr, "x")
			if err != nil {
				t.Fatalf("IntegrateString(%q) returned error: %v", tc.expr, err)
			}
			if IsNoElementaryAnswerOutput(got) {
				t.Fatalf("IntegrateString(%q) unexpectedly returned non-elementary: %s", tc.expr, got)
			}
			if tc.expectedExact != "" && strings.TrimSpace(got) != tc.expectedExact {
				t.Fatalf("IntegrateString(%q) = %q, want %q", tc.expr, got, tc.expectedExact)
			}
			if !tc.verifyDiff {
				return
			}

			ver := VerifyByDifferentiation(tc.expr, got, "x")
			if ver == nil {
				t.Fatalf("VerifyByDifferentiation returned nil for expr=%q result=%q", tc.expr, got)
			}
			if !ver.Valid {
				t.Fatalf("verification failed for expr=%q result=%q: %s", tc.expr, got, ver.Details)
			}
		})
	}
}
