package polynomial

import (
	"testing"
	"time"
)

func TestIntegrateExpRationalSubstitutionDenominatorOnly(t *testing.T) {
	tests := []string{
		"1/(1 + exp(x) + exp(2*x))",
		"1/(2 + exp(x))",
		"1/(1 + exp(3*x))",
		"1/(exp(x))",
	}
	for _, expr := range tests {
		t.Run(expr, func(t *testing.T) {
			got, err := IntegrateString(expr, "x")
			if err != nil {
				t.Fatalf("IntegrateString(%q) error: %v", expr, err)
			}
			if IsNoElementaryAnswerOutput(got) {
				t.Fatalf("IntegrateString(%q) returned non-elementary: %q", expr, got)
			}
			if ver := VerifyByDifferentiation(expr, got, "x"); ver == nil || !ver.Valid {
				t.Fatalf("IntegrateString(%q) = %q failed verification: %#v", expr, got, ver)
			}
		})
	}
}

func TestIntegrateExpRationalSubstitutionPreservesNumeratorCases(t *testing.T) {
	tests := []string{
		"exp(x)/(exp(x) + 2)",
		"exp(2*x)/(exp(x) + 1)",
		"exp(x)/(exp(3*x) + 1)",
	}
	for _, expr := range tests {
		t.Run(expr, func(t *testing.T) {
			got, err := IntegrateString(expr, "x")
			if err != nil {
				t.Fatalf("IntegrateString(%q) error: %v", expr, err)
			}
			if IsNoElementaryAnswerOutput(got) {
				t.Fatalf("IntegrateString(%q) returned non-elementary: %q", expr, got)
			}
			if ver := VerifyByDifferentiation(expr, got, "x"); ver == nil || !ver.Valid {
				t.Fatalf("IntegrateString(%q) = %q failed verification: %#v", expr, got, ver)
			}
		})
	}
}

var expRationalSubstitutionCases = []string{
	"1/(exp(x) + exp(-x))",
	"1/(exp(2*x) + exp(-2*x))",
	"exp(x)/(1 + exp(-x))",
}

// Ferratica-2hdo/xfts: process isolation replaces an unjoined goroutine raced against
// time.After. Only PASS/FAIL crosses the process boundary, so each ROW is registered as its own
// case and each subtest becomes a single bounded call. The bound is a LAST-RESORT HANG BOUND,
// not a performance assertion.
func init() {
	for _, expr := range expRationalSubstitutionCases {
		expr := expr
		BLRegisterSubprocCase(blPolySubprocKey("exp-rational-substitution", expr), func(t *testing.T) {
			got, err := IntegrateString(expr, "x")
			if err != nil {
				t.Fatalf("IntegrateString(%q) error: %v", expr, err)
			}
			if IsNoElementaryAnswerOutput(got) {
				t.Fatalf("IntegrateString(%q) returned non-elementary: %q", expr, got)
			}
			if ver := VerifyByDifferentiation(expr, got, "x"); ver == nil || !ver.Valid {
				t.Fatalf("IntegrateString(%q) = %q failed verification: %#v", expr, got, ver)
			}
		})
	}
}

func TestIntegrateExpRationalSubstitutionLaurentPowers(t *testing.T) {
	for _, expr := range expRationalSubstitutionCases {
		expr := expr
		t.Run(expr, func(t *testing.T) {
			BLRunBounded(t, blPolySubprocKey("exp-rational-substitution", expr),
				parallelLoadTimeout(120*time.Second))
		})
	}
}
