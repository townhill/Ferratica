package polynomial

import (
	"strings"
	"testing"
	"time"
)

// Regression for Ferratica-f4wm: integrating 1/(1-x^4+x^8) produced its answer
// (exact-core verified in the working field) but the process never returned, because the
// service-level re-verification of the heuristically-formatted public result differentiated
// the Rothstein-Trager splitting-field form (nested radicals + complex algebraic constants),
// whose common-denominator simplification blows up super-polynomially.
//
// verifyByDifferentiationGuarded now skips those display forms before invoking the
// uncancellable verifier, so IntegrateString must return.
var resultVerificationTimeoutCases = []string{
	"1/(1-x^4+x^8)",
	"1/(x^8-x^4+1)",
}

// Ferratica-2hdo/xfts: process isolation replaces an unjoined goroutine raced against
// time.After. Only PASS/FAIL crosses the process boundary, so each ROW is registered as its own
// case and each subtest becomes a single bounded call. The bound is a LAST-RESORT HANG BOUND,
// not a performance assertion.
func init() {
	for _, expr := range resultVerificationTimeoutCases {
		expr := expr
		BLRegisterSubprocCase(blPolySubprocKey("result-verification-timeout", expr), func(t *testing.T) {
			got, err := IntegrateString(expr, "x", NoOpTracer{})
			if err != nil {
				t.Fatalf("IntegrateString(%q) error: %v", expr, err)
			}
			if strings.TrimSpace(got) == "" {
				t.Fatalf("empty result for %q", expr)
			}
		})
	}
}

func TestResultVerificationTimeout_DoesNotHang(t *testing.T) {
	for _, expr := range resultVerificationTimeoutCases {
		expr := expr
		t.Run(expr, func(t *testing.T) {
			BLRunBounded(t, blPolySubprocKey("result-verification-timeout", expr),
				parallelLoadTimeout(120*time.Second))
		})
	}
}
