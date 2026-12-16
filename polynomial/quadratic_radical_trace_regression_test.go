package polynomial

import (
	"strings"
	"testing"
	"time"
)

var quadraticRadicalTraceCases = []string{
	"sqrt(2-x-x^2)/x^2",         // repeated real off-curve pole
	"sqrt(9-x^2)/((1-x)*(2-x))", // two simple real off-curve poles
	"sqrt(2-x^2)/((1-x)*(2-x))", // real pole outside the radicand interval
}

// Ferratica-2hdo/xfts: process isolation replaces an unjoined goroutine raced against
// time.After. Only PASS/FAIL crosses the process boundary, so each ROW is registered as its own
// case and each subtest becomes a single bounded call. The table is hoisted so the registration
// and the test cannot drift apart. The bound is a LAST-RESORT HANG BOUND.
func init() {
	for _, expr := range quadraticRadicalTraceCases {
		expr := expr
		BLRegisterSubprocCase(blPolySubprocKey("quadratic-radical-trace", expr), func(t *testing.T) {
			got, err := IntegrateString(expr, "x", NoOpTracer{})
			if err != nil {
				t.Fatalf("IntegrateString(%q) returned error: %v", expr, err)
			}
			if IsNoElementaryAnswerOutput(got) {
				t.Fatalf("expected elementary quadratic-radical primitive, got %q", got)
			}
			if !strings.Contains(got, "sqrt(") {
				t.Fatalf("expected sqrt-containing quadratic-radical primitive, got %q", got)
			}
			if !verifyAntiderivativeNumeric(expr, got, "x", nil) {
				t.Fatalf("IntegrateString(%q) produced non-verifying primitive: %q", expr, got)
			}
		})
	}
}

func TestIntegrateString_QuadraticRadicalTraceDoesNotReverifyDisplay(t *testing.T) {
	for _, expr := range quadraticRadicalTraceCases {
		expr := expr
		t.Run(expr, func(t *testing.T) {
			BLRunBounded(t, blPolySubprocKey("quadratic-radical-trace", expr),
				parallelLoadTimeout(120*time.Second))
		})
	}
}
