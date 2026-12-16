package polynomial_test

import (
	"strings"
	"testing"
	"time"

	"ferratica/polynomial"
)

// Ferratica-2hdo/xfts: process isolation replaces an unjoined goroutine raced against
// time.After. The integrator's TimeLimit is cooperative and cannot interrupt a single exact
// operation, so a timed-out worker used to keep running beside every later test. The bound below
// is a LAST-RESORT HANG BOUND, not a performance assertion.
func init() {
	polynomial.BLRegisterSubprocCase("deep-chain-rule/DeepNestedChainRule", func(t *testing.T) {
		out, err := polynomial.IntegrateString("cos(sin(sin(x)))*cos(sin(x))*cos(x)", "x")
		if err != nil {
			t.Fatalf("IntegrateString returned error: %v", err)
		}
		if !strings.Contains(out, "sin(sin(sin(x)))") {
			t.Fatalf("unexpected primitive: %s", out)
		}
	})
}

func TestIntegrateString_DeepNestedChainRule_NoTimeout(t *testing.T) {
	polynomial.BLRunBounded(t, "deep-chain-rule/DeepNestedChainRule",
		polynomial.ParallelLoadTimeout(120*time.Second))
}
