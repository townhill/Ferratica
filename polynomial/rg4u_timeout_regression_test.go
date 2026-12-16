package polynomial

import (
	"testing"
	"time"
)

// Ferratica-2hdo/xfts: process isolation replaces an unjoined goroutine raced against
// time.After. The integrator's TimeLimit is cooperative and cannot interrupt a single exact
// operation, so a timed-out worker used to keep running beside every later test. The bound below
// is a LAST-RESORT HANG BOUND; any genuine speed assertion travels into the child with the work.
func init() {
	BLRegisterSubprocCase("rg4u-timeout/TripleSinProductFastPath", func(t *testing.T) {
		const expr = "sin(x)*sin(2*x)*sin(3*x)"
		start := time.Now()
		got, err := IntegrateString(expr, "x")
		if err != nil {
			t.Fatalf("IntegrateString returned error: %v", err)
		}
		if IsNoElementaryAnswerOutput(got) {
			t.Fatalf("expected elementary result, got: %s", got)
		}

		ver := VerifyByDifferentiation(expr, got, "x")
		if ver == nil || !ver.Valid {
			details := ""
			if ver != nil {
				details = ver.Details
			}
			t.Fatalf("verification failed for result %q: %s", got, details)
		}

		// The fast-path SPEED assertion is the point of this regression, so it runs here in
		// the child alongside the work rather than being replaced by the guard's hang bound.
		elapsed := time.Since(start)
		if limit := parallelLoadTimeout(2 * time.Second); elapsed > limit {
			t.Fatalf("expected fast-path runtime under %v, got %v", limit, elapsed)
		}
	})
}

func TestIntegrateString_Rg4u_TripleSinProductFastPath(t *testing.T) {
	BLRunBounded(t, "rg4u-timeout/TripleSinProductFastPath", parallelLoadTimeout(120*time.Second))
}
