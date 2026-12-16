package polynomial

import (
	"strings"
	"testing"
	"time"
)

// Ferratica-2hdo/xfts: process isolation replaces an unjoined goroutine raced against
// time.After. The integrator's TimeLimit is cooperative and cannot interrupt a single exact
// operation, so a timed-out worker used to keep running beside every later test. The bound below
// is a LAST-RESORT HANG BOUND, not a performance assertion.
func init() {
	BLRegisterSubprocCase("rational-hang/HighDegreeResidue", func(t *testing.T) {
		const expr = "(49*x^7-11*x^5+x)/(-4*x^2+57+x^15)"

		got, err := IntegrateString(expr, "x")
		if err != nil {
			t.Fatalf("IntegrateString(%q) error: %v", expr, err)
		}
		if IsNoElementaryAnswerOutput(got) {
			t.Fatalf("IntegrateString(%q) returned non-elementary, expected rational/log form", expr)
		}
		if !strings.Contains(got, "log(") && !strings.Contains(got, "Σ_{") {
			t.Fatalf("IntegrateString(%q) = %q, expected logarithmic residue output", expr, got)
		}
	})
}

func TestIntegrateString_RationalHighDegreeResidue_NoVerificationHang(t *testing.T) {
	BLRunBounded(t, "rational-hang/HighDegreeResidue", parallelLoadTimeout(120*time.Second))
}
