package polynomial

import (
	"os"
	"runtime"
	"strings"
	"testing"
	"time"

	"ferratica/internal/loadbudget"
)

// Ferratica-l50rt, end to end: RUBI 4.3.4 line 50, tan(d+e*x)^2/(a+b*tan(d+e*x)^2+c*tan(d+e*x)^4)^(3/2),
// went from about 8 s to 23-31 s once PR 459 let its residue interpolations finish. Two fixes bring it back:
//   - the subresultant PRS no longer forms the pseudo-quotient of its last, constant remainder, which nothing
//     reads (pseudo_remainder_l50rt_test.go);
//   - the pole-diversion retry runs the polynomial route on the remainder the first pass diverted, instead of
//     the whole router again (algebraic/pole_retry_seed_l50rt_test.go).
//
// Each row runs in a child process and carries an ALLOCATION ceiling, which does not depend on the machine's
// load. The figures are GiB at 8a7868fa0 ("before") and with both fixes; the answers are byte-identical. The
// rows take 10-30 s alone, so they are opt-in (BL_SLOW_TESTS=1). To see a row's figures, run its child alone:
// BL_POLY_SUBPROC_CASE='l50rt/<integrand>' with -run TestBLSubprocessWorker -v.

type l50rtRow struct {
	integrand string
	maxGiB    float64
}

const l50rtRowBound = 600 * time.Second // a last-resort hang bound, not a speed assertion

var l50rtRowParams = []string{"a", "b", "c", "d", "e"}

var l50rtRows = []l50rtRow{
	{integrand: "tan(d+e*x)^2/(a+b*tan(d+e*x)^2+c*tan(d+e*x)^4)^(3/2)", maxGiB: 10}, // 6.9; 15.0 before (line 50)
	{integrand: "tan(x)^2/(a+b*tan(x)^2+c*tan(x)^4)^(3/2)", maxGiB: 11},             // 7.3; 18.6 before
	{integrand: "1/(a+b*tan(d+e*x)^2+c*tan(d+e*x)^4)^(3/2)", maxGiB: 16},            // 11.1; 22.3 before
	{integrand: "tan(d+e*x)^4/(a+b*tan(d+e*x)^2+c*tan(d+e*x)^4)^(3/2)", maxGiB: 12}, // 7.8; 16.9 before
}

func init() {
	for _, row := range l50rtRows {
		BLRegisterSubprocCase(blPolySubprocKey("l50rt", row.integrand), func(t *testing.T) { checkL50rtRow(t, row) })
	}
}

func checkL50rtRow(t *testing.T, row l50rtRow) {
	t.Helper()
	var before, after runtime.MemStats
	runtime.ReadMemStats(&before)
	got, err := IntegrateStringWithParams(row.integrand, "x", l50rtRowParams)
	runtime.ReadMemStats(&after)
	if err != nil {
		t.Fatalf("%s: %v", row.integrand, err)
	}
	gib := float64(after.TotalAlloc-before.TotalAlloc) / (1 << 30)
	t.Logf("%s: %.2f GiB allocated", row.integrand, gib)
	if gib > row.maxGiB {
		t.Errorf("%s allocated %.1f GiB, above the %.0f GiB ceiling: a repeated residue interpolation or PRS quotient is back",
			row.integrand, gib, row.maxGiB)
	}
	// Each row is answered in elliptic integrals (the elementary part through the tangent chart); a decline
	// here would be a lost answer, not a speed-up.
	if got == UndecidedIntegralText || IsNoElementaryAnswerOutput(got) || !strings.Contains(got, "elliptic_") {
		t.Errorf("%s lost its answer: %.300q", row.integrand, got)
	}
}

func TestTanQuarticThreeHalvesRowsAllocationL50rt(t *testing.T) {
	if os.Getenv("BL_SLOW_TESTS") != "1" {
		t.Skip("set BL_SLOW_TESTS=1: each row takes 10-30 s")
	}
	for _, row := range l50rtRows {
		t.Run(row.integrand, func(t *testing.T) {
			BLRunBounded(t, blPolySubprocKey("l50rt", row.integrand), loadbudget.Scale(l50rtRowBound))
		})
	}
}
