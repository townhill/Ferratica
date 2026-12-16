package polynomial

import (
	"os"
	"runtime"
	"testing"
	"time"

	"ferratica/internal/loadbudget"
)

// Ferratica-481il, end to end: acsc(x)/(x*(1+x)^(3/2)) and the 5/2 sibling did not finish (the 5/2 row
// ran for over 900 s). Every row runs in a child process. What fails without the fix is the ALLOCATION ceiling
// (loadbudget stretches a wall clock 8x under the shard gate, TotalAlloc does not depend on the load). "before"
// is the figure at 1852d9c04, where "> n" means stopped after 45 s. To see a row's figures, run its child alone:
// BL_POLY_SUBPROC_CASE='481il/<integrand>' with -run TestBLSubprocessWorker -v.
//
// The two reported rows and the asec row (Ferratica-8rv3v) take 30-130 s, so they are opt-in. The other
// rows are the by-parts steps inside them and their variations, and they carry the ceilings in the gate.

type pin481ilRow struct {
	integrand string
	slow      bool // opt-in: BL_SLOW_TESTS=1
	answered  bool // a verified answer; otherwise the undecided text
	maxGiB    float64
}

const (
	// Last-resort hang bounds, not speed assertions.
	pin481ilBound     = 60 * time.Second
	pin481ilSlowBound = 600 * time.Second
)

// The points are off the real axis, where no radicand of these tests lies on its branch cut.
var pin481ilPoints = []complex128{0.45 + 0.12i, 1.7 - 0.3i, -0.9 + 0.2i, -2.3 - 0.4i}

var pin481ilRows = []pin481ilRow{
	{integrand: "acsc(x^2-1)/(x-1)", maxGiB: 5},             // 1.1; > 41 before
	{integrand: "asec(x^2-1)/(x-1)", maxGiB: 5},             // 1.1; > 41 before
	{integrand: "acsc(x^2-1)/(x+1)", maxGiB: 6},             // 1.9; > 41 before
	{integrand: "acsc(x^2-2)/(x-1)", maxGiB: 5},             // 0.8; 33 before
	{integrand: "acsc(x)/(x-1)", answered: true, maxGiB: 3}, // 0.25; 16 before
	{integrand: "asec(x)/(x-1)", answered: true, maxGiB: 3}, // 0.18; 8.0 before
	// Before 8rv3v: 63, 311 and 253. Its four parts are pinned one by one in the *_8rv3v and *_ugvx tests.
	{integrand: "acsc(x)/(x*(1+x)^(3/2))", slow: true, maxGiB: 30},  // 19 in 30 s; stopped at 372 in 280 s before
	{integrand: "asec(x)/(x*(1+x)^(3/2))", slow: true, maxGiB: 105}, // 69 in 130 s
	{integrand: "acsc(x)/(x*(1+x)^(5/2))", slow: true, maxGiB: 55},  // 35 in 60 s; stopped at 369 in 280 s before
}

func init() {
	for _, row := range pin481ilRows {
		BLRegisterSubprocCase(blPolySubprocKey("481il", row.integrand), func(t *testing.T) { checkPin481ilRow(t, row) })
	}
}

func checkPin481ilRow(t *testing.T, row pin481ilRow) {
	t.Helper()
	var before, after runtime.MemStats
	runtime.ReadMemStats(&before)
	got, err := IntegrateStringWithParams(row.integrand, "x", nil)
	runtime.ReadMemStats(&after)
	if err != nil {
		t.Fatalf("%s: %v", row.integrand, err)
	}
	gib := float64(after.TotalAlloc-before.TotalAlloc) / (1 << 30)
	t.Logf("%s: %.2f GiB allocated", row.integrand, gib)
	if gib > row.maxGiB {
		t.Errorf("%s allocated %.1f GiB, above the %.0f GiB ceiling: the by-parts repeats are back", row.integrand, gib, row.maxGiB)
	}
	if !row.answered {
		if got != UndecidedIntegralText {
			t.Errorf("%s: got %q, want the undecided text (a decline is neither an answer nor a proof)", row.integrand, got)
		}
		return
	}
	if IsNoElementaryAnswerOutput(got) {
		t.Fatalf("%s lost its answer: %q", row.integrand, got)
	}
	verdict, err := verifyByComplexADAt(got, row.integrand, "x", nil, pin481ilPoints)
	if err != nil {
		t.Fatalf("%s: %v", row.integrand, err)
	}
	if verdict.checked != len(pin481ilPoints) || verdict.worst > 1e-6 {
		t.Errorf("%s: the answer %q does not differentiate back: %+v", row.integrand, got, verdict)
	}
}

func TestAcscHalfPowerRowsFinish481il(t *testing.T) {
	for _, row := range pin481ilRows {
		t.Run(row.integrand, func(t *testing.T) {
			bound := pin481ilBound
			if row.slow {
				if os.Getenv("BL_SLOW_TESTS") != "1" {
					t.Skip("set BL_SLOW_TESTS=1: this row takes 30-130 s")
				}
				bound = pin481ilSlowBound
			}
			BLRunBounded(t, blPolySubprocKey("481il", row.integrand), loadbudget.Scale(bound))
		})
	}
}
