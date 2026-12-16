// Package loadbudget scales test wall-clock guards by the parallelism the shard gate is actually
// running at.
//
// WHY THIS EXISTS. A test that guards "this must terminate" with a fixed wall clock is measuring
// the machine, not the code. Under ./scripts/test_polynomial_shards.sh --all --total 8 --parallel
// eight shards compete for cores, so a case that takes 110s alone can take 170s+ — and a guard set
// at 120s fails for reasons that have nothing to do with the change under test.
//
// That is not hypothetical. In the 2026-08-20/21 session, fixed wall-clock guards produced SEVEN
// distinct false signals across four separate beads, three of them costing full attribution
// investigations (worktree baselines, repeated suite runs) to establish that a change with no
// performance effect had not caused them. Ferratica-qbz6 and Ferratica-924g record
// two of them.
//
// SCALING ONLY LOOSENS, AND ONLY UNDER LOAD. With POLY_SHARD_PARALLELISM unset the returned budget
// is exactly the one written at the call site, so focused runs are unchanged and a real hang still
// fails fast. The multiplier is capped so a guard cannot become unbounded.
//
// THIS IS A STOPGAP, NOT THE DESTINATION. A scaled wall clock is still a wall clock: under the
// 8x cap it can mask a genuine 8x regression. The real fix is to assert on deterministic work
// instead — process-CPU budgets (polynomial/cpu_budget.go) or structural certificates — which is
// what Ferratica-v154 and Ferratica-mrc5 track for production routes. Prefer a
// structural assertion whenever one is available; reach for this only when the property genuinely
// is "it finished".
package loadbudget

import (
	"flag"
	"os"
	"strconv"
	"strings"
	"time"
)

// MaxScale caps the multiplier. The gate runs 8 shards, so beyond 8x the budget would stop
// tracking contention and start hiding real regressions.
const MaxScale = 8

// Scale returns d multiplied by the parallelism the run is actually subject to, capped at
// MaxScale. A focused run gets d unchanged.
//
// TWO SOURCES OF CONTENTION, not one. ./scripts/test_polynomial_shards.sh --all --parallel exports
// POLY_SHARD_PARALLELISM and that stays authoritative. But a bare `go test ./polynomial/` is also
// contended: the testing package runs t.Parallel() tests concurrently at -test.parallel, which
// defaults to GOMAXPROCS. That run exported nothing, so the guards stayed at 1x while eight tests
// competed, and TestPhase6HigherDegreeNonMonomialDeclines took 94s against a budget written for
// its isolated 17s (Ferratica-w5nh).
//
// A FILTERED RUN IS STILL UNSCALED, which is the original intent: -test.parallel defaults to
// GOMAXPROCS whether or not many tests were selected, so keying off it alone would loosen the very
// focused runs the tight budget exists for. The distinguishing signal is the -test.run filter --
// empty means the whole package is running and the contention is real.
func Scale(d time.Duration) time.Duration {
	p := scaleFor(os.Getenv("POLY_SHARD_PARALLELISM"), testFlagString("test.run"), testFlagInt("test.parallel"))
	if p > MaxScale {
		p = MaxScale
	}
	if p < 1 {
		p = 1
	}
	return d * time.Duration(p)
}

// scaleFor derives the multiplier from the three signals. It is split out from Scale because the
// flags it consumes belong to the test binary and cannot be varied from inside a test, so this is
// the part that can actually be covered.
func scaleFor(envValue, runFilter string, testParallel int) int {
	// Explicit shard parallelism wins: the shard script knows exactly how many processes it
	// started, which is better information than anything inferable in-process.
	if v := strings.TrimSpace(envValue); v != "" {
		if n, err := strconv.Atoi(v); err == nil && n > 1 {
			return n
		}
	}
	// Otherwise scale only for an UNFILTERED package run, where t.Parallel() tests genuinely
	// compete. A filtered run keeps the tight budget.
	if strings.TrimSpace(runFilter) == "" && testParallel > 1 {
		return testParallel
	}
	return 1
}

// testFlagString reads a testing flag if this binary is a test binary, and returns "" otherwise.
// A non-test binary that links this package has no such flag registered, so it always scores as
// unfiltered-but-serial and gets the unscaled budget.
func testFlagString(name string) string {
	f := flag.Lookup(name)
	if f == nil || f.Value == nil {
		return ""
	}
	return f.Value.String()
}

// testFlagInt reads an integer testing flag, returning 0 when it is absent or not an int.
func testFlagInt(name string) int {
	f := flag.Lookup(name)
	if f == nil || f.Value == nil {
		return 0
	}
	g, ok := f.Value.(flag.Getter)
	if !ok {
		return 0
	}
	n, ok := g.Get().(int)
	if !ok {
		return 0
	}
	return n
}
