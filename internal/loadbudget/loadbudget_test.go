package loadbudget

import (
	"os"
	"testing"
	"time"
)

func TestScale(t *testing.T) {
	// With the variable set it is authoritative, whatever the in-process signals say.
	t.Setenv("POLY_SHARD_PARALLELISM", "8")
	if got := Scale(10 * time.Second); got != 80*time.Second {
		t.Fatalf("8 shards must give 8x, got %v", got)
	}
	t.Setenv("POLY_SHARD_PARALLELISM", "64")
	if got := Scale(10 * time.Second); got != 80*time.Second {
		t.Fatalf("must cap at MaxScale, got %v", got)
	}

	// With the variable UNSET the multiplier now comes from how this binary was invoked, so
	// asserting a flat identity here would be asserting the very bug Ferratica-w5nh
	// reported: an unfiltered package run really is contended, and pretending otherwise is what
	// made a 17s case fail a budget at 94s. The contract is checked through scaleFor, which takes
	// those signals as arguments instead of reading flags this test cannot vary.
	os.Unsetenv("POLY_SHARD_PARALLELISM")
	if got := scaleFor("", "TestScale", 8); got != 1 {
		t.Fatalf("a FILTERED run must stay unscaled, got %d", got)
	}
	if got := scaleFor("", "", 8); got != 8 {
		t.Fatalf("an UNFILTERED package run must scale with -test.parallel, got %d", got)
	}
	if got := scaleFor("garbage", "TestScale", 8); got != 1 {
		t.Fatalf("an unparseable variable must fall through to the in-process signals, got %d", got)
	}
}

// Ferratica-w5nh: a bare `go test ./polynomial/` is contended too.
//
// The shard script exports POLY_SHARD_PARALLELISM and that stays authoritative, but an unfiltered
// package run has no such variable and still runs t.Parallel() tests concurrently at -test.parallel
// (default GOMAXPROCS). Guards therefore stayed at 1x while eight tests competed, and a case with a
// 17s isolated runtime took 94s. Scaling must pick that up WITHOUT loosening a focused run, whose
// tight budget is the whole point -- and -test.parallel is GOMAXPROCS either way, so the -test.run
// filter is the signal that separates them.
func TestScaleForSignals(t *testing.T) {
	cases := []struct {
		name         string
		env          string
		runFilter    string
		testParallel int
		want         int
	}{
		// The shard gate: explicit and authoritative, filter irrelevant.
		{"shard env wins", "8", "", 4, 8},
		{"shard env wins over filter", "8", "TestFoo", 4, 8},
		{"shard env of 1 is not a scale", "1", "", 1, 1},
		{"shard env garbage falls through", "not-a-number", "TestFoo", 4, 1},

		// The reported case: unfiltered package run, real in-process contention.
		{"bare package run scales", "", "", 8, 8},
		{"bare package run on 2 cores", "", "", 2, 2},

		// A focused run must stay tight even though -test.parallel is still GOMAXPROCS.
		{"filtered run stays unscaled", "", "TestPhase6HigherDegreeNonMonomialDeclines", 8, 1},
		{"filtered run with whitespace", "", "  TestFoo  ", 8, 1},

		// Serial or non-test binary: nothing to scale for.
		{"serial package run", "", "", 1, 1},
		{"non-test binary has no flags", "", "", 0, 1},
	}
	for _, tc := range cases {
		if got := scaleFor(tc.env, tc.runFilter, tc.testParallel); got != tc.want {
			t.Errorf("%s: scaleFor(%q, %q, %d) = %d, want %d",
				tc.name, tc.env, tc.runFilter, tc.testParallel, got, tc.want)
		}
	}
}

// TestScaleRespectsMaxScale pins that the cap still applies after the new signal, so an oversized
// -parallel cannot make a guard unbounded and start hiding real regressions.
func TestScaleRespectsMaxScale(t *testing.T) {
	if got := scaleFor("64", "", 4); got != 64 {
		t.Fatalf("scaleFor should report the raw factor, got %d", got)
	}
	// Scale applies the cap; with the env set to 64 the multiplier must land at MaxScale.
	t.Setenv("POLY_SHARD_PARALLELISM", "64")
	if got := Scale(time.Second); got != time.Duration(MaxScale)*time.Second {
		t.Fatalf("Scale(1s) with parallelism 64 = %v, want %v", got, time.Duration(MaxScale)*time.Second)
	}
}
