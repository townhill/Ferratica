package algebraic_test

import (
	"os"
	"runtime"
	"strconv"
	"testing"
	"time"
)

// TestCharlwoodAllocationProfile is an opt-in production-path allocation probe for
// Ferratica-34ti. It stays out of the ordinary suite because the purpose is to
// measure the complete six-integrand corpus in one process, not to turn a machine-specific
// allocation count into a brittle pass/fail threshold.
//
// Run with:
//
//	BL_CHARLWOOD_ALLOC_PROFILE=1 go test ./algebraic -run '^TestCharlwoodAllocationProfile$' -count=1 -v
func TestCharlwoodAllocationProfile(t *testing.T) {
	if os.Getenv("BL_CHARLWOOD_ALLOC_PROFILE") != "1" {
		t.Skip("set BL_CHARLWOOD_ALLOC_PROFILE=1 to measure the six-case allocation corpus")
	}
	// The probe intentionally needs all six integrations in this one process so
	// MemStats can report the corpus delta. It is opt-in and retains go test's outer
	// timeout; mark this explicit diagnostic context so the shared assertion does not
	// mistake it for an accidental unbounded gate call.
	t.Setenv("BL_SUBPROC_CASE", "charlwood-allocation-profile")

	repeats := 1
	if raw := os.Getenv("BL_CHARLWOOD_ALLOC_REPEATS"); raw != "" {
		parsed, err := strconv.Atoi(raw)
		if err != nil || parsed < 1 {
			t.Fatalf("BL_CHARLWOOD_ALLOC_REPEATS=%q must be a positive integer", raw)
		}
		repeats = parsed
	}

	runtime.GC()
	for iteration := 1; iteration <= repeats; iteration++ {
		var before runtime.MemStats
		runtime.ReadMemStats(&before)
		started := time.Now()
		for _, tc := range charlwoodPrimitiveCofactorCorpus() {
			assertCubicRootAntiderivativeInChild(t, tc.integrand, tc.lo, tc.hi)
		}
		var after runtime.MemStats
		runtime.ReadMemStats(&after)

		t.Logf("charlwood-six iteration=%d elapsed=%s mallocs=%d total_alloc_bytes=%d total_alloc_gib=%.3f num_gc=%d heap_inuse=%d buck_hash_sys=%d",
			iteration,
			time.Since(started).Round(time.Millisecond),
			after.Mallocs-before.Mallocs,
			after.TotalAlloc-before.TotalAlloc,
			float64(after.TotalAlloc-before.TotalAlloc)/(1<<30),
			after.NumGC-before.NumGC,
			after.HeapInuse,
			after.BuckHashSys,
		)
	}
}
