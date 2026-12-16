package cmd

import (
	"flag"
	"os"
	"runtime"
	"testing"
)

// TestMain disables the runtime's allocation-profile sampler for test binaries that are not
// actually collecting a memory profile, matching algebraic/profile_rate_test.go.
//
// WHY (Ferratica-13lz, mechanism established under Ferratica-3xyw). Go
// samples one allocation per MemProfileRate bytes (512 KiB by default), walks the stack, and
// interns the trace in the runtime's profiling bucket hash table. The integrator allocates
// heavily from deeply recursive, highly varied call paths, so nearly every sample interns a
// DISTINCT stack; the table grows without bound, is never collected, and every later sampled
// allocation pays more. The same work then takes longer the further into a run it happens.
//
// 13lz recorded a cmd-specific symptom that matches: AsinLogLogAsin took 102.24s standalone
// against 143.76s inside the suite. The eliminations noted at the time -- GC at ~1%, live heap
// under 1 MB, no t.Parallel -- are all consistent with this mechanism, and none of them looked
// at BuckHashSys. This is the measurement 13lz asked for before anything else was done here.
//
// This is a measurement fix, not a performance patch: it stops the suite from measuring the
// profiler instead of the code. It does not excuse the underlying allocation volume, which is
// tracked separately. A profile that is actually REQUESTED is left alone, so -memprofile works.
func TestMain(m *testing.M) {
	flag.Parse()
	if f := flag.Lookup("test.memprofile"); f == nil || f.Value.String() == "" {
		runtime.MemProfileRate = 0
	}
	// The tests of this package do not depend on the clock: `integrate` runs without its default time limit
	// (integrate_time_limit.go). The tests of the limit set it themselves.
	timeLimitFlag = 0
	os.Exit(m.Run())
}
