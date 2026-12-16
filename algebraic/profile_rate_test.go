package algebraic

import (
	"flag"
	"os"
	"runtime"
	"testing"
)

// TestMain disables the runtime's allocation-profile sampler for test binaries that are not
// actually collecting a memory profile.
//
// WHY THIS IS NECESSARY, and why it is a measurement fix rather than a performance patch
// (Ferratica-3xyw).
//
// Go samples one allocation per MemProfileRate bytes (512 KiB by default), walks the stack, and
// interns the stack trace in the runtime's profiling bucket hash table. The integrator allocates
// enormously -- 732 MILLION allocations, about 36 GB, for the six Charlwood integrands alone -- and
// it does so from deeply recursive, highly varied call paths, so nearly every sample interns a
// DISTINCT stack. The table therefore grows without bound (it is never collected) and every later
// sampled allocation pays a larger interning cost.
//
// MEASURED, running the same six integrands three times in one process:
//
//	                default MemProfileRate        MemProfileRate = 0
//	iteration 1     19.83s   buckhash 25.06 MB    18.16s   buckhash 1.45 MB
//	iteration 2     37.53s   buckhash 44.93 MB    18.16s   buckhash 1.45 MB
//	iteration 3     77.89s   buckhash 63.59 MB    18.08s   buckhash 1.45 MB
//
// The work itself is identical across iterations -- mallocs agree to five significant figures
// (732,630,175 then +732,629,740 then +732,629,690), NumGC is ~11k per iteration either way,
// HeapInuse stays at ~4 MB, and GCCPUFraction FALLS from 1.5% to 0.8% as the wall clock grows. Only
// BuckHashSys moves, by ~20 MB per iteration, in lockstep with the slowdown. Three separate
// processes each run one iteration in 19.62s, 20.96s and 20.71s, so nothing carries over except
// this table.
//
// That is an OBSERVER EFFECT: the profiler, not the integrand, is what gets slower. It is why
// TestBranchBlindNormGcdLogTermDeclines and TestCharlwoodPrimitiveCofactorIBPFamily pass in a
// focused run and fail deep inside the full package, where hundreds of earlier tests have already
// grown the table. Their guards then expire on work that has not changed.
//
// This does NOT excuse the allocation volume, which is a genuine pathology in its own right and is
// tracked separately -- 732M allocations for six integrals is far more than the mathematics
// requires. Reducing it is the real fix and would help production too, since a long-lived process
// integrating many expressions hits exactly the same curve. What this function does is stop the
// test suite from measuring the profiler instead of the code.
//
// A memory profile that is actually REQUESTED is left alone, so `-memprofile` still works.
func TestMain(m *testing.M) {
	flag.Parse()
	if f := flag.Lookup("test.memprofile"); f == nil || f.Value.String() == "" {
		runtime.MemProfileRate = 0
	}
	os.Exit(m.Run())
}
