package polynomial

import (
	"flag"
	"os"
	"os/exec"
	"path/filepath"
	"runtime"
	"testing"
)

// TestMain disables the runtime's allocation-profile sampler for test binaries that are not
// actually collecting a memory profile, matching algebraic/profile_rate_test.go,
// cmd/profile_rate_test.go and test_suites/rubi_generated (mechanism established under
// Ferratica-3xyw; this package was the one left out).
//
// WHY (Ferratica-j0al1). Go samples one allocation per MemProfileRate bytes (512 KiB by
// default), walks the stack, and interns the trace in the runtime's profiling bucket hash table.
// That table is never collected and is flushed at EVERY garbage collection. The integrator
// allocates heavily from deeply recursive, highly varied call paths with a live heap under 1 MB,
// so it collects several hundred times a second and nearly every sample interns a distinct stack:
// the per-collection flush grows for the life of the process, and the same work takes longer the
// later it runs.
//
// MEASURED on TestCarrierRouteDeclinesRefutedTrial, which runs one fixed sub-computation (Rioboo's
// LogToAtan on the same inputs) sixteen times in one process (GOMAXPROCS=2, niced). Time of that
// one call as the run proceeds:
//
//	collections so far    default MemProfileRate        MemProfileRate = 0
//	      0               2.00s                         1.88s
//	  4,400               2.30s   buckhash  9 MB        1.88s   buckhash 1.4 MB
//	 13,400               4.18s   buckhash 26 MB        1.88s   buckhash 1.4 MB
//	 22,400               9.96s   buckhash 43 MB        1.97s   buckhash 1.4 MB
//	whole test            88.7s                         35.5s
//
// NumGC is the same either way and the heap stays at 15 MB; only BuckHashSys moves, in step with
// the slowdown. Raising GOGC removes the drift too, because the flush is paid per collection. The
// same effect is why a test can take seconds alone and far longer late in its shard.
//
// This is a measurement fix, not a performance patch: it stops the suite from measuring the
// profiler instead of the code. The CLI binary does not link runtime/pprof, so the linker already
// disables this sampler there. It does not excuse the underlying allocation volume. A profile
// that is actually REQUESTED is left alone, so -memprofile works.
func TestMain(m *testing.M) {
	flag.Parse()
	if !memProfileRequested() {
		runtime.MemProfileRate = 0
	}
	os.Exit(m.Run())
}

func memProfileRequested() bool {
	f := flag.Lookup("test.memprofile")
	return f != nil && f.Value.String() != ""
}

// TestMemProfileSamplerDisabledByDefault pins the condition TestMain implements for an ordinary
// run: no requested profile, no sampling.
func TestMemProfileSamplerDisabledByDefault(t *testing.T) {
	if memProfileRequested() {
		t.Skip("a memory profile was requested, so the sampler is deliberately on")
	}
	if runtime.MemProfileRate != 0 {
		t.Fatalf("MemProfileRate = %d in a run without -memprofile; TestMain must set it to 0", runtime.MemProfileRate)
	}
}

func init() {
	// Asserts, INSIDE a child, that the profiler is still enabled when a memory profile was
	// requested, and allocates enough for the profile to contain samples at the default rate.
	BLRegisterSubprocCase("guard/memprofile-rate", func(t *testing.T) {
		if !memProfileRequested() {
			t.Fatal("expected this child to be run with -test.memprofile")
		}
		if runtime.MemProfileRate == 0 {
			t.Fatal("TestMain disabled MemProfileRate even though -memprofile was requested")
		}
		sink := make([][]byte, 0, 4096)
		for i := 0; i < 4096; i++ {
			sink = append(sink, make([]byte, 4096))
		}
		if len(sink) != 4096 {
			t.Fatal("unreachable")
		}
	})
	// The same child without a requested profile must have the sampler off.
	BLRegisterSubprocCase("guard/memprofile-rate-default", func(t *testing.T) {
		if memProfileRequested() {
			t.Fatal("expected this child to be run without -test.memprofile")
		}
		if runtime.MemProfileRate != 0 {
			t.Fatalf("MemProfileRate = %d in a child without -memprofile", runtime.MemProfileRate)
		}
	})
}

// TestMemProfileEscapeHatchStillWorks guards the one thing TestMain must never break: an
// explicitly requested memory profile. If the condition were mis-written, -memprofile would
// silently yield a sample-free profile. The child asserts MemProfileRate is still non-zero, and
// the parent asserts a non-empty profile was written. A second child, started without the flag,
// confirms that a re-executed worker gets the sampler turned off as well.
func TestMemProfileEscapeHatchStillWorks(t *testing.T) {
	prof := filepath.Join(t.TempDir(), "mem.out")
	profiled := exec.Command(os.Args[0],
		"-test.run=^TestBLSubprocessWorker$", "-test.timeout=0", "-test.memprofile="+prof)
	profiled.Env = append(os.Environ(), blPolySubprocEnvKey+"=guard/memprofile-rate")
	if out, err := profiled.CombinedOutput(); err != nil {
		t.Fatalf("profiled child failed: %v\n%s", err, out)
	}
	fi, err := os.Stat(prof)
	if err != nil {
		t.Fatalf("no profile written: %v", err)
	}
	if fi.Size() == 0 {
		t.Fatal("profile is empty: sampling was disabled despite -memprofile")
	}

	plain := exec.Command(os.Args[0], "-test.run=^TestBLSubprocessWorker$", "-test.timeout=0")
	plain.Env = append(os.Environ(), blPolySubprocEnvKey+"=guard/memprofile-rate-default")
	if out, err := plain.CombinedOutput(); err != nil {
		t.Fatalf("unprofiled child failed: %v\n%s", err, out)
	}
}
