package algebraic

import (
	"context"
	"errors"
	"flag"
	"fmt"
	"os"
	"os/exec"
	"path/filepath"
	"runtime"
	"strings"
	"testing"
	"time"
)

// Process-isolated termination guard for regressions whose integration path is NOT provably
// bounded (Ferratica-3xyw).
//
// WHY A SUBPROCESS AND NOT A TIMER OR A DEADLINE.
//
// The two regressions this serves used to race the integration in a goroutine against time.After
// and call t.Fatalf on expiry WITHOUT cancelling or joining the worker. That bounded the SUBTEST
// but not the WORK: the abandoned goroutine kept consuming CPU beside every later subtest, so one
// slow case cascaded into unrelated failures.
//
// Simply dropping the timer is not an option either. The mandatory gate runs `go test -timeout 0`,
// so there is no package timeout to fall back on, and neither call path is completely bounded:
//
//   - polynomial.IntegrateString reaches IntegrateExpr with IntegrateOptions.TimeLimit ZERO (the
//     default for every existing caller). Even when set it is COOPERATIVE, checked only at stage
//     boundaries, and the field's own documentation states that "a single exact operation is not
//     interrupted mid-run, so callers needing a hard outer deadline must still isolate the
//     process (Ferratica-92v2, v154)".
//   - algebraic.Integrate(f, basis, D) accepts no deadline or budget argument at all. It has
//     internal partial bounds (kLadderWallBudget 10s, kDivisorSumRerouteBudget 4s, kLadderBudget
//     12, primeBudget 60/200/12, residueOverKDimBudget 4096), but nothing bounds the whole path.
//
// A "joined" worker cannot join a computation that is uninterruptible by construction, so the only
// mechanism that both bounds the test AND leaves nothing running is process isolation: the work
// runs in a re-executed copy of this test binary, and on expiry the CHILD IS KILLED. The parent
// then owns no stray goroutine, and the CPU is genuinely released.
//
// The whole assertion runs in the child, so nothing has to cross the process boundary except the
// exit status. Cases are addressed by a stable string key that both processes can resolve from the
// same package-level corpus, which is why no closure needs to be serialized.

const blSubprocEnvKey = "BL_SUBPROC_CASE"

// blSubprocCases maps a stable case key to the assertion to run in the child. It is populated by
// init() in the files that own each corpus, so parent and child agree without any transfer.
var blSubprocCases = map[string]func(t *testing.T){}

// BLRegisterSubprocCase registers a case runnable under the process-isolated guard. Exported so the
// external algebraic_test package can register its own corpora.
func BLRegisterSubprocCase(key string, fn func(t *testing.T)) {
	if _, dup := blSubprocCases[key]; dup {
		panic("duplicate subprocess case key: " + key)
	}
	blSubprocCases[key] = fn
}

// TestBLSubprocessWorker is the child entry point. It is a no-op in a normal run.
func TestBLSubprocessWorker(t *testing.T) {
	key := os.Getenv(blSubprocEnvKey)
	if key == "" {
		t.Skip("not a subprocess worker")
	}
	fn := blSubprocCases[key]
	if fn == nil {
		t.Fatalf("subprocess worker: no registered case %q", key)
	}
	fn(t)
}

// BLRunBounded runs the registered case in a child process and fails the parent subtest if the
// child fails or exceeds d. On expiry the child is killed, so no work survives the subtest.
//
// d is a LAST-RESORT hang bound, not a performance assertion: it is set far above the observed
// cost so that ordinary variation never trips it, and only a genuine non-termination does. Wall
// clock is never used here to judge correctness.
func BLRunBounded(t *testing.T, key string, d time.Duration) {
	t.Helper()
	if os.Getenv(blSubprocEnvKey) != "" {
		// Already inside the child: run directly rather than recursing into another process.
		fn := blSubprocCases[key]
		if fn == nil {
			t.Fatalf("no registered case %q", key)
		}
		fn(t)
		return
	}
	if _, ok := blSubprocCases[key]; !ok {
		t.Fatalf("no registered case %q (registration must happen in init)", key)
	}

	out, timedOut, err := runBoundedChild(key, d)

	if timedOut {
		t.Fatalf("%s: did not terminate within %v; child killed.\n"+
			"This is a HANG BOUND, not a slowness assertion: neither polynomial.IntegrateString nor "+
			"algebraic.Integrate is completely bounded, so a genuine non-termination is caught here "+
			"rather than hanging the whole gate under -timeout 0.\nchild output:\n%s", key, d, tail(out, 4000))
	}
	var exitErr *exec.ExitError
	if err != nil && !errors.As(err, &exitErr) {
		t.Fatalf("%s: could not run subprocess guard: %v\n%s", key, err, tail(out, 2000))
	}
	if err != nil {
		t.Fatalf("%s: failed in subprocess:\n%s", key, tail(out, 8000))
	}
	if !strings.Contains(string(out), "PASS") {
		t.Fatalf("%s: subprocess did not report PASS:\n%s", key, tail(out, 8000))
	}
}

// runBoundedChild re-executes this test binary to run one registered case, killing it if it
// exceeds d. Split out from BLRunBounded so the guard itself can be tested.
func runBoundedChild(key string, d time.Duration) (out []byte, timedOut bool, err error) {
	ctx, cancel := context.WithTimeout(context.Background(), d)
	defer cancel()

	cmd := exec.CommandContext(ctx, os.Args[0],
		"-test.run=^TestBLSubprocessWorker$", "-test.timeout=0", "-test.v")
	cmd.Env = append(os.Environ(), blSubprocEnvKey+"="+key)
	out, err = cmd.CombinedOutput()
	return out, ctx.Err() == context.DeadlineExceeded, err
}

func init() {
	// A deliberately non-terminating case, reachable ONLY through the subprocess guard (it runs
	// when BL_SUBPROC_CASE names it, never in a normal test run). It exists so the guard's
	// termination guarantee can be exercised for real rather than assumed.
	BLRegisterSubprocCase("guard/never-terminates", func(t *testing.T) {
		// Busy and uninterruptible: exactly the shape neither IntegrateString's cooperative
		// TimeLimit nor a "joined" worker could stop. It must SPIN rather than block -- a
		// blocking select{} makes the Go runtime detect an all-goroutines-asleep deadlock and
		// exit on its own, which would test the runtime's panic instead of this guard.
		sink := 0
		for {
			sink++
			if sink == -1 {
				t.Log(sink) // never taken; defeats dead-code elimination
			}
		}
	})
}

// TestBLBoundedGuardKillsNonTerminatingWork is the FORCED BUDGET EXHAUSTION test.
//
// It proves the replacement termination guarantee end to end: a case that never returns is killed
// at the bound, the parent observes the expiry, and no work survives. Without this, "the guard
// bounds the test" would be an assertion about code that had never been run
// (Ferratica-3xyw).
//
// It also demonstrates why process isolation was required. The registered case SPINS forever in a
// tight loop: it cannot be cancelled cooperatively and cannot be joined, so the only way to reclaim
// it is to kill the process holding it. (It must spin rather than block -- a blocking select{}
// makes the Go runtime detect an all-goroutines-asleep deadlock and exit by itself in ~1.7s, which
// would silently test the runtime's panic instead of this guard.)
func TestBLBoundedGuardKillsNonTerminatingWork(t *testing.T) {
	const bound = 3 * time.Second
	start := time.Now()
	out, timedOut, err := runBoundedChild("guard/never-terminates", bound)
	elapsed := time.Since(start)

	if !timedOut {
		t.Fatalf("guard did NOT time out on a non-terminating case (err=%v)\n%s", err, tail(out, 2000))
	}
	if err == nil {
		t.Fatal("expected a non-nil error from the killed child")
	}
	// The kill must happen at the bound, not merely eventually.
	if elapsed > bound+30*time.Second {
		t.Fatalf("guard took %v to enforce a %v bound", elapsed, bound)
	}
	// And the child must not have reported success.
	if strings.Contains(string(out), "PASS") {
		t.Fatalf("killed child unexpectedly reported PASS:\n%s", tail(out, 2000))
	}
	t.Logf("non-terminating case killed after %v (bound %v)", elapsed.Round(time.Millisecond), bound)
}

// TestBLBoundedGuardRunsRegisteredWork is the positive control: the same mechanism must actually
// execute a normal case and report PASS, so a guard that killed everything could not masquerade as
// a passing suite.
func TestBLBoundedGuardRunsRegisteredWork(t *testing.T) {
	corpus := branchBlindCorpus()
	if len(corpus) == 0 {
		t.Fatal("branch-blind corpus is empty; positive control has nothing to run")
	}
	out, timedOut, err := runBoundedChild(blSubprocKey("branchblind", corpus[0].Case), 300*time.Second)
	if timedOut {
		t.Fatalf("positive control timed out:\n%s", tail(out, 2000))
	}
	if err != nil {
		t.Fatalf("positive control failed: %v\n%s", err, tail(out, 4000))
	}
	if !strings.Contains(string(out), "PASS") {
		t.Fatalf("positive control did not report PASS:\n%s", tail(out, 4000))
	}
}

func init() {
	// Asserts, INSIDE a child, that the profiler is still enabled when a memory profile was
	// requested. This is the exact condition TestMain implements, so it is what must not regress.
	BLRegisterSubprocCase("guard/memprofile-rate", func(t *testing.T) {
		f := flag.Lookup("test.memprofile")
		if f == nil || f.Value.String() == "" {
			t.Fatal("expected this child to be run with -test.memprofile")
		}
		if runtime.MemProfileRate == 0 {
			t.Fatal("TestMain disabled MemProfileRate even though -memprofile was requested")
		}
		// Allocate enough to guarantee the profile contains samples at the default rate.
		sink := make([][]byte, 0, 4096)
		for i := 0; i < 4096; i++ {
			sink = append(sink, make([]byte, 4096))
		}
		if len(sink) != 4096 {
			t.Fatal("unreachable")
		}
	})
}

// TestMemProfileEscapeHatchStillWorks guards the one thing TestMain must never break: an explicitly
// requested memory profile.
//
// TestMain zeroes runtime.MemProfileRate so the suite stops measuring the profiler instead of the
// code (see profile_rate_test.go). If that condition were ever mis-written, -memprofile would
// silently yield a sample-free profile and nobody would notice until they needed one. The child
// asserts MemProfileRate is still non-zero, and the parent asserts a non-empty profile was written.
//
// Verified manually as well when written: `go test -memprofile` on the Charlwood arcsin case wrote
// 12,639 bytes, and `go tool pprof -top` read it, reporting 128.02 MB of sampled allocations across
// 122 nodes -- impossible with sampling disabled (Ferratica-3xyw).
func TestMemProfileEscapeHatchStillWorks(t *testing.T) {
	prof := filepath.Join(t.TempDir(), "mem.out")
	cmd := exec.Command(os.Args[0],
		"-test.run=^TestBLSubprocessWorker$", "-test.timeout=0", "-test.memprofile="+prof)
	cmd.Env = append(os.Environ(), blSubprocEnvKey+"=guard/memprofile-rate")
	if out, err := cmd.CombinedOutput(); err != nil {
		t.Fatalf("profiled child failed: %v\n%s", err, tail(out, 4000))
	}
	fi, err := os.Stat(prof)
	if err != nil {
		t.Fatalf("no profile written: %v", err)
	}
	if fi.Size() == 0 {
		t.Fatal("profile is empty: sampling was disabled despite -memprofile")
	}
	t.Logf("memprofile ok: %d bytes, child confirmed MemProfileRate != 0", fi.Size())
}

func tail(b []byte, n int) string {
	if len(b) <= n {
		return string(b)
	}
	return "...(truncated)...\n" + string(b[len(b)-n:])
}

// blSubprocKey builds a stable key from a corpus name and case identifier.
func blSubprocKey(corpus, id string) string { return fmt.Sprintf("%s/%s", corpus, id) }
