package polynomial

import (
	"context"
	"errors"
	"fmt"
	"os"
	"os/exec"
	"strings"
	"testing"
	"time"
)

// Process-isolated termination guard for the polynomial package (Ferratica-2hdo).
//
// This mirrors algebraic/bounded_subprocess_test.go. It is a SEPARATE copy rather than a shared
// package because the registry has to live in the test binary that will be re-executed as the
// child, and Go test binaries are per-package.
//
// WHY A SUBPROCESS AND NOT A TIMER OR A DEADLINE.
//
// The pattern being replaced is
//
//	go func() { ...integrate...; done <- result }()
//	select {
//	case r := <-done: ...
//	case <-time.After(budget): t.Fatalf("hung")
//	}
//
// On expiry the subtest fails but the worker is NEITHER CANCELLED NOR JOINED, so the abandoned
// goroutine keeps consuming CPU beside every later subtest and one slow case degrades or fails
// unrelated ones.
//
// Cancellation cannot fix it: IntegrateOptions.TimeLimit is COOPERATIVE, checked only at stage
// boundaries, and its own documentation states that "a single exact operation is not interrupted
// mid-run, so callers needing a hard outer deadline must still isolate the process". A join
// cannot fix it either, for the same reason -- there is nothing to join against. Killing the
// process that holds the work is the only mechanism that both bounds the test AND releases the
// CPU.
//
// The whole assertion runs in the child, so nothing crosses the process boundary except the exit
// status. Cases are addressed by a stable string key that both processes resolve from the same
// package-level registry, so no closure has to be serialized.

const blPolySubprocEnvKey = "BL_POLY_SUBPROC_CASE"

var blPolySubprocCases = map[string]func(t *testing.T){}

// BLRegisterSubprocCase registers a case runnable under the process-isolated guard.
func BLRegisterSubprocCase(key string, fn func(t *testing.T)) {
	if _, dup := blPolySubprocCases[key]; dup {
		panic("duplicate subprocess case key: " + key)
	}
	blPolySubprocCases[key] = fn
}

// TestBLSubprocessWorker is the child entry point. It is a no-op in a normal run.
func TestBLSubprocessWorker(t *testing.T) {
	key := os.Getenv(blPolySubprocEnvKey)
	if key == "" {
		t.Skip("not a subprocess worker")
	}
	fn := blPolySubprocCases[key]
	if fn == nil {
		t.Fatalf("subprocess worker: no registered case %q", key)
	}
	fn(t)
}

// BLRunBounded runs the registered case in a child process and fails the parent subtest if the
// child fails or exceeds d. On expiry the child is KILLED, so no work survives the subtest.
//
// d is a LAST-RESORT HANG BOUND, not a performance assertion: set it far above the observed cost
// so ordinary machine variation never trips it.
func BLRunBounded(t *testing.T, key string, d time.Duration) {
	t.Helper()
	if os.Getenv(blPolySubprocEnvKey) != "" {
		// Already inside the child: run directly rather than recursing into another process.
		fn := blPolySubprocCases[key]
		if fn == nil {
			t.Fatalf("no registered case %q", key)
		}
		fn(t)
		return
	}
	if _, ok := blPolySubprocCases[key]; !ok {
		t.Fatalf("no registered case %q (registration must happen in init)", key)
	}

	out, timedOut, err := runBoundedPolyChild(key, d)

	if timedOut {
		t.Fatalf("%s: did not terminate within %v; child killed.\n"+
			"This is a HANG BOUND, not a slowness assertion: IntegrateString's TimeLimit is "+
			"cooperative and does not interrupt a single exact operation, so a genuine "+
			"non-termination is caught here rather than hanging the gate under -timeout 0.\n"+
			"child output:\n%s", key, d, blPolyTail(out, 4000))
	}
	var exitErr *exec.ExitError
	if err != nil && !errors.As(err, &exitErr) {
		t.Fatalf("%s: could not run subprocess guard: %v\n%s", key, err, blPolyTail(out, 2000))
	}
	if err != nil {
		t.Fatalf("%s: failed in subprocess:\n%s", key, blPolyTail(out, 8000))
	}
	if !strings.Contains(string(out), "PASS") {
		t.Fatalf("%s: subprocess did not report PASS:\n%s", key, blPolyTail(out, 8000))
	}
}

// runBoundedPolyChild re-executes this test binary to run one registered case, killing it if it
// exceeds d. Split out from BLRunBounded so the guard itself can be tested.
func runBoundedPolyChild(key string, d time.Duration) (out []byte, timedOut bool, err error) {
	ctx, cancel := context.WithTimeout(context.Background(), d)
	defer cancel()

	cmd := exec.CommandContext(ctx, os.Args[0],
		"-test.run=^TestBLSubprocessWorker$", "-test.timeout=0", "-test.v")
	cmd.Env = append(os.Environ(), blPolySubprocEnvKey+"="+key)
	out, err = cmd.CombinedOutput()
	return out, ctx.Err() == context.DeadlineExceeded, err
}

func blPolyTail(b []byte, n int) string {
	if len(b) <= n {
		return string(b)
	}
	return "...(truncated)...\n" + string(b[len(b)-n:])
}

// blPolySubprocKey builds a stable key from a corpus name and case identifier.
func blPolySubprocKey(corpus, id string) string { return fmt.Sprintf("%s/%s", corpus, id) }

func init() {
	// A deliberately non-terminating case, reachable ONLY through the guard (it runs when
	// BL_POLY_SUBPROC_CASE names it, never in a normal test run). It exists so the guard's
	// termination guarantee is exercised for real rather than assumed.
	BLRegisterSubprocCase("guard/never-terminates", func(t *testing.T) {
		// Busy and uninterruptible: exactly the shape neither a cooperative TimeLimit nor a
		// "joined" worker could stop. It must SPIN rather than block -- a blocking select{}
		// makes the Go runtime detect an all-goroutines-asleep deadlock and exit on its own,
		// which would test the runtime's panic instead of this guard.
		sink := 0
		for {
			sink++
			if sink == -1 {
				t.Log(sink) // never taken; defeats dead-code elimination
			}
		}
	})

	// Positive control: a case that returns normally, so a guard which killed everything could
	// not masquerade as a passing suite.
	BLRegisterSubprocCase("guard/returns-normally", func(t *testing.T) {
		if got := 2 + 2; got != 4 {
			t.Fatalf("arithmetic broke: %d", got)
		}
	})
}

// TestBLPolyBoundedGuardKillsNonTerminatingWork is the FORCED BUDGET EXHAUSTION test: a case that
// never returns is killed at the bound and the parent observes the expiry. Without it, "the guard
// bounds the test" would be an assertion about code that had never been run.
func TestBLPolyBoundedGuardKillsNonTerminatingWork(t *testing.T) {
	const bound = 3 * time.Second
	start := time.Now()
	out, timedOut, err := runBoundedPolyChild("guard/never-terminates", bound)
	elapsed := time.Since(start)

	if !timedOut {
		t.Fatalf("guard did NOT time out on a non-terminating case (err=%v)\n%s", err, blPolyTail(out, 2000))
	}
	if err == nil {
		t.Fatal("expected a non-nil error from the killed child")
	}
	if elapsed > bound+30*time.Second {
		t.Fatalf("guard took %v to enforce a %v bound", elapsed, bound)
	}
	if strings.Contains(string(out), "PASS") {
		t.Fatalf("killed child unexpectedly reported PASS:\n%s", blPolyTail(out, 2000))
	}
	t.Logf("non-terminating case killed after %v (bound %v)", elapsed.Round(time.Millisecond), bound)
}

// TestBLPolyBoundedGuardRunsRegisteredWork is the positive control for the same mechanism.
func TestBLPolyBoundedGuardRunsRegisteredWork(t *testing.T) {
	out, timedOut, err := runBoundedPolyChild("guard/returns-normally", 120*time.Second)
	if timedOut {
		t.Fatalf("positive control timed out:\n%s", blPolyTail(out, 2000))
	}
	if err != nil {
		t.Fatalf("positive control failed: %v\n%s", err, blPolyTail(out, 4000))
	}
	if !strings.Contains(string(out), "PASS") {
		t.Fatalf("positive control did not report PASS:\n%s", blPolyTail(out, 4000))
	}
}
