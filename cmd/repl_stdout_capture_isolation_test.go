package cmd

import (
	"fmt"
	"os"
	"strings"
	"testing"
	"time"

	"ferratica/internal/loadbudget"
)

// Regression for a TEST-INFRASTRUCTURE defect, not an integration one.
//
// captureStdoutRepl replaces the process-global os.Stdout and restores it when the function it is
// given returns. If a test starts the capture INSIDE a worker goroutine and then abandons that
// worker on a timeout, the function never returns, os.Stdout is never restored, and every later
// test in the package that captures a trace reads an empty buffer. That is exactly how
// TestExecuteStandaloneCommandRepl_IntTrace_NestedTrigTowerNoTimeout came to fail in the full
// suite (empty trace, "expected integration trace header") while passing in isolation, after
// TestExecuteStandaloneCommandRepl_IntTrace_AsinLogLogAsinFamilyFiniteGuard timed out ahead of it.
//
// Go cannot cancel an uncooperative goroutine, so the property to guarantee is not that the worker
// stops -- it is that the worker cannot RETAIN the global redirection. The parent test goroutine
// must own and restore the capture.
func TestCaptureStdoutIsNotRetainedByATimedOutWorker(t *testing.T) {
	realStdout := os.Stdout

	// A worker that outlives its bounded wait, exactly like an integration that misses its budget.
	stillRunning := make(chan struct{})
	release := make(chan struct{})

	first := captureStdoutRepl(t, func() {
		go func() {
			fmt.Println("worker: before the parent gives up")
			close(stillRunning)
			<-release // outlives the bounded wait below
			fmt.Println("worker: after the parent gave up")
		}()
		select {
		case <-stillRunning:
		case <-time.After(loadbudget.Scale(5 * time.Second)):
			t.Error("worker did not start")
		}
		// Parent stops waiting here while the worker is still alive.
	})

	if os.Stdout != realStdout {
		t.Fatalf("os.Stdout was NOT restored after the capture returned: a timed-out worker still "+
			"holds the redirection (got %v, want %v)", os.Stdout, realStdout)
	}
	if !strings.Contains(first, "before the parent gives up") {
		t.Errorf("the parent's capture should still contain what the worker wrote while it ran, got %q", first)
	}

	// The next capture must be clean even though the earlier worker is still alive.
	second := captureStdoutRepl(t, func() {
		fmt.Println("SECOND-CAPTURE-HEADER")
	})
	if !strings.Contains(second, "SECOND-CAPTURE-HEADER") {
		t.Fatalf("a later trace capture was corrupted by the abandoned worker; got %q", second)
	}

	// Let the abandoned worker finish; its late write must not land in either capture.
	close(release)
	time.Sleep(50 * time.Millisecond)
	if strings.Contains(second, "after the parent gave up") {
		t.Errorf("a late write from the abandoned worker leaked into a later capture: %q", second)
	}
	if os.Stdout != realStdout {
		t.Fatalf("os.Stdout was left redirected after the abandoned worker wrote again")
	}
}
