package polynomial

import (
	"sync"
	"testing"
)

// Regression tests for Ferratica-ww4p6: re-entrancy guards and depth counters must be
// per call stack, not per process (integration_types.go: "package-global depth or work state
// makes concurrent integrations influence one another"). A test that bounds a call with a
// goroutine and time.After abandons the worker on expiry; with process-wide guards that worker
// kept changing the route of every later request.

// TestReviewWw4p6RdeReentryGuardSameGoroutine: on one goroutine, entering a key that is already
// held is a re-entry, its no-op leave does not release the holder, and the key is free again
// (and the map empty) once the holder leaves.
func TestReviewWw4p6RdeReentryGuardSameGoroutine(t *testing.T) {
	var mu sync.Mutex
	active := map[string]int{}
	const key = "Dy + b*y = c"

	leave, reentered := rdeReentryEnter(&mu, active, key)
	if reentered {
		t.Fatal("first entry reported as a re-entry")
	}
	noop, again := rdeReentryEnter(&mu, active, key)
	if !again {
		t.Fatal("second entry of the same key on the same goroutine was not reported as a re-entry")
	}
	if otherLeave, other := rdeReentryEnter(&mu, active, key+" (another equation)"); other {
		t.Fatal("a different key was reported as a re-entry")
	} else {
		otherLeave()
	}
	noop()
	if _, still := rdeReentryEnter(&mu, active, key); !still {
		t.Fatal("the leave func of a refused re-entry released the holder's mark")
	}
	leave()
	if n := len(active); n != 0 {
		t.Fatalf("map not empty after the holder left: %d entries", n)
	}

	leave2, after := rdeReentryEnter(&mu, active, key)
	if after {
		t.Fatal("entry after leaving was reported as a re-entry")
	}
	leave2()
	if n := len(active); n != 0 {
		t.Fatalf("map not empty after the second holder left: %d entries", n)
	}
}

// TestReviewWw4p6RdeReentryGuardIsPerGoroutine: while goroutine A holds a key, goroutine B
// entering the same key is NOT a re-entry (B's call stack is not solving that equation), B's own
// second entry is, and the map is empty once both have left.
func TestReviewWw4p6RdeReentryGuardIsPerGoroutine(t *testing.T) {
	if goroutineID() == 0 {
		t.Skip("goroutine ids are not readable on this runtime; the guard falls back to process-wide keys")
	}
	var mu sync.Mutex
	active := map[string]int{}
	const key = "Dy + b*y = c"

	held := make(chan struct{})
	release := make(chan struct{})
	var wg sync.WaitGroup

	aReentered := true
	wg.Add(1)
	go func() {
		defer wg.Done()
		leave, re := rdeReentryEnter(&mu, active, key)
		aReentered = re
		close(held)
		<-release
		leave()
	}()
	<-held

	bFirst, bSecond := true, false
	bDone := make(chan struct{})
	wg.Add(1)
	go func() {
		defer wg.Done()
		defer close(bDone)
		leave, re := rdeReentryEnter(&mu, active, key)
		bFirst = re
		_, bSecond = rdeReentryEnter(&mu, active, key)
		leave()
	}()
	<-bDone

	mu.Lock()
	whileHeld := len(active)
	mu.Unlock()

	close(release)
	wg.Wait()

	if aReentered {
		t.Fatal("goroutine A's first entry was reported as a re-entry")
	}
	if bFirst {
		t.Fatal("goroutine B was refused because goroutine A holds the same equation: the guard is process-wide")
	}
	if !bSecond {
		t.Fatal("goroutine B's own second entry was not reported as a re-entry")
	}
	if whileHeld != 1 {
		t.Fatalf("after B left and while A still held the key the map had %d entries, want 1", whileHeld)
	}
	if n := len(active); n != 0 {
		t.Fatalf("map not empty after both goroutines left: %d entries", n)
	}
}

// TestReviewWw4p6SimpleRadicalFastPathDepthIsPerGoroutine: while goroutine A is inside the
// simple-radical fast path, goroutine B sees depth 0 and may enter; each goroutine's entry is
// dropped when its depth returns to 0.
func TestReviewWw4p6SimpleRadicalFastPathDepthIsPerGoroutine(t *testing.T) {
	if goroutineID() == 0 {
		t.Skip("goroutine ids are not readable on this runtime; the depth falls back to one shared counter")
	}
	if d := simpleRadicalFastPathDepth(); d != 0 {
		t.Fatalf("test goroutine starts at depth %d, want 0", d)
	}

	inside := make(chan struct{})
	release := make(chan struct{})
	var wg sync.WaitGroup

	var aID uint64
	var aInside, aNested, aAfterInner, aAfter int64
	wg.Add(1)
	go func() {
		defer wg.Done()
		aID = goroutineID()
		leave := simpleRadicalFastPathEnter()
		aInside = simpleRadicalFastPathDepth()
		leaveInner := simpleRadicalFastPathEnter()
		aNested = simpleRadicalFastPathDepth()
		leaveInner()
		aAfterInner = simpleRadicalFastPathDepth()
		close(inside)
		<-release
		leave()
		aAfter = simpleRadicalFastPathDepth()
	}()
	<-inside

	if d := simpleRadicalFastPathDepth(); d != 0 {
		t.Errorf("test goroutine sees depth %d while another goroutine is inside the fast path, want 0", d)
	}

	var bID uint64
	var bBefore, bInside, bAfter int64
	bDone := make(chan struct{})
	wg.Add(1)
	go func() {
		defer wg.Done()
		defer close(bDone)
		bID = goroutineID()
		bBefore = simpleRadicalFastPathDepth()
		leave := simpleRadicalFastPathEnter()
		bInside = simpleRadicalFastPathDepth()
		leave()
		bAfter = simpleRadicalFastPathDepth()
	}()
	<-bDone

	_, aStillListed := simpleRadicalFastPathDepths.Load(aID)

	close(release)
	wg.Wait()

	if aInside != 1 || aNested != 2 || aAfterInner != 1 || aAfter != 0 {
		t.Errorf("goroutine A depths: inside %d, nested %d, after inner leave %d, after leave %d; want 1, 2, 1, 0",
			aInside, aNested, aAfterInner, aAfter)
	}
	if bBefore != 0 {
		t.Errorf("goroutine B saw depth %d while only goroutine A was inside: the depth is process-wide", bBefore)
	}
	if bInside != 1 || bAfter != 0 {
		t.Errorf("goroutine B depths: inside %d, after leave %d; want 1, 0", bInside, bAfter)
	}
	if !aStillListed {
		t.Error("goroutine A's entry was dropped while A was still inside the fast path")
	}
	for name, id := range map[string]uint64{"A": aID, "B": bID} {
		if _, listed := simpleRadicalFastPathDepths.Load(id); listed {
			t.Errorf("goroutine %s's entry was not deleted when its depth returned to 0", name)
		}
	}
}

// TestReviewWw4p6LieTensorProductHasNoSharedState: the tensor decomposition used to keep its
// key-to-vector map in a package variable rebuilt by every call. A call must not depend on the
// calls before it, and concurrent calls must not disturb one another.
func TestReviewWw4p6LieTensorProductHasNoSharedState(t *testing.T) {
	type input struct{ family, rank, lambda, mu string }
	run := func(in input) string {
		got, err := LieTensorProductString(in.family, in.rank, in.lambda, in.mu)
		if err != nil {
			t.Errorf("%s%s %s x %s: %v", in.family, in.rank, in.lambda, in.mu, err)
		}
		return got
	}

	// sl(3): 3 x 3bar = 8 + 1 and 3 x 3 = 6 + 3bar. In each the constituents form a chain in the
	// dominance order, so the printed order is determined.
	threeByThreeBar := input{"A", "2", "[1,0]", "[0,1]"}
	threeByThree := input{"A", "2", "[1,0]", "[1,0]"}
	first := run(threeByThreeBar)
	second := run(threeByThree)
	third := run(threeByThreeBar)
	if t.Failed() {
		t.FailNow()
	}
	if first != third {
		t.Fatalf("the same product gave different answers around another call:\n first: %s\n third: %s", first, third)
	}
	if first == second {
		t.Fatalf("two different products gave the same answer: %s", first)
	}

	// Concurrent calls, on the cheap rank-one products V_1 x V_1 = V_2 + V_0 and
	// V_2 x V_1 = V_3 + V_1 of sl(2).
	inputs := []input{{"A", "1", "[1]", "[1]"}, {"A", "1", "[2]", "[1]"}}
	want := make([]string, len(inputs))
	for i, in := range inputs {
		want[i] = run(in)
	}
	if t.Failed() {
		t.FailNow()
	}
	if want[0] == want[1] {
		t.Fatalf("two different products gave the same answer: %s", want[0])
	}
	const workers = 8
	got := make([]string, workers)
	var wg sync.WaitGroup
	for w := 0; w < workers; w++ {
		wg.Add(1)
		go func(w int) {
			defer wg.Done()
			got[w] = run(inputs[w%len(inputs)])
		}(w)
	}
	wg.Wait()
	for w := range got {
		if got[w] != want[w%len(inputs)] {
			t.Errorf("concurrent call %d: got %q, want %q", w, got[w], want[w%len(inputs)])
		}
	}
}
