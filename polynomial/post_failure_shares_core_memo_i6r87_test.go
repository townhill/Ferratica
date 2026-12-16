package polynomial

import (
	"testing"
	"time"

	"ferratica/parser"
)

// Ferratica-i6r87 (follow-up of yb5nk, HANG_INVESTIGATION.md section 8 C): the post-failure
// routes (the exp-carrier split, the post-failure rewrites and the inverse-call partial fractions)
// integrate their pieces as fresh requests, so a piece the request already sent to the algebraic
// core ran Trager's algorithm again. They run after the request has failed, when its structural
// budget is spent, so the pieces do not inherit its limits (inheritRequestLimits would starve the
// rescue); they share only its algebraic-core memo (shareAlgebraicCoreMemo), whose outcomes are a
// function of their key. A piece therefore answers exactly what a fresh request answers.

// TestShareAlgebraicCoreMemoI6r87: the inner request shares the memo in both directions and nothing
// else: its route work, structural budget and deadline are fresh.
func TestShareAlgebraicCoreMemoI6r87(t *testing.T) {
	parsed, errs := parser.Parse("x^2+1")
	if len(errs) > 0 || parsed == nil {
		t.Fatalf("parse: %v", errs)
	}
	parent := &IntegrateOptions{}
	parent.deadlineNano = time.Now().Add(time.Hour).UnixNano()
	pw := parent.routeWorkContext()
	for i := 0; pw.chargeSubintegration(parsed); i++ {
		if i > 10*integrationWorkMaxSubintegrations {
			t.Fatal("the parent's sub-integration budget never ran out")
		}
	}
	var calls int32
	run := memoRunner(freshMemoTestResult, nil, &calls)
	pw.algebraicCoreOnce("parent-key", run)

	adjust := shareAlgebraicCoreMemo(parent)
	if adjust == nil {
		t.Fatal("no adjustment for a parent request")
	}
	inner := &IntegrateOptions{}
	adjust(inner)

	if inner.deadlineNano != 0 {
		t.Errorf("inner request inherited the deadline %d", inner.deadlineNano)
	}
	if inner.routeWork == nil || inner.routeWork == pw {
		t.Fatalf("inner route work %p, parent %p: want a fresh one", inner.routeWork, pw)
	}
	if !inner.routeWork.chargeSubintegration(parsed) {
		t.Error("inner request inherited the parent's spent sub-integration budget")
	}
	if _, _, hit, _ := inner.routeWork.algebraicCoreOnce("parent-key", run); !hit || calls != 1 {
		t.Errorf("inner request reran a key the parent memoized (hit %v, runs %d)", hit, calls)
	}
	inner.routeWork.algebraicCoreOnce("inner-key", run)
	if _, _, hit, _ := pw.algebraicCoreOnce("inner-key", run); !hit || calls != 2 {
		t.Errorf("parent reran a key the inner request memoized (hit %v, runs %d)", hit, calls)
	}
	if runs, hits := pw.algebraicCoreTraffic(); runs != 2 || hits != 2 {
		t.Errorf("shared traffic: runs %d hits %d, want 2 and 2", runs, hits)
	}

	// A second inner request of the same parent shares the same memo.
	other := &IntegrateOptions{}
	shareAlgebraicCoreMemo(parent)(other)
	if _, _, hit, _ := other.routeWork.algebraicCoreOnce("inner-key", run); !hit || calls != 2 {
		t.Errorf("a sibling piece reran a memoized key (hit %v, runs %d)", hit, calls)
	}

	if shareAlgebraicCoreMemo(nil) != nil {
		t.Error("a nil parent must give a fresh request (nil adjustment)")
	}
	prev := postFailureSharesCoreMemo
	postFailureSharesCoreMemo = false
	defer func() { postFailureSharesCoreMemo = prev }()
	if shareAlgebraicCoreMemo(parent) != nil {
		t.Error("with the switch off the adjustment must be nil")
	}
}

// TestSeparateRequestsDoNotShareTheCoreMemoI6r87: two parents never share; the memo stays within one
// user request and its pieces.
func TestSeparateRequestsDoNotShareTheCoreMemoI6r87(t *testing.T) {
	a, b := &IntegrateOptions{}, &IntegrateOptions{}
	var calls int32
	run := memoRunner(freshMemoTestResult, nil, &calls)
	a.routeWorkContext().algebraicCoreOnce("k", run)
	inner := &IntegrateOptions{}
	shareAlgebraicCoreMemo(b)(inner)
	if _, _, hit, _ := inner.routeWork.algebraicCoreOnce("k", run); hit || calls != 2 {
		t.Errorf("a piece of request b hit request a's memo (hit %v, runs %d)", hit, calls)
	}
}
