package polynomial

import (
	"strings"
	"testing"
	"time"
)

// Phase 8B (plan `0n1p.9` acceptance: "all declines are typed, source-backed, and non-hanging"):
// a representative sweep over the algebraic-function families the AFF pipeline routes — mixed
// numerators over cubic/quartic/quintic/sextic radicals, including the primary-source
// worked-example curves. Every case must
//
//	(1) terminate within the budget (never hang), and
//	(2) never return an UNVERIFIED elementary claim: any non-"Non-elementary" result must pass
//	    branch-safe numeric differentiation.
//
// Expected outcomes are deliberately NOT pinned per case (elementary vs non-elementary vs 2F1 is
// covered by the targeted arbitration/ground-truth suites); this sweep is purely the
// termination + soundness safety net.
var affNoHangSweepCases = []string{
	// Cubic radicals (elliptic family; 2F1 or proved non-elementary or elementary).
	"1/sqrt(x^3+1)",
	"x^2/sqrt(x^3+1)",
	"1/sqrt(x^3-x+1)",
	// Quartic radicals: the Trager/Davenport pair and pseudo-elliptic neighbours.
	"x/sqrt(x^4+10*x^2-96*x-71)",
	"x/sqrt(x^4+10*x^2-96*x-72)",
	"(x^2+1)/sqrt(x^4+1)",
	"1/sqrt(x^4+3*x^2+1)",
	// Quintic/sextic radicals (higher genus; declines must be clean).
	"x/sqrt(x^5+1)",
	"(2*x^2-x)/sqrt(x^6+6*(x-1)^3)",
	"1/sqrt(x^6+x+1)",
	// Cube-root towers.
	"1/(x^2+2)^(1/3)",
	"x/(x^2+2)^(2/3)",
	// Two-linear-radical / quotient-radicand family (RUBI 1.1.1): the Euler-substitution
	// candidate answers mix sqrt(1+x)/sqrt(1-x) or use sqrt((1-x)/(1+x)) -- the symbolic
	// verifier used to build the compositum/quotient tower and hang (~1h before the
	// preExactCandidateVerify multi-radical/quotient-radicand numeric gate).
	"(1+x)^(3/2)/(1-x)^(3/2)",
	"(1-x)^(3/2)/(1+x)^(3/2)",
	"sqrt(1+x)/sqrt(1-x)",
	"(2+x)^(3/2)/(3-x)^(5/2)",
}

// Ferratica-2hdo/xfts: process isolation replaces an unjoined goroutine raced against
// time.After. Only PASS/FAIL crosses the process boundary, so each ROW is registered as its own
// case and each subtest becomes a single bounded call. The table is hoisted so the registration
// and the test cannot drift apart. The bound is a LAST-RESORT HANG BOUND.
// The old comment here explained why the ceiling was a liveness bound rather than an isolated
// performance target under the eight-way shard gate. That reasoning now lives in BLRunBounded's
// contract: the bound is a hang bound and the child is KILLED at it, so a genuine
// non-terminating route still fails while a merely CPU-starved one does not.
func init() {
	for _, expr := range affNoHangSweepCases {
		expr := expr
		BLRegisterSubprocCase(blPolySubprocKey("aff-no-hang-sweep", expr), func(t *testing.T) {
			res, _ := IntegrateString(expr, "x", NoOpTracer{})
			res = strings.TrimSpace(res)
			if res == "" || IsNoElementaryAnswerOutput(res) {
				return // clean decline / non-elementary verdict: acceptable for the sweep
			}
			if containsNamedSpecialFunction(res) {
				return // certified special-function route (e.g. 2F1) -- verified by its own gate
			}
			// An elementary claim must differentiate back (branch-safe numeric check).
			if !verifyAntiderivativeNumeric(expr, res, "x", nil) {
				t.Fatalf("%s: elementary claim failed numeric derivative check: %q", expr, res)
			}
		})
	}
}

func TestAffNoHangDeclineSweep(t *testing.T) {
	for _, expr := range affNoHangSweepCases {
		expr := expr
		t.Run(expr, func(t *testing.T) {
			BLRunBounded(t, blPolySubprocKey("aff-no-hang-sweep", expr),
				parallelLoadTimeout(120*time.Second))
		})
	}
}
