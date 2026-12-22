package polynomial

import (
	"errors"
	"os"
	"strings"
	"testing"
	"time"
)

// Regression (Ferratica-92v2): recursive timeout workers formerly kept grinding
// after their callers abandoned them. Recursive integration now uses deterministic structural
// work; IntegrateOptions.TimeLimit remains the explicit public cooperative request limit.
// IntegrateExpr
// resolves it to an absolute deadline and the cascade checks it at stage boundaries
// (pre-exact candidate walk, exact core, heuristic string cascade and its recursive
// re-entries). errIntegrationTimeLimit is an abort signal, never a mathematical verdict.
// Residual: a single in-flight route is not interrupted mid-run, so a bounded request may
// overshoot by that route's own internal budget.

// slowIntegrand takes 4 to 5 s without a limit (2026-12-22), also when it is repeated in one process
// (many integrands do not: the exact core's result is kept), and stops 0.9 s into a 0.3 s limit. (4-5*sec(x)^2)^(3/2), which took 226 s when these tests were written, is answered in
// 0.2 s now (Ferratica-wh70e). When this one becomes fast too, take another:
// TestIntegrationTimeLimitAbortsMidCascade then fails with the result in its message.
const slowIntegrand = "atan(x+log(x))*sqrt(x+1)"

func timeLimitOpts(limit time.Duration) *IntegrateOptions {
	return &IntegrateOptions{
		AllowSplit:      true,
		AllowHeuristics: true,
		Verify:          true,
		DisplayMode:     AlgebraicLogDisplayExplicit,
		TimeLimit:       limit,
	}
}

// TestIntegrationTimeLimitExpiredExitsImmediately pins the entry checkpoint: an
// already-expired window returns the abort error without touching the cascade, even for
// an integrand whose unbounded run takes seconds.
func TestIntegrationTimeLimitExpiredExitsImmediately(t *testing.T) {
	start := time.Now()
	out, err := IntegrateExpr(slowIntegrand, "x", timeLimitOpts(time.Nanosecond))
	if !errors.Is(err, errIntegrationTimeLimit) {
		t.Fatalf("expected errIntegrationTimeLimit, got out=%v err=%v", out, err)
	}
	if el := time.Since(start); el > parallelLoadTimeout(5*time.Second) {
		t.Fatalf("expired-limit exit took %v; the entry checkpoint did not fire", el)
	}
}

// TestIntegrationTimeLimitAbortsMidCascade pins the cooperative mid-run abort: with a 0.3 s window
// the request must come back with the abort ERROR (never a verdict) instead of running the whole
// search. The elapsed ceiling only guards against a hang: the error itself shows that the search was cut short.
func TestIntegrationTimeLimitAbortsMidCascade(t *testing.T) {
	if v := strings.TrimSpace(os.Getenv("POLY_SHARD_PARALLELISM")); v != "" && v != "1" {
		t.Skip("skipping wall-clock-sensitive mid-cascade abort pin under parallel shard load")
	}
	start := time.Now()
	out, err := IntegrateExpr(slowIntegrand, "x", timeLimitOpts(300*time.Millisecond))
	el := time.Since(start)
	if !errors.Is(err, errIntegrationTimeLimit) {
		t.Fatalf("expected errIntegrationTimeLimit, got out=%v err=%v after %v", out, err, el)
	}
	if el > 120*time.Second {
		t.Fatalf("bounded request took %v — cooperative checkpoints regressed toward an unbounded run", el)
	}
}

// TestIntegrationTimeLimitNeverMasqueradesAsVerdict pins the abort/verdict separation:
// an integrand that finishes inside its window gets its genuine result and NO timeout
// error — and the honest non-elementary verdict is preserved (log(x)/sin(x) finishes in
// milliseconds with a non-elementary verdict, far inside the window; arctan(x)^2, the former
// example, has had a certified dilogarithm answer since RUBI batch 22).
func TestIntegrationTimeLimitNeverMasqueradesAsVerdict(t *testing.T) {
	out, err := IntegrateExpr("log(x)/sin(x)", "x", timeLimitOpts(parallelLoadTimeout(60*time.Second)))
	if err != nil {
		t.Fatalf("in-window request must not error: %v", err)
	}
	if out == nil || !strings.Contains(strings.ToLower(out.Formatted), "non-elementary") {
		t.Fatalf("expected the genuine non-elementary verdict, got %+v", out)
	}
	// And the unbounded path (TimeLimit zero) is byte-for-byte the default behavior.
	got, err := IntegrateString("x*exp(x)", "x")
	if err != nil || !strings.Contains(got, "exp(x)") {
		t.Fatalf("unbounded IntegrateString regressed: %q err=%v", got, err)
	}
}

// Ferratica-d15f4: the remainder of a by-parts step is integrated within the request's limit.
// Without that this integrand ran for over 100 s, and 10 s when one linear solve ignored the limit.
func TestIntegrationTimeLimitReachesByPartsRemainders(t *testing.T) {
	start := time.Now()
	out, err := IntegrateExpr("x^3*atan(sqrt(x+1)+x)*log(x+2)", "x", timeLimitOpts(time.Second))
	if !errors.Is(err, errIntegrationTimeLimit) {
		t.Fatalf("expected errIntegrationTimeLimit, got out=%v err=%v", out, err)
	}
	if el := time.Since(start); el > parallelLoadTimeout(8*time.Second) {
		t.Errorf("a 1 s limit stopped the search after %v", el)
	}
}

func TestStructuralWorkCarriesTheDeadline(t *testing.T) {
	opts := timeLimitOpts(time.Hour)
	opts.resolveIntegrationDeadline()
	if got := opts.routeWorkContext().requestDeadline(); got == 0 || got != opts.deadlineNano {
		t.Errorf("the route work has the deadline %d, the request %d", got, opts.deadlineNano)
	}
	work := newIntegrationRouteWork()
	work.keepDeadline(1)
	if got, ok := integrateStringWithStructuralWork("x", "x", work); ok {
		t.Errorf("a recursive integration after the deadline answered %q", got)
	}
	meter := newFieldWorkMeter(0)
	meter.deadline = time.Unix(0, 1)
	if err := meter.charge(1); !errors.Is(err, errIntegrationTimeLimit) {
		t.Errorf("a metered solve after the deadline: %v", err)
	}
}

// A route whose recursive integration stops at the limit declines, and the request must still say that it
// was stopped: this one came back as "unsupported" without an error.
func TestIntegrationTimeLimitIsNotADecline(t *testing.T) {
	out, err := IntegrateExpr("x*asin(x)*log(x+sqrt(1-x^2))", "x", timeLimitOpts(100*time.Millisecond))
	if !errors.Is(err, errIntegrationTimeLimit) && (err != nil || outcomeHasNoAntiderivative(out)) {
		t.Errorf("a stopped search returned out=%+v err=%v", out, err)
	}
}
