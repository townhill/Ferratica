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
// overshoot by that route's own internal budget (observed ~24s total on the 226s monster
// with a 2s limit).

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
// an integrand whose unbounded run takes minutes.
func TestIntegrationTimeLimitExpiredExitsImmediately(t *testing.T) {
	start := time.Now()
	out, err := IntegrateExpr("(4-5*sec(x)^2)^(3/2)", "x", timeLimitOpts(time.Nanosecond))
	if !errors.Is(err, errIntegrationTimeLimit) {
		t.Fatalf("expected errIntegrationTimeLimit, got out=%v err=%v", out, err)
	}
	if el := time.Since(start); el > parallelLoadTimeout(5*time.Second) {
		t.Fatalf("expired-limit exit took %v; the entry checkpoint did not fire", el)
	}
}

// TestIntegrationTimeLimitAbortsMidCascade pins the cooperative mid-run abort on the
// swell reproducer: with a 2s window the request must come back with the abort ERROR
// (never a verdict) instead of grinding the full unbounded ~226s cascade. The elapsed
// ceiling is deliberately generous — the residual is one in-flight route — and only
// guards against a return to the unbounded grind.
func TestIntegrationTimeLimitAbortsMidCascade(t *testing.T) {
	if v := strings.TrimSpace(os.Getenv("POLY_SHARD_PARALLELISM")); v != "" && v != "1" {
		t.Skip("skipping wall-clock-sensitive mid-cascade abort pin under parallel shard load")
	}
	start := time.Now()
	out, err := IntegrateExpr("(4-5*sec(x)^2)^(3/2)", "x", timeLimitOpts(2*time.Second))
	el := time.Since(start)
	if !errors.Is(err, errIntegrationTimeLimit) {
		t.Fatalf("expected errIntegrationTimeLimit, got out=%v err=%v after %v", out, err, el)
	}
	if el > 120*time.Second {
		t.Fatalf("bounded request took %v — cooperative checkpoints regressed toward the unbounded ~226s grind", el)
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
