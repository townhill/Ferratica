package polynomial

import (
	"strings"
	"testing"
	"time"

	"ferratica/ast"
	"ferratica/parser"
)

func mustParseExpr(t *testing.T, s string) ast.Expr {
	t.Helper()
	a, errs := parser.Parse(s)
	if len(errs) > 0 || a == nil {
		t.Fatalf("parse %q failed: %v", s, errs)
	}
	return a
}

// TestAlgebraicLogPartVerifyPerf is the regression for Ferratica-kd4v: a
// performance regression where int(log(x^2+sqrt(1-x^2)),x) took ~25-90s.
//
// The integrand's antiderivative is a Rothstein-Trager log part whose resultant has
// degree-4 roots involving sqrt(5) (golden ratio), so the result carries nested-radical
// algebraic-number constants such as sqrt((-1+sqrt(5))/2). The cost was NOT the
// integration but a redundant secondary re-verification of that formatted result:
// VerifyByDifferentiation forced a super-polynomial dense-GCD blow-up over the algebraic
// tower (tens of GB of allocation) only to Skip inconclusively. The result is already
// derived by the exact core, so verifyByDifferentiationGuarded now skips the secondary
// re-verification for nested-radical forms (formattedVerificationSkipReason), the same
// way it already skips complex splitting-field forms.
//
// This test pins: the integral completes well under the old time, returns an
// elementary closed form (not "non-elementary"), never leaks internal tower
// variables/root sums, and differentiates back numerically. Symbolic verification
// legitimately skips for some algebraic-constant forms, so correctness is guarded by
// the same complex finite-difference checker used for the 2pjs algebraic-log tests.
var algebraicLogPartVerifyPerfCases = []string{
	"log(x^2+sqrt(1-x^2))", // the reported kd4v reproducer
	"log(x^2+sqrt(2-x^2))", // sibling: distinct quadratic radicand
}

// Ferratica-2hdo/xfts: process isolation replaces an unjoined goroutine raced against
// time.After. Only PASS/FAIL crosses the process boundary, so each ROW is registered as its own
// case and each subtest becomes a single bounded call. The table is hoisted so the registration
// and the test cannot drift apart. The bound is a LAST-RESORT HANG BOUND.
// The 15s PERFORMANCE budget is the point of this regression (the bug ran 25-90s), so it travels
// into the child and keeps enforcing itself there, beside the work rather than racing it.
func init() {
	for _, expr := range algebraicLogPartVerifyPerfCases {
		expr := expr
		BLRegisterSubprocCase(blPolySubprocKey("algebraic-logpart-verify-perf", expr), func(t *testing.T) {
			start := time.Now()
			got, _ := IntegrateString(expr, "x", NoOpTracer{})
			elapsed := time.Since(start)
			// Generous bound: the regression was ~25-90s; the fix brings it to ~2s.
			if limit := parallelLoadTimeout(15 * time.Second); elapsed > limit {
				t.Fatalf("IntegrateString(%q) took %v (regression budget is %v)", expr, elapsed, limit)
			}
			if strings.TrimSpace(got) == "" || IsNoElementaryAnswerOutput(got) {
				t.Fatalf("expected an elementary primitive for %q, got %q", expr, got)
			}
			if containsExposedInternalVar(got, "x") {
				t.Fatalf("result for %q leaks an internal variable: %q", expr, got)
			}
			if strings.Contains(got, "Σ") || strings.Contains(got, "z*log") {
				t.Fatalf("result for %q still carries an unresolved root-sum: %q", expr, got)
			}
			worst, n := complexFDVerify(t, got, expr, []float64{0.15, 0.3, 0.45, -0.35})
			if n == 0 {
				t.Fatalf("could not numerically evaluate the primitive for %q: %q", expr, got)
			}
			if worst > 1e-6 {
				t.Fatalf("d/dx of primitive for %q does not match integrand (worst err %.2e): %q", expr, worst, got)
			}
		})
	}
}

func TestAlgebraicLogPartVerifyPerf(t *testing.T) {
	for _, expr := range algebraicLogPartVerifyPerfCases {
		expr := expr
		t.Run(expr, func(t *testing.T) {
			BLRunBounded(t, blPolySubprocKey("algebraic-logpart-verify-perf", expr),
				parallelLoadTimeout(120*time.Second))
		})
	}
}
func TestExprContainsNestedRadical(t *testing.T) {
	yes := []string{
		"sqrt((-1+sqrt(5))/2)",    // sqrt of an expression containing sqrt
		"((-1+sqrt(5))/2)^(3/2)",  // fractional power of a radical-containing base
		"x + sqrt(1 + sqrt(1+x))", // genuinely nested in x
	}
	no := []string{
		"sqrt(1-x^2)",               // single radical of a rational
		"sqrt(2)*arctan(x)",         // constant radical, not nested
		"x*sqrt(1-x^2) + sqrt(3)/2", // two non-nested radicals
		"(1-x^2)^(3/2)",             // fractional power of a rational base (no inner radical)
	}
	for _, s := range yes {
		a := mustParseExpr(t, s)
		if !exprContainsNestedRadical(a) {
			t.Errorf("exprContainsNestedRadical(%q) = false, want true", s)
		}
	}
	for _, s := range no {
		a := mustParseExpr(t, s)
		if exprContainsNestedRadical(a) {
			t.Errorf("exprContainsNestedRadical(%q) = true, want false", s)
		}
	}
}
