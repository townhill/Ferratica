package polynomial

import (
	"strings"
	"testing"
	"time"

	"ferratica/parser"
)

// TestRadicalFunctionFieldsBypassPhase4 is the regression for the P1 hang on
// 1/((-1)/x^(1/3)+sqrt(x)) (RUBI corpus). Phase 4's ansatz dense solve performs exact
// RationalFunc Gaussian elimination whose multivariate PolyMV-GCD work is unbounded over
// radical-function fields and hung even on the single-sqrt piece sqrt(x)/(x^5-1) (the blow-up
// sits inside one bivariate GCD pseudo-remainder chain). Phase 4 now declines any field with a
// radical FUNCTION of x (parallelRischFieldHasRadicalFunction; algebraic constants exempt), and
// the dedicated radical candidates plus the exact algebraic core integrate these correctly.
//
// Each case must (a) terminate well within the budget, (b) return a non-empty elementary
// primitive (these are all elementary), and (c) pass exact or branch-safe numeric verification.
var radicalFunctionFieldsBypassPhase4Cases = []string{
	// The reported P1 input: x^(1/3) and sqrt(x) generate Q(x^(1/6)) (degree 6); the
	// Kummer route rationalizes 1/(y1*y2-1) and the pieces integrate in Q(x)(sqrt(x)).
	"1/((-1)/x^(1/3)+sqrt(x))",
	// The reduced single-sqrt pieces that hung Phase 4 standalone.
	"sqrt(x)/(x^5-1)",
	"(x^4/(x^5-1))*sqrt(x)",
}

// Ferratica-2hdo/xfts: process isolation replaces an unjoined goroutine raced against
// time.After. Only PASS/FAIL crosses the process boundary, so each ROW is registered as its own
// case and each subtest becomes a single bounded call. The table is hoisted so the registration
// and the test cannot drift apart. The bound is a LAST-RESORT HANG BOUND.
// The original worker funnelled every failure through a "FAIL: ..." sentinel string because it
// could not call t.Fatalf off the test goroutine. In the child it IS the test goroutine, so the
// assertions are direct.
func init() {
	for _, expr := range radicalFunctionFieldsBypassPhase4Cases {
		expr := expr
		BLRegisterSubprocCase(blPolySubprocKey("parallel-risch-radical-decline", expr), func(t *testing.T) {
			res, err := IntegrateString(expr, "x", NoOpTracer{})
			if err != nil {
				t.Fatalf("IntegrateString(%q) error: %v", expr, err)
			}
			if strings.TrimSpace(res) == "" {
				t.Fatalf("empty result for %q", expr)
			}
			if IsNoElementaryAnswerOutput(res) {
				t.Fatalf("wrongly reported non-elementary for %q: %s", expr, res)
			}
			// The answers carry deep nested-root constants (length ~10-20k chars), which the
			// symbolic verifier cannot expand affordably -- verify by the branch-safe numeric
			// finite difference (the same fallback the separable radical route uses).
			parsed, errs := parser.Parse(expr)
			if len(errs) > 0 || parsed == nil {
				t.Fatalf("parse failed for %q", expr)
			}
			if !separableRadicalNumericallyVerifies(res, parsed, "x") {
				t.Fatalf("numeric verification failed for %q: %.160s", expr, res)
			}
		})
	}
}

func TestRadicalFunctionFieldsBypassPhase4(t *testing.T) {
	for _, expr := range radicalFunctionFieldsBypassPhase4Cases {
		expr := expr
		t.Run(expr, func(t *testing.T) {
			BLRunBounded(t, blPolySubprocKey("parallel-risch-radical-decline", expr),
				parallelLoadTimeout(120*time.Second))
		})
	}
}
