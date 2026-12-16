package polynomial

import (
	"strings"
	"testing"
	"time"
)

// Regression (Ferratica-0gk6, RUBI Timofeev c14–c19, c24, c43): nine hyperbolic
// integrands returned wrong "Non-elementary integral" verdicts. Two independent gaps:
//
//  1. No hyperbolic carrier substitution existed — the exp-rewrite tower grinds or
//     declines on these, while u = sinh/cosh/tanh (cosh²−sinh²=1 Jacobians:
//     dx = du/(b√(1+u²)), du/(b√(u²−1)), du/(b(1−u²))) reduces them to small algebraic
//     images the pipeline already decides. tryIntegrateHyperbolicOddCofactorSubstitution
//     mirrors the trig odd-cofactor route and verifies every emission numerically.
//
//  2. evalNumericExprFloat64 had NO hyperbolic support at all (nor acot), so every
//     candidate primitive containing sinh/cosh/… failed sampling and the branch-safe
//     numeric gate rejected even correct answers — silently masking any hyperbolic
//     rescue anywhere in the pipeline.
var hyperbolicOddCofactorCases = []string{
	"csch(x)^3",                       // c14: expected atanh(cosh)/2 - coth*csch/2 class
	"1/cosh(x)^5",                     // c15: arctan(sinh) reduction
	"sech(x)^(3/4)*tanh(x)^5",         // c16: pure Chebyshev binomial under u=sech
	"1/(1+cosh(x))^2",                 // c17
	"1/(1-sinh(x)^4)",                 // c18
	"sinh(x)/(-9+4*cosh(x)^2)^(5/2)",  // c19: hyperbolic sibling of the 2mpi family
	"log(cosh(x))*tanh(x)",            // c24: u*u' chain, (1/2)*log(cosh)^2
	"acot(cosh(x))*cosh(x)/sinh(x)^4", // c43
}

// Ferratica-2hdo/xfts: process isolation replaces an unjoined goroutine raced against
// time.After. Only PASS/FAIL crosses the process boundary, so each ROW is registered as its own
// case and each subtest becomes a single bounded call. The bound is a LAST-RESORT HANG BOUND,
// not a performance assertion.
//
// Ferratica-23vv (final round, item 5b; follow-up bead cllv): two rows are pinned to "no refuted
// answer ships". The builder reads hyperbolic calls as opaque constants, so the hyperbolic carrier
// route's answer (which is verified only by its own numeric gate) can no longer be accepted without an
// exact certificate (the cllv exclusion), and the exp-rewrite tower that remains declines both. A
// decline is acceptable until cllv restores them; a Success must still pass the numeric derivative check.
var hyperbolicOddCofactorPending = map[string]string{
	"sech(x)^(3/4)*tanh(x)^5":        "cllv",
	"sinh(x)/(-9+4*cosh(x)^2)^(5/2)": "cllv",
}

func init() {
	for _, expr := range hyperbolicOddCofactorCases {
		expr := expr
		BLRegisterSubprocCase(blPolySubprocKey("hyperbolic-odd-cofactor", expr), func(t *testing.T) {
			if _, pending := hyperbolicOddCofactorPending[expr]; pending {
				noRefutedAnswerShips23vv(t, expr, nil, numericCheck23vv(expr, nil))
				return
			}
			got, err := IntegrateString(expr, "x")
			if err != nil {
				t.Fatalf("IntegrateString(%q) error: %v", expr, err)
			}
			if strings.TrimSpace(got) == "" || IsNoElementaryAnswerOutput(got) {
				t.Fatalf("expected an elementary primitive for %q, got %q", expr, got)
			}
			if !verifyAntiderivativeNumeric(expr, got, "x", nil) {
				t.Fatalf("primitive for %q = %q failed the numeric derivative check", expr, got)
			}
		})
	}
}

func TestHyperbolicOddCofactor(t *testing.T) {
	for _, expr := range hyperbolicOddCofactorCases {
		expr := expr
		t.Run(expr, func(t *testing.T) {
			BLRunBounded(t, blPolySubprocKey("hyperbolic-odd-cofactor", expr),
				parallelLoadTimeout(120*time.Second))
		})
	}
}
