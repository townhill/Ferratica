package polynomial

import (
	"testing"
	"time"
)

// TestStepCReductionGuard_NoHangOnRedundantRadicalGenerators is a regression for
// a confirmed hang on int((-2+x^5)^2/(3+x^5)^(16/5), x).
//
// The integrand was originally diagnosed as spawning several *independent*
// algebraic generators of powers of the same radicand. That reading was wrong:
// simplifyDependentRadicals does collapse them, and only one generator y1 (with
// y1^5 = x^5+3) survives. The actual blow-up (traced under Ferratica-j0pq)
// is in Step C's denominator clearing — polyMVLCM is a plain multivariate LCM and
// treats y1 as an opaque indeterminate, so it cannot cancel y1^16 against y1^16
// modulo the minimal polynomial and the "lcm" degenerates into a product. The
// common denominator's exponent was observed climbing 21 -> 37 -> 53 -> ... -> 477,
// and reducing the resulting scaled numerator blew up super-linearly.
//
// stepCReductionTooExpensive abandons such pathological candidate columns cleanly
// and remains as a backstop, but j0pq removed the cause: rationalizeAlgebraicDenominators
// now clears algebraic generators out of every column denominator before the LCM,
// so on this family the guard no longer fires at all. The integral is in fact
// elementary, and Step C finds and exactly verifies the real antiderivative:
//
//	d/dx [ N(x) * (x^5+3)^(-11/5) ] = (x^5-2)^2 * (x^5+3)^(-16/5)
//	with N = 97/891 x^11 + 14/27 x^6 + 4/3 x.
//
// Family of "high rational power of a polynomial radical" integrands that spawn redundant
// generators of the same radicand. Each must terminate; the elementary ones must differentiate
// back to the integrand. (mustVerify is false only where VerifyByDifferentiation cannot confirm
// the returned radical form -- the answer is still correct and, crucially, the guard must not
// false-bail it to "Non-elementary".)
var stepCReductionGuardCases = []struct {
	expr       string
	mustVerify bool
}{
	{expr: "(-2+x^5)^2/(3+x^5)^(16/5)", mustVerify: true},  // the reported hang
	{expr: "(x^5-2)/(3+x^5)^(16/5)", mustVerify: true},     // same radicand, lower numerator
	{expr: "(x^5-2)^3/(3+x^5)^(21/5)", mustVerify: true},   // higher power, still elementary
	{expr: "(2*x^4+1)^2/(x^4+1)^(13/4)", mustVerify: true}, // 4th-root family
	{expr: "x^4*(x^5+3)^(1/5)", mustVerify: false},         // single generator: must NOT bail
}

// Ferratica-2hdo/xfts: process isolation replaces an unjoined goroutine raced against
// time.After. Only PASS/FAIL crosses the process boundary, so each ROW is registered as its own
// case and each subtest becomes a single bounded call. The table is hoisted so the registration
// and the test cannot drift apart. The bound is a LAST-RESORT HANG BOUND.
func init() {
	for _, tc := range stepCReductionGuardCases {
		tc := tc
		BLRegisterSubprocCase(blPolySubprocKey("stepc-reduction-guard", tc.expr), func(t *testing.T) {
			res, err := IntegrateString(tc.expr, "x", NoOpTracer{})
			if err != nil {
				t.Fatalf("IntegrateString(%q) error: %v", tc.expr, err)
			}
			if res == "" || IsNoElementaryAnswerOutput(res) {
				t.Fatalf("IntegrateString(%q) = %q, want an elementary antiderivative", tc.expr, res)
			}
			if tc.mustVerify {
				// The returned antiderivative must differentiate back to the integrand: the
				// guard forgoes a heuristic shortcut, never soundness.
				ver := VerifyByDifferentiation(tc.expr, res, "x")
				if ver == nil || !ver.Valid {
					t.Fatalf("verification failed for %q -> %q: %#v", tc.expr, res, ver)
				}
			}
		})
	}
}

func TestStepCReductionGuard_NoHangOnRedundantRadicalGenerators(t *testing.T) {
	for _, tc := range stepCReductionGuardCases {
		tc := tc
		t.Run(tc.expr, func(t *testing.T) {
			BLRunBounded(t, blPolySubprocKey("stepc-reduction-guard", tc.expr),
				parallelLoadTimeout(120*time.Second))
		})
	}
}
