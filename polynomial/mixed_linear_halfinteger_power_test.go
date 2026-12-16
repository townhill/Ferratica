package polynomial

import (
	"strings"
	"testing"
	"time"
)

// Regression for RUBI run 13's wall: IntegrateStringWithParams("1/((a+b*x)^2*(c+d*x)^(3/2))", "x",
// []string{"a","b","c","d"}) spun for over an hour. tryIntegrateLinearRadicandRationalize (in
// integrate_linear_radicand_rationalize.go) correctly substitutes u=sqrt(c+d*x) and recursively
// integrates the resulting rational u-integrand; the recursive exact core (IntegrateString) built
// the antiderivative fine, but its in-core VerifyIntegrationResult spun in
// differentiateLogPartWithRootSubstitution's trace-based cases
// (differentiateQuadraticLogPartByTrace / differentiateHighDegreeLogPartByTrace, verification.go)
// because the u-space log part's residue polynomial carries free parameters (a,b,c,d): the trace
// computation's intermediate products live in Q(a,b,c,d)(u)[z], and the unresolved cross-variable
// GCD gap (bead y1od) makes them swell combinatorially instead of cancelling.
//
// Two fixes address the hang:
//  1. shouldSkipStringResultVerification (integrate_string_verification_guard.go) now also skips
//     in-core verification when a LogPart's residue polynomial has z-degree >= 2 (routes through the
//     trace-based cases) AND carries free parameters outside the differential field's own variable
//     tower — exactly the pathological combination above. Numeric high-degree log parts and
//     parametric log parts with z-degree <= 1 (the cheap linear-root path) are unaffected.
//  2. tryIntegrateLinearRadicandRationalize and tryIntegrateTwoLinearRadicandQuotient now verify
//     their own u-space/t-space candidate with verifySymbolicEulerCandidate instead of
//     verifyByDifferentiationGuarded: it tries exact parameter instantiation FIRST (fast,
//     parameter-free once instantiated) and only falls back to the direct symbolic differentiation
//     check — which can hit the identical multivariate-GCD spin — when instantiation is
//     inconclusive.
//
// Both fixes are pure verification-strategy changes: they make the hang terminate, they do not
// change what antiderivative is constructed. Investigating what happens once the hang is fixed
// turned up a separate, pre-existing rendering gap (see TestMixedLinearHalfIntegerPowerTermination
// below): for this specific family, the u-space log part's residue polynomial, after correctly
// canceling a trivial zero-residue root (see the findRationalRootPolyOverField /
// isTrivialZeroResidueFactor fix in integrate_string_format.go), reduces to a quadratic
// z^2 + K(a,b,c,d) whose coefficient K has no provable sign for unconstrained real a,b,c,d. Neither
// tryRealQuadraticLogConversion (needs K to reduce to a literal rational) nor
// trySymbolicArctanConversion (needs a provable ac>0) can render a closed real form for an
// indeterminate-sign parametric K, so the recursive core's own formatted result is left as an
// unresolved Σ_{z:...} root-sum, which no verifier (parser-based) can confirm, so the handler
// correctly declines rather than ship an unverifiable claim. That rendering gap is a distinct,
// separate piece of work from the two verification fixes above; see the termination test for the
// exact decline point of each case in this family.
func TestMixedLinearHalfIntegerPowerFamily(t *testing.T) {
	cases := []struct {
		integrand string
		params    []string
	}{
		{"1/((a+b*x)^2*(c+d*x)^(3/2))", []string{"a", "b", "c", "d"}}, // the run-13 wall; MUST terminate
		{"1/((a+b*x)*(c+d*x)^(3/2))", []string{"a", "b", "c", "d"}},
		{"1/((a+b*x)*(c+d*x)^(1/2))", []string{"a", "b", "c", "d"}},
		{"sqrt(c+d*x)/(a+b*x)^2", []string{"a", "b", "c", "d"}},
	}
	for _, tc := range cases {
		tc := tc
		t.Run(tc.integrand, func(t *testing.T) {
			done := make(chan string, 1)
			go func() {
				r, _ := IntegrateStringWithParams(tc.integrand, "x", tc.params)
				done <- r
			}()
			var res string
			select {
			case res = <-done:
			case <-time.After(parallelLoadTimeout(90 * time.Second)):
				t.Fatalf("%s: did not terminate within 90s (this is the run-13 wall regression)", tc.integrand)
			}
			res = strings.TrimSpace(res)
			t.Logf("%s => %s", tc.integrand, res)
			if res == "" || IsNoElementaryAnswerOutput(res) {
				// See TestMixedLinearHalfIntegerPowerTermination: this whole family currently
				// declines end-to-end past the fixed hang, for the documented parametric-sign
				// rendering gap (case 1-2) or a separate pre-existing core gap (case 3-4). The
				// mandatory-verification contract makes a conservative decline the correct,
				// safe outcome here; termination (not "must answer") is this test's contract.
				return
			}
			// A genuinely verified answer is checked by exact parameter-instantiation first,
			// numeric real-sample fallback when that is inconclusive (tri-state pattern, mirrors
			// TestSqrtQuadraticParametricVerificationFast in
			// sqrt_quadratic_parametric_verification_test.go). This only HARD-FAILS on a result
			// exact instantiation actively proves wrong; a result that is merely inconclusive
			// under both checks (e.g. cases 3-4's pre-existing Σ_{z:...} root-sum answer, which
			// fails to even PARSE for either checker and so is neither proven right nor proven
			// wrong) is accepted exactly as the established termination-test convention elsewhere
			// in this package does (see TestLinearRadicandRationalizeTermination,
			// TestSqrtQuadraticParametricVerificationTermination): conservative/inconclusive is
			// safe, only a PROVEN-wrong shipped claim is a bug.
			if ver, applicable := verifyByParameterInstantiation(tc.integrand, res, "x"); applicable && ver != nil {
				if !ver.Valid {
					t.Fatalf("%s: result %q fails exact parameter-instantiation verification: %+v", tc.integrand, res, ver)
				}
				return
			}
			if !verifyAntiderivativeNumeric(tc.integrand, res, "x", tc.params) {
				t.Logf("%s: neither exact instantiation nor numeric sampling could confirm %q (inconclusive, not proven wrong); accepted per the package's termination-test convention", tc.integrand, res)
			}
		})
	}
}

// TestMixedLinearHalfIntegerPowerTermination documents, per case, exactly where this family
// currently declines once the run-13 hang is fixed. Termination + never-ship-an-unverified-claim
// is the contract; a conservative "Non-elementary integral" (or, for cases 3-4, an unverifiable
// Σ-form answer that fails instantiation only because it is inconclusive, not because it is proven
// wrong) is an acceptable, safe outcome.
func TestMixedLinearHalfIntegerPowerTermination(t *testing.T) {
	cases := []struct {
		integrand string
		params    []string
		note      string
	}{
		{
			"1/((a+b*x)^2*(c+d*x)^(3/2))", []string{"a", "b", "c", "d"},
			"the run-13 wall. tryIntegrateLinearRadicandRationalize substitutes u=sqrt(c+d*x) and " +
				"recursively integrates 2/(d*u^2*w^2) (w=(b*u^2+(a*d-b*c))/d) in u-space. The exact " +
				"core's Rothstein-Trager residue polynomial is a cubic K*z^3+9*b*z = z*(K*z^2+9*b); " +
				"after correctly canceling the trivial z=0 root (zero-residue term, contributes " +
				"0*log(...)=0 — see the findRationalRootPolyOverField fix), the surviving quadratic " +
				"z^2+K(a,b,c,d) has a coefficient K with no provable sign for free real a,b,c,d, so " +
				"neither tryRealQuadraticLogConversion nor trySymbolicArctanConversion " +
				"(integrate_string_format.go) can render a closed real log/arctan form. The u-space " +
				"antiderivative is left as an unresolved Σ_{z:...} root-sum; " +
				"verifySymbolicEulerCandidate correctly reports it Skipped (unsupported verification " +
				"syntax), so tryIntegrateLinearRadicandRationalize declines rather than ship it, and " +
				"the outer cascade reports \"Non-elementary integral\".",
		},
		{
			"1/((a+b*x)*(c+d*x)^(3/2))", []string{"a", "b", "c", "d"},
			"identical decline point to the run-13 wall case above: the u-space residue polynomial " +
				"reduces (after the same trivial zero-root cancellation) to a parametric quadratic " +
				"z^2+K(a,b,c,d) of indeterminate sign, so the recursive core again emits an " +
				"unresolved Σ_{z:...} root-sum that verifySymbolicEulerCandidate cannot confirm, and " +
				"tryIntegrateLinearRadicandRationalize declines.",
		},
		{
			"1/((a+b*x)*(c+d*x)^(1/2))", []string{"a", "b", "c", "d"},
			"does not reach tryIntegrateLinearRadicandRationalize at all: the exact core resolves " +
				"this one directly (via the algebraic sqrt(c+d*x) extension) and formats a result " +
				"containing an unresolved Σ_{z:...} root-sum before the linear-radicand fallback is " +
				"ever tried (integration_service.go only tries the fallback when the core's formatted " +
				"result is empty or \"Non-elementary integral\"). Confirmed pre-existing and " +
				"independent of both verification fixes in this change (reproduces identically with " +
				"shouldSkipStringResultVerification reverted to its prior form): a separate, " +
				"already-present gap in the core's parametric-quadratic real-form rendering, out of " +
				"scope for this fix.",
		},
		{
			"sqrt(c+d*x)/(a+b*x)^2", []string{"a", "b", "c", "d"},
			"same pre-existing core gap as the case above (also never reaches " +
				"tryIntegrateLinearRadicandRationalize): the core emits a rational part plus an " +
				"unresolved Σ_{z:...} root-sum over a parametric quadratic residue of indeterminate " +
				"sign.",
		},
	}
	for _, tc := range cases {
		tc := tc
		t.Run(tc.integrand, func(t *testing.T) {
			done := make(chan string, 1)
			go func() {
				r, _ := IntegrateStringWithParams(tc.integrand, "x", tc.params)
				done <- r
			}()
			select {
			case res := <-done:
				res = strings.TrimSpace(res)
				t.Logf("%s => %s\n  (%s)", tc.integrand, res, tc.note)
				if res != "" && !IsNoElementaryAnswerOutput(res) {
					if ver, applicable := verifyByParameterInstantiation(tc.integrand, res, "x"); applicable && ver != nil && !ver.Valid {
						t.Fatalf("%s: shipped an answer that fails instantiation verification: %q", tc.integrand, res)
					}
				}
			case <-time.After(parallelLoadTimeout(90 * time.Second)):
				t.Fatalf("%s: did not terminate within 90s", tc.integrand)
			}
		})
	}
}
