package algebraic_test

// Parametric sqrt-quadratic power-pullback family: int x^m * R(x^n, sqrt(c+d*x^(2n))) dx with
// SYMBOLIC a, b, c, d (Ferratica-5aztz).
//
// These integrands are the RUBI 1.1.3.4 rows x^3, x^11 and x^19 over (a+b*x^8)*sqrt(c+d*x^8).
// Each took about 10 minutes under the RUBI harness (4m51s alone) although the answer is a
// closed form, and the integral is trivial in the right coordinates:
//
//	u = x^4, du = 4*x^3 dx:   int x^3/((a+b*x^8)*sqrt(c+d*x^8)) dx
//	                          = (1/4) int du / ((a+b*u^2)*sqrt(c+d*u^2)),
//
// a rational function of u and sqrt of a quadratic: a conic, genus 0, elementary. The image on its
// own integrates in 19 ms.
//
// WHY IT WAS SLOW. The power-pullback route found the pullback and then handed the image only to
// solvers it could name; the one for sqrt(quadratic) builds its Euler charts from RATIONAL
// coefficients and so declined c, d symbolic in microseconds. The integrand then went to the exact
// core on the ORIGINAL curve y^2 = c+d*x^8 (genus 3), where the residue-polynomial interpolation
// overran its 80000-bit coefficient budget, then to the odd/even reduction w = x^2 on y^2 = c+d*w^4
// (genus 1), which overran it again, and only a second odd/even reduction reached the conic.
//
// THE FIX recognizes the image exactly (one degree-2 algebraic extension y^2 = g(u), g quadratic
// in u with nonzero discriminant over Q(params) and NO linear term, a symbolic parameter) and
// delegates it to the pipeline, which integrates the conic over Q(params)
// (integrateParametricSqrtQuadraticImage). Two documented CLAUDE.md section 7 guardrails bound it:
// centered conics only (a+b*u+c*u^2 radicands cost minutes in the pipeline), and only at the largest
// valid n (a smaller n preempts the later routes: see the unit test
// TestParametricSqrtQuadraticImageOnlyAtTheLargestValidPullback).
//
// WHY THIS TEST VERIFIES THE PRINTED STRING. As in
// parametric_linear_radical_regression_test.go: the in-pipeline gate proves an identity on the
// internal representation, so every answer is re-parsed and differentiated by the gaqc harness,
// which shares no code with the integrator, at four (a,b,c,d) specializations including a complex
// one, at sample points off the real axis.

import (
	"strings"
	"testing"
	"time"

	"ferratica/internal/loadbudget"
	"ferratica/polynomial"
)

// parametricSqrtQuadraticPullbackBudget bounds one case. Each takes well under a second; the cost
// was minutes before the fix, so this is a liveness guard, not a benchmark, and is scaled for the
// concurrent shard gate like the other wall-clock guards of this package.
func parametricSqrtQuadraticPullbackBudget() time.Duration {
	return loadbudget.Scale(60 * time.Second)
}

func integrateWithinBudget(t *testing.T, integrand string, params []string) string {
	t.Helper()
	type outcome struct {
		got string
		err error
	}
	done := make(chan outcome, 1)
	go func() {
		got, err := polynomial.IntegrateStringWithParams(integrand, "x", params)
		done <- outcome{got, err}
	}()
	select {
	case res := <-done:
		if res.err != nil {
			t.Fatalf("%s: integration failed: %v", integrand, res.err)
		}
		return res.got
	case <-time.After(parametricSqrtQuadraticPullbackBudget()):
		t.Fatalf("%s: did not finish within %v; the sqrt-quadratic image of the power pullback is no "+
			"longer delegated to the pipeline, so the exact core is grinding on the high-genus original curve",
			integrand, parametricSqrtQuadraticPullbackBudget())
		return ""
	}
}

// TestParametricSqrtQuadraticPowerPullbackFamily: every member must come back elementary, quickly,
// and its PRINTED form must differentiate back to the integrand.
func TestParametricSqrtQuadraticPowerPullbackFamily(t *testing.T) {
	abcd := []string{"a", "b", "c", "d"}
	for _, integrand := range []string{
		// The three RUBI 1.1.3.4 rows from the bead.
		"x^3/((a+b*x^8)*sqrt(c+d*x^8))",
		"x^11/((a+b*x^8)*sqrt(c+d*x^8))",
		"x^19/((a+b*x^8)*sqrt(c+d*x^8))",
		// Other monomial degrees: u = x^2, x^3, x^6.
		"x/((a+b*x^4)*sqrt(c+d*x^4))",
		"x^2/((a+b*x^6)*sqrt(c+d*x^6))",
		"x^5/((a+b*x^12)*sqrt(c+d*x^12))",
		// The radical in the numerator, a repeated pole, and a half-integer power.
		"x^3*sqrt(c+d*x^8)/(a+b*x^8)",
		"x^3/((a+b*x^8)^2*sqrt(c+d*x^8))",
		"x^3/((a+b*x^8)*(c+d*x^8)^(3/2))",
		// The parameter in only one place: the radicand, or the rational part.
		"x^3/((1+x^8)*sqrt(c+d*x^8))",
		// A centered radicand with the parameter elsewhere, and with an irreducible pole in u = x^2.
		"x^15*sqrt(c+d*x^8)",
	} {
		t.Run(integrand, func(t *testing.T) {
			start := time.Now()
			rendered := integrateWithinBudget(t, integrand, abcd)
			t.Logf("%s in %v", integrand, time.Since(start).Round(time.Millisecond))
			for _, special := range []string{"AppellF1(", "Hypergeometric2F1("} {
				if strings.Contains(rendered, special) {
					t.Fatalf("%s: a special-function answer for an elementary integral: %.200s", integrand, rendered)
				}
			}
			assertRenderedParametricPrimitive(t, integrand, rendered, abcd, 1e-6)
		})
	}
}

// TestParametricSqrtQuadraticPowerPullbackRootSumMembers: members whose image has no closed form
// over Q(params) come back as a root sum. The printed form gets both checks, the harness and the
// 256-bit root-sum verifier (assertWideRenderedConfirmedAt256Bits).
func TestParametricSqrtQuadraticPowerPullbackRootSumMembers(t *testing.T) {
	abcd := []string{"a", "b", "c", "d"}
	for _, integrand := range []string{
		// A numeric radicand 1+x^8 with the parameters in the rational part only.
		"x^3/((a+b*x^8)*sqrt(1+x^8))",
		// A radicand quadratic in u = x^8 under a linear pole in u.
		"x^7/((a+b*x^8)*sqrt(c+d*x^16))",
	} {
		t.Run(integrand, func(t *testing.T) {
			rendered := integrateWithinBudget(t, integrand, abcd)
			if strings.Contains(rendered, "Σ_{") {
				assertRenderedParametricPrimitive(t, integrand, rendered, abcd, 1e-4)
				assertWideRenderedConfirmedAt256Bits(t, integrand, rendered)
			} else {
				assertRenderedParametricPrimitive(t, integrand, rendered, abcd, 1e-6)
			}
		})
	}
}
