package polynomial

import (
	"strings"
	"testing"
	"time"

	"ferratica/parser"
)

// TestRationalOverEvenQuadratic is the regression for the RUBI 1.1.1 wall at
// 1/((a+b*x)^m*(c+d*x)^(3/2)): the linear-radicand handler substitutes u=sqrt(c+d*x) and
// recursively integrates a u-space rational integrand N(u)/(u^k*(B2*u^2+B0)^n) with Q=B2*u^2+B0 an
// EVEN quadratic with x-free (parametric) coefficients; for m>=4 the exact core's subresultant
// residue reduction swells super-exponentially over the parameter field (>2h observed at m=4).
// tryIntegrateRationalOverEvenQuadraticPower resolves the whole family via an exact partial-fraction
// identity over the parameter field (proved before any string assembly) plus the closed-form
// ∫1/Q^j recurrence bottoming at arctan — no root-finding, no residue reduction.
//
// Because the arctan term is a FORMAL antiderivative (sign-independent as a differential identity,
// but its real value depends on the sign of B2*B0), the standard verifyByParameterInstantiation
// exact-differentiation check is not the right tool here: it is only run when applicable, and
// results containing "arctan" are additionally spot-checked with verifyAntiderivativeNumeric, whose
// default parameter sampling (positive reals in [0.5, 2.5]) always keeps B2*B0 > 0 for these
// families, so the real branch of the numeric check is decisive.
func TestRationalOverEvenQuadratic(t *testing.T) {
	uSpaceCases := []struct {
		name      string
		integrand string
		params    []string
	}{
		{"kEquals2NEquals1", "1/(u^2*(b*u^2+e))", []string{"b", "e"}},
		{"kEquals2NEquals2", "1/(u^2*(b*u^2+e)^2)", []string{"b", "e"}},
		{"kEquals2NEquals3", "1/(u^2*(b*u^2+e)^3)", []string{"b", "e"}},
		{"kEquals2NEquals4_theRUN14Shape", "1/(u^2*(b*u^2+e)^4)", []string{"b", "e"}},
		{"nontrivialNumerator", "(3*u^2+1)/(u^2*(b*u^2+e)^2)", []string{"b", "e"}},
	}
	for _, tc := range uSpaceCases {
		tc := tc
		t.Run(tc.name, func(t *testing.T) {
			done := make(chan string, 1)
			start := time.Now()
			go func() {
				r, _ := IntegrateStringWithParams(tc.integrand, "u", tc.params)
				done <- r
			}()
			select {
			case res := <-done:
				elapsed := time.Since(start)
				res = strings.TrimSpace(res)
				if res == "" {
					t.Fatalf("%s: expected a non-empty result", tc.integrand)
				}
				if IsNoElementaryAnswerOutput(res) {
					t.Fatalf("%s: shipped Non-elementary for an elementary parametric family: %q", tc.integrand, res)
				}
				verifyRationalOverEvenQuadraticResult(t, tc.integrand, res, "u", tc.params)
				t.Logf("%s => (%v, len=%d) %s", tc.integrand, elapsed, len(res), res)
			case <-time.After(parallelLoadTimeout(60 * time.Second)):
				t.Fatalf("%s: did not terminate within 60s", tc.integrand)
			}
		})
	}

	// End-to-end x-space cases, routing through the linear-radicand handler
	// (u=sqrt(c+d*x)) into this handler.
	// Higher powers and independent parameter denominators are covered by
	// TestAffineRadicalParameterFieldFamilies, including complex derivatives.
	// Their reduction now uses a formal rho before coefficient specialization.
	xSpaceCases := []struct {
		name      string
		integrand string
		watchdog  time.Duration
	}{
		{"mEquals1_previouslyWrongNonElementary", "1/((a+b*x)*(c+d*x)^(3/2))", 30 * time.Second},
		{"mEquals2", "1/((a+b*x)^2*(c+d*x)^(3/2))", 30 * time.Second},
	}
	params := []string{"a", "b", "c", "d"}
	for _, tc := range xSpaceCases {
		tc := tc
		t.Run(tc.name, func(t *testing.T) {
			done := make(chan string, 1)
			start := time.Now()
			go func() {
				r, _ := IntegrateStringWithParams(tc.integrand, "x", params)
				done <- r
			}()
			select {
			case res := <-done:
				elapsed := time.Since(start)
				res = strings.TrimSpace(res)
				if res == "" {
					t.Fatalf("%s: expected a non-empty result", tc.integrand)
				}
				if IsNoElementaryAnswerOutput(res) {
					t.Fatalf("%s: shipped Non-elementary for an elementary parametric family (observed after %v): %q", tc.integrand, elapsed, res)
				}
				verifyRationalOverEvenQuadraticResult(t, tc.integrand, res, "x", params)
				t.Logf("%s => (%v, len=%d) %s", tc.integrand, elapsed, len(res), res)
			case <-time.After(parallelLoadTimeout(tc.watchdog)):
				t.Fatalf("%s: did not terminate within %v", tc.integrand, parallelLoadTimeout(tc.watchdog))
			}
		})
	}
}

// verifyRationalOverEvenQuadraticResult accepts a result when either:
//   - verifyByParameterInstantiation is applicable and Valid (a pure rational identity with no
//     sign-dependent arctan term), or
//   - the result contains "arctan" and passes the branch-safe verifyAntiderivativeNumeric spot
//     check at the sampled (always B2*B0>0) real points.
//
// If neither confirms, the test fails: a wrong decomposition would already have failed the
// in-handler exact identity certificate, so this is an end-to-end sanity check, not a re-proof.
func verifyRationalOverEvenQuadraticResult(t *testing.T, integrand, result, variable string, params []string) {
	t.Helper()

	// ROOT-SUM ANSWERS FIRST. Both checkers below evaluate in the reals, and a root sum whose
	// orbit is a complex-conjugate pair was not decided that way: evalOneRootSumBlock
	// accumulated log|v|, discarding the argument and therefore the arctangent half of the
	// primitive, so a CORRECT answer read as a failure (it now keeps the phase of conjugate
	// pairs, rootSumRealBranchValue, but samples the real line only). Decide those with the branch-free
	// complex verifier instead, which differentiates Sigma c(z)*log(v) as Sigma c(z)*v'/v and so
	// never evaluates a logarithm or picks a branch. Its positive and negative controls live in
	// TestRootSumComplexDerivativeSelfCheck.
	if answerHasRootSum(result) {
		points := []map[string]float64{
			{"a": 2, "b": 1, "c": 3, "d": 1},
			{"a": 1, "b": 2, "c": 5, "d": 3},
		}
		xs := []float64{0.3, 0.9, 1.7, 2.6}
		verified := 0
		for _, binds := range points {
			worst, ok := verifyRenderedAnswerComplex(t, integrand, result, variable, binds, xs)
			if !ok {
				continue
			}
			if worst > 1e-6 {
				t.Fatalf("%s: root-sum result failed branch-free complex derivative verification "+
					"(worst relative error %.3e at %v): %q", integrand, worst, binds, result)
			}
			verified++
		}
		if verified == 0 {
			t.Fatalf("%s: root-sum result could not be evaluated for verification: %q", integrand, result)
		}
		return
	}

	if ver, applicable := verifyByParameterInstantiation(integrand, result, variable); applicable {
		if ver != nil && ver.Valid {
			return
		}
		if strings.Contains(result, "arctan") {
			// Instantiation may be inconclusive/fail for a sign-dependent formal arctan term;
			// fall through to the numeric spot-check below rather than failing immediately.
		} else {
			t.Fatalf("%s: result failed parameter-instantiation verification: %q", integrand, result)
		}
	}
	if strings.Contains(result, "arctan") {
		if verifyAntiderivativeNumeric(integrand, result, variable, params) {
			return
		}
		t.Fatalf("%s: arctan result failed branch-safe numeric spot-check: %q", integrand, result)
	}
	// No arctan term and instantiation was inapplicable: still require the numeric spot-check to
	// pass as the end-to-end sanity confirmation.
	if !verifyAntiderivativeNumeric(integrand, result, variable, params) {
		t.Fatalf("%s: result failed branch-safe numeric spot-check: %q", integrand, result)
	}
}

// TestRationalOverEvenQuadratic_QuadraticWithLinearTermDeclines verifies that the handler declines
// a denominator whose quadratic factor carries a nonzero linear term (not EVEN in u), leaving the
// integral to other routes rather than misapplying the even-quadratic partial-fraction machinery.
func TestRationalOverEvenQuadratic_QuadraticWithLinearTermDeclines(t *testing.T) {
	integrand := "1/(u^2*(b*u^2+c*u+e)^2)"
	parsed, perrs := parser.Parse(integrand)
	if len(perrs) > 0 || parsed == nil {
		t.Fatalf("parse failed for %q", integrand)
	}
	if out, ok := tryIntegrateRationalOverEvenQuadraticPower(parsed, "u"); ok {
		t.Fatalf("handler must decline a non-even quadratic factor, got %q", out)
	}
}
