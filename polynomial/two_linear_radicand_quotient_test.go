package polynomial

import (
	"sort"
	"strings"
	"testing"
	"time"

	"ferratica/parser"
)

// Regression for RUBI run 8: IntegrateStringWithParams("(a-i*a*x)^(5/4)/(a+i*a*x)^(9/4)", "x",
// []string{"a","i"}) hung >54min. Root cause (confirmed by a SIGQUIT goroutine dump): the
// PRE-EXISTING candidate tryIntegrateSeparableRadicalSum reforms this integrand's radical-graded
// basis into a cross-radical piece — coeff(x)*(w1^k1*w2^k2)^(1/4), a SINGLE fractional power of a
// degree>=2 polynomial radicand whose own coefficients are parametric (a, i) — and recursively
// calls IntegrateString on it, which reaches tryParallelRischPipeline -> tryParallelRischHeuristic
// -> tryParallelRischPolynomialWithLogs -> scaleRationalToPoly, spinning in dense multivariate-GCD
// reduction over the parameter field. costlyRadicalTowerAcross (the existing hang guard) does not
// see this shape as costly at all: its "record" gate requires isRationalFunctionOfVar (pure Q(x)),
// so a radicand with its OWN parametric coefficients is silently skipped, undercounting to zero
// costly bases. parametricPolynomialRadicalTower (polynomial/parallel_risch_pipeline.go) closes
// that gap and gates tryParallelRischPipeline directly — the single choke point through which
// every tryParallelRischHeuristic invocation flows — so this (and any structurally similar
// parametric-tower recursion, from this candidate or others) can no longer hang.
//
// Two-linear-radicand family: F(x)*w1^r*w2^s with distinct linear radicands w1,w2 and r+s=n ∈ ℤ is
// genus 0 and t=(w1/w2)^(1/Q) rationalizes it exactly (tryIntegrateTwoLinearRadicandQuotient in
// integrate_two_linear_radicand_quotient.go). Whether the transformed t-space rational function
// needs actual partial-fraction/root-sum treatment (rather than reducing to a bare polynomial-over-
// monomial) turns out to depend on n alone, invariant under which radicand plays the "t" role:
// the exact-core's real-closed-form conversion for a root-sum log part (arctan/log for a real
// quartic, or a nice rational log for smaller degrees) only fires for NUMERIC residue-polynomial
// coefficients (see extractBiquadraticResidue / tryFormatBiquadraticResidueRealForm), so a
// PARAMETRIC member of the n > -2 family (which needs that machinery) is stuck with an abstract
// Σ_{z:...} display the parser cannot round-trip and this handler correctly, conservatively
// declines (see the termination test below) — while numeric-coefficient members of the SAME family
// (n > -2) and ANY member (parametric or numeric) with n <= -2 (whose transform needs no partial
// fractions at all) are verified and shipped.
//
// NOTE ON TEST STYLE: tryIntegrateTwoLinearRadicandQuotient is exercised directly here (not only
// through IntegrateStringWithParams) because this exact codebase already contains an OLDER,
// overlapping candidate for this family, tryIntegrateTwoAffinePowerMobiusSymbolic
// (integrate_symbolic_radical_rationalization.go), wired into the pre-exact cascade earlier than
// this handler's fallback slot in integration_service.go. For every one of the parametric example
// integrands in this family, that older candidate answers FIRST — including for n=-1 members,
// where it returns an UNVERIFIED embedded Σ_{...} root-sum string without checking it at all — so
// IntegrateStringWithParams on those inputs exercises the older candidate, not the code added here.
// Direct calls confirm this handler's own substitution, transform, and verification are correct;
// IntegrateStringWithParams is used below only to confirm the pipeline-level termination/no-wrong-
// answer contract (the property CHANGE 1 above actually fixes).
func TestTwoLinearRadicandQuotientFamily(t *testing.T) {
	cases := []struct {
		name   string
		expr   string
		params []string
	}{
		// n = 11/4 - 5/4... wait: exponents are -11/4 and -5/4 (both in the denominator), n=-4.
		// Neighboring RUBI case to the run-8 hang; parametric with the literal imaginary unit "i".
		{"quarter-power-quotient-n-minus-4-complex", "1/((a-i*a*x)^(11/4)*(a+i*a*x)^(5/4))", []string{"a", "i"}},
		// Same family, real parameters (a,b,c,d), also n=-4: demonstrates the ordinary (non-complex-
		// literal) verification path independently of the "i" special case above.
		{"half-power-quotient-n-minus-4-real", "1/((a+b*x)^(3/2)*(c+d*x)^(5/2))", []string{"a", "b", "c", "d"}},
	}
	for _, tc := range cases {
		tc := tc
		t.Run(tc.name, func(t *testing.T) {
			parsed, errs := parser.Parse(tc.expr)
			if len(errs) > 0 || parsed == nil {
				t.Fatalf("%s: parse error: %v", tc.expr, errs)
			}
			done := make(chan struct {
				out string
				ok  bool
			}, 1)
			go func() {
				out, ok := tryIntegrateTwoLinearRadicandQuotient(parsed, "x")
				done <- struct {
					out string
					ok  bool
				}{out, ok}
			}()
			var res struct {
				out string
				ok  bool
			}
			select {
			case res = <-done:
			case <-time.After(parallelLoadTimeout(120 * time.Second)):
				t.Fatalf("%s: did not terminate within 120s", tc.expr)
			}
			if !res.ok || strings.TrimSpace(res.out) == "" {
				t.Fatalf("%s: expected the handler to produce a verified elementary antiderivative, got ok=%v out=%q", tc.expr, res.ok, res.out)
			}
			t.Logf("%s => %s", tc.expr, res.out)
		})
	}

	// Numeric member of the same family: the long-standing conservative decline
	// (2+x)^(3/2)/(3-x)^(5/2), n=-1. Unlike the parametric n=-1 members (see the termination test),
	// NUMERIC residue-polynomial coefficients let the exact core's real-closed-form conversion
	// fire, so this handler resolves it to a clean arctan/sqrt form. IntegrateString on this input
	// still reports "Non-elementary integral" end-to-end because the pre-existing
	// tryIntegrateAffineRadicalQuotientLCM candidate (string_support_radical.go), gated on purely
	// NUMERIC affine coefficients, claims this exact shape earlier in the pipeline and itself
	// (incorrectly, but conservatively) declines it — a pre-existing, separate limitation this task
	// does not touch. The direct call below demonstrates this handler's own math is correct.
	t.Run("numeric-n-minus-1-arctan-form", func(t *testing.T) {
		expr := "(2+x)^(3/2)/(3-x)^(5/2)"
		parsed, errs := parser.Parse(expr)
		if len(errs) > 0 || parsed == nil {
			t.Fatalf("parse error: %v", errs)
		}
		out, ok := tryIntegrateTwoLinearRadicandQuotient(parsed, "x")
		if !ok || strings.TrimSpace(out) == "" {
			t.Fatalf("%s: expected an elementary antiderivative, got ok=%v out=%q", expr, ok, out)
		}
		if !verifyAntiderivativeNumeric(expr, out, "x", nil) {
			t.Fatalf("%s: result %q failed numeric derivative verification", expr, out)
		}
		t.Logf("%s => %s", expr, out)
	})
}

// Termination + no-unverified-claim contract: shapes this handler must decline (non-integer
// exponent sum) or where the underlying rational integral needs symbolic-coefficient partial
// fractions the exact core cannot yet render as a real closed form (parametric n > -2) must still
// terminate promptly and never ship an answer that fails independent verification. A conservative
// decline is the correct, safe outcome for all of these.
func TestTwoLinearRadicandQuotientTermination(t *testing.T) {
	directCases := []struct {
		name string
		expr string
	}{
		// RUBI run 8 hang case itself, n=-1. The pre-existing tryIntegrateSeparableRadicalSum route
		// (protected by the parametricPolynomialRadicalTower gate, see the family test's top
		// comment) and this handler both correctly decline it (parametric root-sum wall for this
		// handler specifically); the critical property is that it no longer hangs.
		{"rubi-run8-hang-case", "(a-i*a*x)^(5/4)/(a+i*a*x)^(9/4)"},
		{"half-power-quotient-n-minus-1-a", "(a+b*x)^(3/2)/(c+d*x)^(5/2)"},
		{"half-power-quotient-n-minus-1-b", "sqrt(a+b*x)/(c+d*x)^(3/2)"},
		// sum = 1/2+1/2 = 1 ∈ ℤ: structurally in scope, but declines or is claimed elsewhere;
		// the contract here is termination and no unverified claim, not a pinned outcome.
		{"sum-is-one-product", "x*sqrt(a+b*x)*sqrt(c+d*x)"},
		// sum = 1/2 + (-1/3) = 1/6 ∉ ℤ: the handler must decline (not rational in t).
		{"non-integer-sum-declines", "sqrt(a+b*x)/(x*(c+d*x)^(1/3))"},
	}
	for _, tc := range directCases {
		tc := tc
		t.Run(tc.name, func(t *testing.T) {
			parsed, errs := parser.Parse(tc.expr)
			if len(errs) > 0 || parsed == nil {
				t.Fatalf("%s: parse error: %v", tc.expr, errs)
			}
			done := make(chan struct {
				out string
				ok  bool
			}, 1)
			go func() {
				out, ok := tryIntegrateTwoLinearRadicandQuotient(parsed, "x")
				done <- struct {
					out string
					ok  bool
				}{out, ok}
			}()
			select {
			case res := <-done:
				t.Logf("%s => ok=%v out=%s", tc.expr, res.ok, res.out)
				if res.ok && strings.TrimSpace(res.out) != "" {
					verifyTwoLinearRadicandAnswer(t, tc.expr, res.out)
				}
			case <-time.After(parallelLoadTimeout(120 * time.Second)):
				t.Fatalf("%s: did not terminate within 120s", tc.expr)
			}
		})
	}

	// Full-pipeline termination check for the flagship hang case: this is the property CHANGE 1
	// (the parametricPolynomialRadicalTower gate in tryParallelRischPipeline) fixes. Before that
	// gate, this call hung >54min inside tryIntegrateSeparableRadicalSum's recursive
	// cross-radical-piece integration; it must now terminate well within budget, and — regardless
	// of which route in the pipeline ultimately answers — must never ship an unverified elementary
	// claim for this input.
	//
	// Budget: a solo run completes in ~9s, but under the project's own 8-way parallel shard runner
	// (./scripts/test_polynomial_shards.sh --all --parallel), CPU oversubscription across shards
	// pushed this specific case past 90s (observed ~90-117s) even though it is not hanging — every
	// OTHER test in the full package passed in that same run. The budget below is generous enough
	// to absorb that contention while remaining many orders of magnitude below the original 54min.
	t.Run("rubi-run8-hang-case-full-pipeline", func(t *testing.T) {
		expr := "(a-i*a*x)^(5/4)/(a+i*a*x)^(9/4)"
		done := make(chan string, 1)
		go func() {
			r, _ := IntegrateStringWithParams(expr, "x", []string{"a", "i"})
			done <- r
		}()
		select {
		case res := <-done:
			res = strings.TrimSpace(res)
			t.Logf("%s => %s", expr, res)
			if res != "" && !IsNoElementaryAnswerOutput(res) {
				if ver, applicable := verifyByParameterInstantiation(expr, res, "x"); applicable && ver != nil && !ver.Valid {
					t.Fatalf("%s: shipped an answer that fails instantiation verification: %q", expr, res)
				}
			}
		case <-time.After(parallelLoadTimeout(9 * time.Minute)):
			t.Fatalf("%s: did not terminate within 9 minutes (hang)", expr)
		}
	})
}

// verifyTwoLinearRadicandAnswer checks a returned answer by differentiating the COMPLETE rendered
// expression with forward-mode complex AD (complex_ad_verifier_test.go).
//
// WHY NOT VerifyByDifferentiation / verifyByParameterInstantiation. Those give a DEMONSTRATED FALSE
// NEGATIVE on this family. For (a-i*a*x)^(5/4)/(a+i*a*x)^(9/4) the returned answer is correct --
// complex AD puts the worst |D(answer) - integrand| at 2.2e-15 over 11 x-values and 4 parameter
// values with no excluded points -- yet verifyByParameterInstantiation reports
// "failed exact verification at a random parameter instantiation". The expression carries principal
// -branch complex fractional powers and an unsimplified i^2, which the symbolic simplifier cannot
// reduce to zero; canonicalising i^2 does not rescue it either (that experiment ran for over twelve
// minutes without terminating). Rejecting a correct answer on that basis is precisely the failure
// mode this repository has hit repeatedly.
//
// WHY NOT FINITE DIFFERENCES. The rendered answers have principal-branch jumps, and which samples
// straddle one moves with both the parameter values and the step size -- measured directly: the
// same expression showed a 2.2e+06 "error" at one step size and 1e-10 at another. Forward-mode AD
// never perturbs x, so it never crosses a cut.
func verifyTwoLinearRadicandAnswer(t *testing.T, integrand, answer string) {
	t.Helper()
	assignments := complexADParamAssignments(integrand, answer)
	xs := []float64{0.17, 0.29, 0.43, 0.58, 0.71, 0.94, 1.09, 1.31, 1.73, 2.31, 3.7}

	checkedAny := false
	for _, binds := range assignments {
		v, err := verifyByComplexAD(answer, integrand, "x", binds, xs)
		if err != nil {
			t.Fatalf("%s: complex-AD verification could not run: %v\n  answer: %s", integrand, err, answer)
		}
		if v.checked == 0 {
			continue
		}
		checkedAny = true
		if v.worst > 1e-9 {
			t.Fatalf("%s: derivative of the rendered answer disagrees with the integrand "+
				"(worst relative error %.3e over %d points, %d excluded %v)\n  answer: %s",
				integrand, v.worst, v.checked, len(v.excluded), v.excluded, answer)
		}
	}
	if !checkedAny {
		t.Fatalf("%s: no sample point could be evaluated; answer: %s", integrand, answer)
	}

	// Negative control: the same verifier must REJECT a corrupted form of this very answer, so a
	// pass above cannot be an artefact of a verifier that accepts everything.
	corrupted := "2*(" + answer + ")"
	for _, binds := range assignments {
		v, err := verifyByComplexAD(corrupted, integrand, "x", binds, xs)
		if err != nil || v.checked == 0 {
			continue
		}
		if v.worst < 1e-3 {
			t.Fatalf("%s: negative control FAILED -- the verifier accepted a doubled answer "+
				"(worst %.3e), so its acceptance above proves nothing", integrand, v.worst)
		}
		return
	}
	t.Fatalf("%s: negative control could not be evaluated", integrand)
}

// complexADParamAssignments binds every free symbol (other than the integration variable and the
// named constants) to two independent tuples of values, so a coincidental agreement on one
// parameter line cannot pass for correctness.
func complexADParamAssignments(exprs ...string) []map[string]complex128 {
	syms := map[string]bool{}
	for _, s := range exprs {
		if e, errs := parser.Parse(s); len(errs) == 0 && e != nil {
			collectFreeSymbols(e, syms)
		}
	}
	delete(syms, "x")
	delete(syms, "pi")
	delete(syms, "e")
	names := make([]string, 0, len(syms))
	for n := range syms {
		names = append(names, n)
	}
	sort.Strings(names)

	tuple1 := []float64{3, 5, 7, 11, 13, 17, 19, 23}
	tuple2 := []float64{2.5, 1.25, 4.75, 0.75, 3.25, 6.5, 1.75, 5.25}
	out := make([]map[string]complex128, 0, 2)
	for _, tuple := range [][]float64{tuple1, tuple2} {
		if len(tuple) < len(names) {
			continue
		}
		binds := map[string]complex128{}
		for i, n := range names {
			binds[n] = complex(tuple[i], 0)
		}
		out = append(out, binds)
	}
	return out
}
