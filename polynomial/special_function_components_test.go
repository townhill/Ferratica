package polynomial

// Ferratica-g1ha: two things are exercised here.
//
// Part A (already landed, commit b0d4019bc) let the function-algebra route
// (integrateOverRadicalComponents, radical_components.go) INTEGRATE a component whose antiderivative
// is a special function on principal branches (erf, erfc, erfi, FresnelS, FresnelC,
// Hypergeometric2F1), because cdEval (complex_ad_verifier.go) can now evaluate them at complex
// points and so radicalTransportVerifies / verifyAcrossRadicalComponents can certify the combined
// answer. TestSpecialFunctionComponent* below cover that.
//
// Part B (this file's guard, radical_components.go's guardBranchBlindAnswer, wired into
// IntegrateExpr in integration_service.go) closes the remaining gap: when the function-algebra
// route DECLINES for an integrand whose own square roots are Kummer-dependent, the pre-8p61
// pipeline merges the dependent radicals and integrates just ONE component of the function algebra
// (Schultz, "Trager's algorithm for integration of algebraic functions revisited", §7 Lemma 7.4).
// That merged answer is only correct on the region of C realizing that one component and can be
// flatly WRONG elsewhere -- exactly the defect verifyAcrossRadicalComponents
// (verification_components.go) already exists to catch for VerifyByDifferentiation. The guard asks
// that same machinery about IntegrateExpr's own candidate answer and blocks it, replacing it with
// Status=Unsupported/UndecidedIntegralText, ONLY on a DECISIVE refutation (a witness point where
// the merged formula's derivative disagrees with the integrand, on a component the open CAD proves
// occurs on C) -- never on an inconclusive verdict, which the answer survives unchanged.
// TestGuardBranchBlindAnswer* cover that.
import (
	"strings"
	"testing"
)

// g1haTestPoints is the task-specified sample set: x at five complex pairs straddling several
// branch cuts and the origin, all off the real axis (radical_branch_transport_test.go's header
// explains why a principal-branch radicand must never be sampled exactly on its cut).
var g1haTestPoints = []complex128{
	complex(1.3, 0.1), complex(1.3, -0.1),
	complex(-1.7, 0.1), complex(-1.7, -0.1),
	complex(0.2, 1.5), complex(0.2, -1.5),
	complex(-0.3, 1.5), complex(-0.3, -1.5),
	complex(0.4, 0.2), complex(0.4, -0.2),
}

// requireMethod fails the test unless outcome has a Certificate with exactly the given Method.
func requireMethod(t *testing.T, expr string, outcome *IntegrationOutcome, method string) {
	t.Helper()
	if outcome == nil || outcome.Certificate == nil {
		t.Fatalf("%s: expected Certificate.Method=%q, got no certificate", expr, method)
	}
	if outcome.Certificate.Method != method {
		t.Fatalf("%s: expected Certificate.Method=%q, got %q (Formatted=%q)", expr, method, outcome.Certificate.Method, outcome.Formatted)
	}
}

// isDecisiveRefutation mirrors guardBranchBlindAnswer's own definition (radical_components.go) of
// a verdict that BLOCKS an answer: Valid==false, an Error, not Skipped, and Details beginning
// "refuted:" -- verifyAcrossRadicalComponents's vocabulary for a witness point that disagreed.
// Every other shape (numericRescueOrKeep's abstention, "verification inconclusive...", "...but no
// sample point evaluated decisively") is inconclusive and must NOT be treated as a refutation.
func isDecisiveRefutation(v *VerificationResult) bool {
	return v != nil && !v.Valid && v.Error != nil && !v.Skipped && strings.HasPrefix(strings.TrimSpace(v.Details), "refuted:")
}

// --- Test 1: the flagship example (background table) --------------------------------------------

// TestSpecialFunctionComponentFlagship is the task's flagship example: on main this integrand
// returned TWICE the +1 component's Hypergeometric2F1 answer with no indicator, wrong wherever
// sqrt(x^3+x) = -sqrt(x)*sqrt(x^2+1). With part A wired in, the +1 and -1 components' answers are
// no longer certified equal (their exact-core status differs -- see radical_components.go's
// componentAnswersRelation), so the general indicator form is used and the answer visibly contains
// the integrand's OWN sqrt(x^3+x), not two copies of one component's formula.
func TestSpecialFunctionComponentFlagship(t *testing.T) {
	expr := "sqrt(x)*sqrt(x^2+1) + sqrt(x^3+x)"
	out, err := IntegrateExpr(expr, "x", nil)
	if err != nil {
		t.Fatalf("%s: err=%v", expr, err)
	}
	requireMethod(t, expr, out, "function-algebra-components")
	if !strings.Contains(out.Formatted, "sqrt(x^3 + x)/") {
		t.Fatalf("%s: Formatted does not contain the integrand's own sqrt(x^3 + x)/ (looks like two copies of one component with no indicator): %s", expr, out.Formatted)
	}
	requireCorrectAt(t, expr, out.Formatted, nil, g1haTestPoints)
}

// --- Test 2: erf and FresnelS components ---------------------------------------------------------

func TestSpecialFunctionComponentErf(t *testing.T) {
	expr := "exp(-x^2)*(1 + sqrt(x^2)/x)"
	out, err := IntegrateExpr(expr, "x", nil)
	if err != nil {
		t.Fatalf("%s: err=%v", expr, err)
	}
	requireMethod(t, expr, out, "function-algebra-components")
	if !strings.Contains(out.Formatted, "erf(") {
		t.Fatalf("%s: expected an erf( term, got %s", expr, out.Formatted)
	}
	requireCorrectAt(t, expr, out.Formatted, nil, g1haTestPoints)
}

func TestSpecialFunctionComponentFresnel(t *testing.T) {
	expr := "sin(x^2)*(1 + sqrt(x^2)/x)"
	out, err := IntegrateExpr(expr, "x", nil)
	if err != nil {
		t.Fatalf("%s: err=%v", expr, err)
	}
	requireMethod(t, expr, out, "function-algebra-components")
	if !strings.Contains(out.Formatted, "FresnelS(") {
		t.Fatalf("%s: expected a FresnelS( term, got %s", expr, out.Formatted)
	}
	requireCorrectAt(t, expr, out.Formatted, nil, g1haTestPoints)
}

// --- Test 3: variation (x*erf-integrand + erf-integrand) -----------------------------------------

// TestSpecialFunctionComponentVariation covers the task's variation
// x*exp(-x^2)*(1+sqrt(x^2)/x) + exp(-x^2)*(1+sqrt(x^2)/x): measured to still route through
// function-algebra-components (the extra x*exp(-x^2) term integrates elementarily to -exp(-x^2),
// which stays inside the same +-1 component split as the erf term). Per the spec this test reports
// what actually happens rather than assuming Success.
func TestSpecialFunctionComponentVariation(t *testing.T) {
	expr := "x*exp(-x^2)*(1 + sqrt(x^2)/x) + exp(-x^2)*(1 + sqrt(x^2)/x)"
	out, err := IntegrateExpr(expr, "x", nil)
	if err != nil {
		t.Fatalf("%s: err=%v", expr, err)
	}
	if out.Certificate == nil || out.Certificate.Method != "function-algebra-components" {
		method := ""
		if out.Certificate != nil {
			method = out.Certificate.Method
		}
		t.Logf("%s: did NOT route through function-algebra-components (Method=%q, Status=%s); reporting only", expr, method, out.Status)
		return
	}
	requireCorrectAt(t, expr, out.Formatted, nil, g1haTestPoints)
}

// --- Test 4: partial/residual component -----------------------------------------------------------

// TestSpecialFunctionComponentPartialResidual covers the task's fourth background-table row: the
// component route declines because one component's own integral is only partial/residual, and the
// old pipeline's own answer for the merged integrand is measured to be "Non-elementary integral"
// (a sentinel, not a formula) -- so there is nothing for VerifyByDifferentiation to decisively
// refute. If a future change made this integrand return an actual algebraic Success formula, this
// test still requires that formula to be correct at every sample point.
func TestSpecialFunctionComponentPartialResidual(t *testing.T) {
	expr := "exp(-x^2)*sqrt(x)*sqrt(x+1) + exp(-x^2)*sqrt(x^2+x)"
	out, err := IntegrateExpr(expr, "x", nil)
	if err != nil {
		t.Fatalf("%s: err=%v", expr, err)
	}
	if out.Status == IntegrationStatusSuccess {
		requireCorrectAt(t, expr, out.Formatted, nil, g1haTestPoints)
		return
	}
	ver := VerifyByDifferentiation(expr, out.Formatted, "x")
	if isDecisiveRefutation(ver) {
		t.Fatalf("%s: Status=%s carries a formula (%q) that VerifyByDifferentiation decisively refutes: %s", expr, out.Status, out.Formatted, ver.Details)
	}
	t.Logf("%s: Status=%s Formatted=%q (not decisively refuted: Valid=%v Skipped=%v Details=%s)", expr, out.Status, out.Formatted, ver.Valid, ver.Skipped, ver.Details)
}

// --- Test 5: guardBranchBlindAnswer unit tests with synthetic outcomes ---------------------------

// TestGuardBranchBlindAnswerSynthetic exercises guardBranchBlindAnswer directly against
// constructed IntegrationOutcome values, per the task spec's four scenarios (a)-(d).
func TestGuardBranchBlindAnswerSynthetic(t *testing.T) {
	const expr = "sqrt(x)*sqrt(x+1) + sqrt(x^2+x)"

	t.Run("a_branch_blind_merged_answer_is_blocked", func(t *testing.T) {
		// The merged-radical antiderivative of 2*sqrt(x^2+x) -- exactly what the pre-8p61
		// pipeline would produce by merging sqrt(x)*sqrt(x+1) and sqrt(x^2+x) into one radical
		// and integrating the +1 component alone. First confirm it really is an antiderivative
		// of 2*sqrt(x^2+x) (task spec: "verify ... with complex AD first, and fix it if it does
		// not") before using it to test the guard.
		formula := "2*((2*x+1)/4*sqrt(x^2+x) - (1/8)*log(2*x+1+2*sqrt(x^2+x)))"
		selfCheck := VerifyByDifferentiation("2*sqrt(x^2+x)", formula, "x")
		if !selfCheck.Valid || selfCheck.IsSkipped() {
			t.Fatalf("candidate merged-radical formula does not differentiate to 2*sqrt(x^2+x): %+v", selfCheck)
		}

		synthetic := &IntegrationOutcome{
			Expr: expr, Variable: "x", Formatted: formula,
			Status: IntegrationStatusSuccess, Semantics: IntegrationSemanticProvedElementary,
		}
		out := guardBranchBlindAnswer(expr, "x", synthetic, nil)
		if out.Formatted != UndecidedIntegralText {
			t.Fatalf("expected Formatted=%q, got %q", UndecidedIntegralText, out.Formatted)
		}
		if out.Status != IntegrationStatusUnsupported {
			t.Fatalf("expected Status=%q, got %q", IntegrationStatusUnsupported, out.Status)
		}
		if out.Certificate == nil || !strings.Contains(out.Certificate.Reason, "refuted") {
			reason := ""
			if out.Certificate != nil {
				reason = out.Certificate.Reason
			}
			t.Fatalf("expected Certificate.Reason to mention \"refuted\", got %q", reason)
		}
	})

	t.Run("b_correct_component_route_answer_is_unchanged", func(t *testing.T) {
		correct, err := IntegrateExpr(expr, "x", nil)
		if err != nil {
			t.Fatalf("err=%v", err)
		}
		synthetic := &IntegrationOutcome{Expr: expr, Variable: "x", Formatted: correct.Formatted, Status: IntegrationStatusSuccess}
		out := guardBranchBlindAnswer(expr, "x", synthetic, nil)
		if out != synthetic {
			t.Fatalf("expected the correct component-route answer to be left unchanged (same pointer), got a new outcome: %+v", out)
		}
	})

	t.Run("c_no_dependency_integrand_is_unchanged", func(t *testing.T) {
		expr2 := "sqrt(x)*sqrt(x+1)"
		synthetic := &IntegrationOutcome{Expr: expr2, Variable: "x", Formatted: "anything, doesn't matter", Status: IntegrationStatusSuccess}
		out := guardBranchBlindAnswer(expr2, "x", synthetic, nil)
		if out != synthetic {
			t.Fatalf("expected an integrand with no Kummer dependency to be left unchanged (same pointer), got %+v", out)
		}
	})

	t.Run("d_schultz_undefined_component_is_unchanged", func(t *testing.T) {
		// int dx/(x+sqrt(x^2)): the eps=-1 component is undefined (Schultz's own exclusion
		// example, radical_components.go), so the verifier abstains rather than refuting --
		// this must NOT be blocked.
		expr3 := "1/(x+sqrt(x^2))"
		synthetic := &IntegrationOutcome{Expr: expr3, Variable: "x", Formatted: "log(x)/2", Status: IntegrationStatusSuccess}
		out := guardBranchBlindAnswer(expr3, "x", synthetic, nil)
		if out != synthetic {
			var details string
			if out.Certificate != nil && out.Certificate.Verification != nil {
				details = out.Certificate.Verification.Details
			}
			t.Fatalf("REPORT (spec: report instead of changing the assertion if this turns out refuted): "+
				"expected unchanged (verifier inconclusive, not refuting), got a new outcome; Details=%q", details)
		}
	})
}

// --- Test 6: end to end ---------------------------------------------------------------------------

// TestGuardBranchBlindAnswerEndToEnd is a naturally-occurring (not synthetic) trigger of the guard,
// found by trying the task spec's suggested integrand plus two of the task author's own: the
// function-algebra route declines (integrateOverRadicalComponents returns handled=false) for
// 1/(sqrt(x)*sqrt(x+1)+sqrt(x^2+x)+1), the pre-8p61 pipeline merges the dependent radicals and
// returns a log-formula answer, and that answer is measured to be WRONG at x=-6.3+0.1i (relative
// error ~0.92, confirmed independently by verifyByComplexADAt outside the guard) -- so the guard's
// block here prevents a genuinely wrong answer, not merely a hypothetical one.
func TestGuardBranchBlindAnswerEndToEnd(t *testing.T) {
	expr := "1/(sqrt(x)*sqrt(x+1)+sqrt(x^2+x)+1)"

	// This test used to require the function-algebra route to DECLINE here, so that IntegrateExpr
	// reached the guard. Since Ferratica-yr0x (PR #129: the component where
	// sqrt(x^2+x) = -sqrt(x)*sqrt(x+1) no longer accepts the zero candidate H and integrates to x),
	// the route integrates EVERY component and IntegrateExpr returns a correct, component-aware
	// answer, checked at the end of this test. The guard is therefore exercised directly on the
	// exact outcome the pre-8p61 path produces (integrateExprUntransported + transport is what
	// IntegrateExpr runs when the route declines), which keeps this an end-to-end test of the
	// guard on a real branch-blind formula rather than a stub.
	oldOut, err := integrateExprUntransported(expr, "x", DefaultIntegrateOptions())
	if err != nil {
		t.Fatalf("%s: integrateExprUntransported err=%v", expr, err)
	}
	transportOutcomeRadicals(oldOut, expr, "x")
	oldFormula := oldOut.Formatted
	if oldFormula == "" || isNonElementaryOutputString(oldFormula) {
		t.Fatalf("%s: expected the pre-guard pipeline to return an actual formula, got %q", expr, oldFormula)
	}
	// Confirm independently (not via the guard's own verifier call) that the old pipeline's
	// merged-radical formula really is wrong at the witness point the guard found.
	witness := complex(-6.3, 0.1)
	wv, werr := verifyByComplexADAt(oldFormula, expr, "x", nil, []complex128{witness})
	if werr != nil || wv.checked == 0 || wv.worst <= 1e-6 {
		t.Fatalf("%s: expected the old formula %q to disagree with the integrand at x=%v (independent check), got %+v err=%v",
			expr, oldFormula, witness, wv, werr)
	}

	out := guardBranchBlindAnswer(expr, "x", oldOut, nil)
	if out == nil {
		t.Fatalf("%s: guardBranchBlindAnswer returned nil", expr)
	}
	if out.Formatted != UndecidedIntegralText {
		t.Fatalf("%s: expected the guard to block the wrong merged-radical answer (Formatted=%q), got Formatted=%q Status=%s",
			expr, UndecidedIntegralText, out.Formatted, out.Status)
	}
	if out.Status != IntegrationStatusUnsupported {
		t.Fatalf("%s: expected Status=%q, got %q", expr, IntegrationStatusUnsupported, out.Status)
	}
	if out.Certificate == nil || out.Certificate.Method != "function-algebra-components" || !strings.Contains(out.Certificate.Reason, "refuted") {
		t.Fatalf("%s: expected a function-algebra-components certificate whose Reason mentions \"refuted\", got %+v", expr, out.Certificate)
	}

	// The full pipeline now answers this integrand correctly on EVERY component: the route's
	// answer must differentiate back to the integrand on both sides, including at the witness
	// where the old formula is wrong.
	full, err := IntegrateExpr(expr, "x", DefaultIntegrateOptions())
	if err != nil {
		t.Fatalf("%s: IntegrateExpr err=%v", expr, err)
	}
	if full.Status != IntegrationStatusSuccess || full.Formatted == "" || isNonElementaryOutputString(full.Formatted) {
		t.Fatalf("%s: expected a component-aware elementary answer, got Formatted=%q Status=%s", expr, full.Formatted, full.Status)
	}
	pts := []complex128{witness, complex(-6.3, -0.1), complex(-2.1, 0.3), complex(-0.5, 0.1), complex(0.7, 0.1), complex(2.5, -0.2)}
	fv, ferr := verifyByComplexADAt(full.Formatted, expr, "x", nil, pts)
	if ferr != nil || fv.checked != len(pts) || fv.worst > 1e-8 {
		t.Fatalf("%s: the pipeline's answer %q does not differentiate back to the integrand on every component: %+v err=%v",
			expr, full.Formatted, fv, ferr)
	}
}
