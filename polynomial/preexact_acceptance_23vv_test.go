package polynomial

// Tests for the pre-exact acceptance gate (preexact_acceptance.go, Ferratica-23vv).
//
// The wrong answers pinned here are the ones the gate was written for. Each was shipped as Status
// Success / Verified=true by a pre-exact theorem route on the base tree and checked by principal-
// branch complex AD at 22 off-axis samples. A pin asserts that the pre-exact stage no longer ships
// the string and that whatever IntegrateExpr returns instead is either not a Success or an answer
// that checks out off the real axis, at both signs of every parameter.

import (
	"fmt"
	"math/cmplx"
	"strings"
	"testing"

	"ferratica/parser"
)

// --- helpers --------------------------------------------------------------------------------------

// pin23vvAnswerChecks reports whether answer differentiates to expr by principal-branch complex AD
// at radicalTransportSamples under both signs of every parameter, with at least two thirds of the
// samples evaluable. A rendered root sum goes through the bv3j verifier instead.
func pin23vvAnswerChecks(expr, answer, variable string) (bool, string) {
	if answerHasRootSum(answer) {
		v := verifyRenderedRootSumNumeric(expr, answer, variable)
		return v == renderedMatch, "rendered root sum verdict " + v.String()
	}
	aAST, errs := parser.Parse(answer)
	if len(errs) > 0 || aAST == nil {
		return false, fmt.Sprintf("answer %q does not parse", answer)
	}
	iAST, errs := parser.Parse(expr)
	if len(errs) > 0 || iAST == nil {
		return false, fmt.Sprintf("integrand %q does not parse", expr)
	}
	for _, b := range radicalTransportBindings(radicalTransportParams(variable, iAST, aAST)) {
		v, err := verifyByComplexADAt(answer, expr, variable, b, radicalTransportSamples)
		if err != nil {
			return false, err.Error()
		}
		if v.checked*3 < 2*len(radicalTransportSamples) {
			return false, fmt.Sprintf("only %d of %d samples evaluable at binding %v (%v)", v.checked, len(radicalTransportSamples), b, v.excluded)
		}
		if v.worst > 1e-5 {
			return false, fmt.Sprintf("D(answer) != integrand: worst relative error %.3g at binding %v", v.worst, b)
		}
	}
	return true, ""
}

// observe23vv records every acceptance decision made while f runs.
type decision23vv struct {
	method, formatted string
	d                 preExactDecision
}

func observe23vv(f func()) []decision23vv {
	var got []decision23vv
	restore := setPreExactDecisionObserver(func(method, formatted string, d preExactDecision) {
		got = append(got, decision23vv{method, formatted, d})
	})
	defer restore()
	f()
	return got
}

func integrate23vv(expr string, params []string) (*IntegrationOutcome, error) {
	return IntegrateExpr(expr, "x", &IntegrateOptions{
		Params:          params,
		AllowSplit:      true,
		AllowHeuristics: true,
		Verify:          true,
		DisplayMode:     AlgebraicLogDisplayExplicit,
	})
}

// --- classification -------------------------------------------------------------------------------

func TestClassifyPreExactVerification23vv(t *testing.T) {
	cases := []struct {
		name        string
		ver         *VerificationResult
		declineHard bool
		want        preExactVerdict
	}{
		{"declineHard", nil, true, preExactRefuted},
		{"declineHard beats a valid record", &VerificationResult{Valid: true, Details: "ok"}, true, preExactRefuted},
		{"nil", nil, false, preExactInconclusive},
		{"valid", &VerificationResult{Valid: true, Details: "✓ verified: D(integral) = integrand"}, false, preExactVerified},
		{"skipped flag", &VerificationResult{Valid: true, Skipped: true, Details: "theorem text"}, false, preExactInconclusive},
		// Ferratica-m3xp8: the skip is the typed verdict. The Details substring "skipped:" used
		// to make a Valid record a skip (the one producer that forgot Skipped is fixed), and no longer
		// does: a record that is a skip says so by Verdict or Skipped.
		{"skipped constructor", newSkipped("skipped: unsupported verification syntax"), false, preExactInconclusive},
		{"skipped spelling alone is no longer a skip", &VerificationResult{Valid: true, Details: "skipped: unsupported verification syntax"}, false, preExactVerified},
		{"route recomputation is not a verification", newRouteRecomputation("route recomputation: the candidate is the route's own text"), false, preExactInconclusive},
		{"typed refuted", newRefuted(nil, "no prefix needed"), false, preExactRefuted},
		{"real-axis rejection", &VerificationResult{Details: "rejected by real-axis numeric finite difference: D(integral) does not match the integrand"}, false, preExactRefuted},
		{"component witness", &VerificationResult{Details: "refuted: D(integral) != integrand on component (+,-); witness x = -2+0.1i, relative error 2e+00"}, false, preExactRefuted},
		{"complex-AD hypergeometric", &VerificationResult{Details: "failed complex-AD verification on parameter set 1 (params [a]): worst relative error 1.2"}, false, preExactRefuted},
		{"symbolic non-zero is a possible false negative (eln7)", &VerificationResult{Details: "verification failed: difference is non-zero"}, false, preExactInconclusive},
		{"zero equivalence unknown", &VerificationResult{Details: "verification inconclusive: zero equivalence could not be certified in the field tower"}, false, preExactInconclusive},
		{"2^d component guardrail", &VerificationResult{Details: "verification inconclusive: 2^5 branch components exceed the guardrail of 2^4"}, false, preExactInconclusive},
		{"unrealized component undecided", &VerificationResult{Details: "D(integral) = integrand fails on component(s) (+); that no test point realizes; whether they occur is undecided (Corless-Jeffrey §7)"}, false, preExactInconclusive},
		{"realized component without a witness", &VerificationResult{Details: "D(integral) = integrand fails on component(s) (+), which occur on C (open CAD), but no sample point evaluated decisively"}, false, preExactInconclusive},
		{"unsupported expressions", &VerificationResult{Details: "integral contains unsupported expressions for verification"}, false, preExactInconclusive},
		{"parse failure", &VerificationResult{Details: "integral expression could not be parsed for verification"}, false, preExactInconclusive},
		{"empty", &VerificationResult{Details: "cannot verify empty expressions"}, false, preExactInconclusive},
		{"instantiated check", &VerificationResult{Details: "failed exact verification at a random parameter instantiation"}, false, preExactInconclusive},
		{"instantiated check (current spelling)", newInconclusive(nil, instantiatedFailDetails), false, preExactInconclusive},
		// Ferratica-ngb1i: a pass at the two fixed tuples is a sample, not a verification; the
		// acceptor tries the exact field certificate (3a) and otherwise ships it pending review (3b).
		{"instantiated pass is not a verification", newInstantiated(instantiatedPassDetails), false, preExactInconclusive},
		{"invalid without details", &VerificationResult{}, false, preExactInconclusive},
	}
	for _, tc := range cases {
		got, reason := classifyPreExactVerification(tc.ver, tc.declineHard)
		if got != tc.want {
			t.Errorf("%s: verdict %v, want %v (reason %q)", tc.name, got, tc.want, reason)
		}
		if strings.Contains(reason, "skipped:") {
			t.Errorf("%s: the reason %q contains the substring \"skipped:\", which IsSkipped reads as a verdict", tc.name, reason)
		}
	}
}

// The prefixes the classifier maps are produced by the verifiers it reads. A wrong closed form
// whose symbolic check was a false negative is turned into the decisive spelling by the numeric
// rescue, and that must be the refutation the classifier sees.
func TestClassifyPreExactVerification23vv_RealProducers(t *testing.T) {
	symbolic := &VerificationResult{Valid: false, Details: "verification failed: difference is non-zero"}
	if got, _ := classifyPreExactVerification(symbolic, false); got != preExactInconclusive {
		t.Fatalf("the symbolic non-zero result alone must be inconclusive, got %v", got)
	}
	// 2*arctan(exp(x)) is the primitive of sech(x), not of 3*sech(x).
	rescued := numericRescueOrKeep("3/cosh(x)", "2*arctan(exp(x))", "x", symbolic)
	if got, reason := classifyPreExactVerification(rescued, false); got != preExactRefuted {
		t.Fatalf("a wrong closed form rescued by the numeric oracle must classify as refuted, got %v (%q); result %+v", got, reason, rescued)
	}
	// And a correct one that the symbolic path could not reduce must NOT be a refutation.
	good := numericRescueOrKeep("1/cosh(x)", "2*arctan(exp(x))", "x", symbolic)
	if got, reason := classifyPreExactVerification(good, false); got == preExactRefuted {
		t.Fatalf("a correct closed form was classified refuted (%q); result %+v", reason, good)
	}
}

// --- the independent refuter ----------------------------------------------------------------------

func TestPreExactRefuter23vv_WrongAnswersAreRefuted(t *testing.T) {
	cases := []struct{ name, expr, answer string }{
		{"W1 log quotient", "(2*log(x)+2)/(2*log(x)+3)^2", "x/(2*log(x) + 3)"},
		{"W2 csc^2 with a dropped denominator", "(x/3+1)*csc(2*x)^2", "(-1/2)*(3 + x)*cot(2*x) + (1/4)*log(sin(2*x))"},
		{"W3 dependent log", "3/(x*log(x)*log(2*x))", "(1/log(2))*log(log(x)/log(2*x))"},
		{"W4 sech scaled", "3/cosh(x)", "2*arctan(exp(x))"},
		{"W5 half angle, wrong where cos(x/2)<0", "sqrt(1+cos(x))", "sqrt(2)*(2*(sin((x)/2)))"},
		{"W6 fourth root of a square", "x*(((1-x^2)^2)^(1/4)+(1-x^2)^(1/2)+(1-x^2)^(3/2))", "(-1/5)*sqrt(1 - x^2)^5 + (-2/3)*sqrt(1 - x^2)^3"},
		{"W7 sqrt of a cube", "sin(x)/sqrt(cos(x)^3)", "(2)*((cos(x))^(-1/2))"},
		{"W9 log(x^2)/2 is not log(x)", "x^x*(log(x^2)/2+1)", "x^x"},
		{"W10 log(x^2) is not 2*log(x)", "exp(x)*(log(x^2)+2/x)", "2*((log(x))*exp(x))"},
		{"W11 hyperbolic", "x*tanh(x)*cosh(x)", "tanh(x)*x*sinh(x) - tanh(x)*cosh(x)"},
	}
	for _, tc := range cases {
		refuted, detail := preExactIndependentRefutation(tc.expr, tc.answer, "x", nil)
		if !refuted {
			t.Errorf("%s: %q for %q was not refuted", tc.name, tc.answer, tc.expr)
			continue
		}
		if !strings.Contains(detail, "256 bits") {
			t.Errorf("%s: refutation detail %q does not state the 256-bit confirmation", tc.name, detail)
		}
	}
	// A parametric answer wrong only for a < 0: the generic positive binding agrees, the negative one refutes.
	if refuted, detail := preExactIndependentRefutation("arcsin(x/a)^2/sqrt(a^2-x^2)", "(1/3)*arcsin(x/a)^3", "x", []string{"a"}); !refuted {
		t.Errorf("W8: arcsin(x/a)^3/3 is wrong for a < 0 and must be refuted")
	} else if !strings.Contains(detail, "a=-") {
		t.Errorf("W8: the refutation should be found at the NEGATIVE binding of a, got %q", detail)
	}
}

// sec(x)^(3/2) = -cos(x)^(-3/2) for real x with cos(x) < 0 (Corless-Jeffrey p.32), and nowhere else. This answer was in the
// list of correct ones below until the refuter also read real points (Ferratica-uvrv3).
func TestPreExactRefuter23vv_ReciprocalRootIsRefutedOnTheRealLine(t *testing.T) {
	if refuted, detail := preExactIndependentRefutation("sin(x)^5/cos(x)^(5/2)", "(2/3)*sec(x)^(3/2) + 4*cos(x)^(1/2) + (-2/5)*cos(x)^(5/2)", "x", nil); !refuted || !strings.Contains(detail, "real line") {
		t.Errorf("not refuted on the real line: %v, %s", refuted, detail)
	}
}

func TestPreExactRefuter23vv_CorrectAnswersAreNotRefuted(t *testing.T) {
	cases := []struct{ name, expr, answer string }{
		{"sech", "1/cosh(x)", "2*arctan(exp(x))"},
		{"x csc^2", "x*csc(x)^2", "-1*x*cot(x) + log(sin(x))"},
		{"scaled csc^2", "(x/3+1)*csc(2*x)^2", "(-1/6)*(3 + x)*cot(2*x) + (1/12)*log(sin(2*x))"},
		{"dependent log", "1/(x*log(x)*log(2*x))", "(1/log(2))*log(log(x)/log(2*x))"},
		{"tan^(3/2) neighbour", "sin(x)^5/cos(x)^(5/2)", "(2/3)*cos(x)^(-3/2) + 4*cos(x)^(1/2) + (-2/5)*cos(x)^(5/2)"},
		{"x^x", "x^x*(log(x)+1)", "x^x"},
		{"exp log", "exp(x)*(log(x)+1/x)", "(log(x))*exp(x)"},
		{"arcsin power", "arcsin(x)^2/sqrt(1-x^2)", "(1/3)*arcsin(x)^3"},
		{"cube root of x", "1/(x^(1/3)+1)", "3*(x^(1/3))^2/2 - 3*x^(1/3) + 3*log(x^(1/3) + 1)"},
		{"parametric exp", "exp(a*x)", "exp(a*x)/a"},
		{"parametric sqrt, both signs", "1/sqrt(x^2+a)", "log(x + sqrt(x^2+a))"},
	}
	for _, tc := range cases {
		if refuted, detail := preExactIndependentRefutation(tc.expr, tc.answer, "x", nil); refuted {
			t.Errorf("%s: the correct answer %q for %q was refuted: %s", tc.name, tc.answer, tc.expr, detail)
		}
	}
}

// A correct high-degree partial-fraction answer whose float64 evaluation is noise-dominated: the
// float64 relative error exceeds 1e-6 at EVERY one of the 22 samples (worst 0.65), while the 256-bit
// relative error is ~1e-62. The 1.1.1.3 census found 56 such float64 "wrong" verdicts on correct
// answers; float64 alone must never refute.
func TestPreExactRefuter23vv_Float64NoiseIsNotARefutation(t *testing.T) {
	const expr = "(1-2*x)^6/((2+3*x)^5*(3+5*x)^4)"
	const answer = "((-15587341/3)*x^6 - (6049836725689/303750)*x^5 - (434588705999471/13668750)*x^4 - (2218732902975611/82012500)*x^3 - (117926760937279/9112500)*x^2 - (10022812326983/3037500)*x - (1064204105003/3037500))/(x^7 + (67/15)*x^6 + (641/75)*x^5 + (30649/3375)*x^4 + (58592/10125)*x^3 + (2488/1125)*x^2 + (176/375)*x + 16/375) + 77936705*log((15*x + 10)/(5*x + 3))"
	aAST, errs := parser.Parse(answer)
	if len(errs) > 0 {
		t.Fatalf("parse answer: %v", errs)
	}
	iAST, errs := parser.Parse(expr)
	if len(errs) > 0 {
		t.Fatalf("parse integrand: %v", errs)
	}
	noisy, big256 := 0, 0.0
	for _, x := range radicalTransportSamples {
		rel, ok := preExactFloatRel(aAST, iAST, "x", nil, x)
		if !ok || rel <= preExactRefuterFloatTol {
			continue
		}
		noisy++
		rb, okb := preExactBigRel(aAST, iAST, "x", nil, x)
		if !okb {
			t.Fatalf("the 256-bit evaluator could not evaluate a rational-times-log answer at %v", x)
		}
		if rb > big256 {
			big256 = rb
		}
	}
	if noisy == 0 {
		t.Fatalf("precondition: this answer must be float64-noisy (relative error above 1e-6 at some sample), otherwise the test proves nothing")
	}
	if big256 > 1e-30 {
		t.Fatalf("precondition: the answer is correct, so the 256-bit relative error must be ~0, got %.3g", big256)
	}
	if refuted, detail := preExactIndependentRefutation(expr, answer, "x", nil); refuted {
		t.Fatalf("a correct answer whose float64 evaluation is noisy at %d samples was refuted: %s", noisy, detail)
	}
	// The same noisy answer with one coefficient changed IS refuted.
	wrong := strings.Replace(answer, "77936705*log", "77936706*log", 1)
	if wrong == answer {
		t.Fatalf("test bug: the perturbation did not apply")
	}
	if refuted, _ := preExactIndependentRefutation(expr, wrong, "x", nil); !refuted {
		t.Fatalf("the 256-bit arbiter must still refute a genuinely wrong high-degree answer")
	}
}

func TestPreExactRefuter23vv_RootSumAnswers(t *testing.T) {
	const integrand = "1/(x^2+1)"
	// Compact spelling, as the theorem-only emitters print it.
	if refuted, d := preExactIndependentRefutation(integrand, "Σ_{z:z^2+1=0} (1/(2*z))*log(x - z)", "x", nil); refuted {
		t.Errorf("a correct compact root sum was refuted: %s", d)
	}
	if refuted, d := preExactIndependentRefutation(integrand, "Σ_{z: z^2+1 = 0} (1/(2*z))*log(x - z)", "x", nil); refuted {
		t.Errorf("a correct spaced root sum was refuted: %s", d)
	}
	for _, wrong := range []string{
		"Σ_{z:z^2+1=0} (1/z)*log(x - z)",
		"Σ_{z: z^2+1 = 0} (1/z)*log(x - z)",
	} {
		if refuted, d := preExactIndependentRefutation(integrand, wrong, "x", nil); !refuted {
			t.Errorf("the wrong root sum %q was not refuted", wrong)
		} else if !strings.Contains(d, "root sum") {
			t.Errorf("detail %q does not say it concerns a root sum", d)
		}
	}
	// Ferratica-7ijn: the compact spelling is now READ by the extractor and the verifier.
	if v := verifyRenderedRootSumNumeric(integrand, "Σ_{z:z^2+1=0} (1/(2*z))*log(x - z)", "x"); v != renderedMatch {
		t.Errorf("compact correct root sum: verdict %v, want Match", v)
	}
	if v := verifyRenderedRootSumNumeric(integrand, "Σ_{z:z^2+1=0} (1/z)*log(x - z)", "x"); v != renderedMismatch {
		t.Errorf("compact wrong root sum: verdict %v, want Mismatch", v)
	}
}

func TestExtractNumericRootSums23vv_CompactSpelling(t *testing.T) {
	for _, src := range []string{
		"Σ_{z:z^11+1=0} ((-z)/(11*z^10))*log(x - z)",
		"Σ_{z: z^11+1 = 0} ((-z)/(11*z^10))*log(x - z)",
		"Σ_{z:z^11+1 =0} ((-z)/(11*z^10))*log(x - z)",
		"(1/2)*x^2 + Σ_{r:r^8+1=0} (r)*log(x - r)",
	} {
		tmpl, blocks, err := extractNumericRootSums(src)
		if err != nil || len(blocks) != 1 {
			t.Errorf("%q: err %v, %d blocks", src, err, len(blocks))
			continue
		}
		if strings.Contains(tmpl, "Σ") {
			t.Errorf("%q: template %q still contains the block", src, tmpl)
		}
		if got := formatExpr(blocks[0].rootPoly); strings.Contains(got, "=") {
			t.Errorf("%q: defining polynomial %q kept the '=0'", src, got)
		}
	}
	for _, bad := range []string{
		"Σ_{z:z^2+1=1} z*log(x - z)", // not "= 0"
		"Σ_{z:z^2+1} z*log(x - z)",   // no condition at all
		"Σ_{z:z^2+1=10} z*log(x - z)",
	} {
		if _, _, err := extractNumericRootSums(bad); err == nil {
			t.Errorf("%q: expected an extraction error", bad)
		}
	}
}

func TestPreExactRefuter23vv_Guards(t *testing.T) {
	// Real-variable semantics: abs/sgn/sign answers are not examined off the real axis.
	if refuted, why := preExactIndependentRefutation("1/x", "log(abs(x))+1", "x", nil); refuted {
		t.Errorf("log(abs(x))+1 has real-variable semantics and must not be refuted off the real axis: %s", why)
	}
	// Real x can refute them (Ferratica-uvrv3).
	for _, ans := range []string{"sgn(x)*x", "sign(x)", "log(abs(x))*sign(x)"} {
		if refuted, why := preExactIndependentRefutation("1/x", ans, "x", nil); !refuted || !strings.Contains(why, "real line") {
			t.Errorf("%q is wrong for 1/x at real x: refuted=%v %s", ans, refuted, why)
		}
	}
	// Unparseable, empty and non-elementary answers are inconclusive.
	for _, ans := range []string{"", "Non-elementary integral", "x +* 3", "RootSum(z)"} {
		if refuted, _ := preExactIndependentRefutation("1/x", ans, "x", nil); refuted {
			t.Errorf("%q must be inconclusive", ans)
		}
	}
	// Special functions the evaluators lack are inconclusive, never refuted.
	if refuted, _ := preExactIndependentRefutation("sin(x)/x", "Si(x)", "x", nil); refuted {
		t.Errorf("Si(x) is unevaluable by the refuter and must be inconclusive")
	}
	// Division by the exact constant 0 in the answer (the 1/(1/2-2/4) builder defect) is undefined at
	// every point: a refutation by inspection (the evaluators alone would call it "unevaluable").
	if refuted, why := preExactIndependentRefutation("1/((x-1/2)*(x-2/4))",
		"(1)/((1/2 - 2/4))*log(x - 1/2) + (1)/((2/4 - 1/2))*log(x - 2/4)", "x", nil); !refuted || !strings.Contains(why, "divides by the constant 0") {
		t.Errorf("an answer that divides by the constant 0 must be refuted by inspection, got refuted=%v %q", refuted, why)
	}
	if refuted, _ := preExactIndependentRefutation("1/x", "log(x) + 1/(2 - 2)*0", "x", nil); !refuted {
		t.Errorf("a division by 2-2 must be refuted by inspection even when the quotient is multiplied by 0")
	}
	// A candidate larger than the node cap is inconclusive (CLAUDE.md §7 work cap).
	var sb strings.Builder
	sb.WriteString("x")
	for i := 0; i < preExactRefuterMaxNodes; i++ {
		sb.WriteString("+x")
	}
	if refuted, _ := preExactIndependentRefutation("1", sb.String(), "x", nil); refuted {
		t.Errorf("an over-size candidate must be inconclusive")
	}
}

// The pre-exact stage answers for the pipeline's MERGED radicals; IntegrateExpr then transports the
// answer back to the integrand's own radicals. The refuter must examine the string that ships.
func TestPreExactRefuter23vv_TransportedAnswerIsWhatIsExamined(t *testing.T) {
	const expr = "sqrt(x)*sqrt(x+1)"
	const merged = "((2*x+1)/4)*sqrt(x^2+x) - (1/8)*log(2*x+1+2*sqrt(x^2+x))"
	aAST, _ := parser.Parse(merged)
	iAST, _ := parser.Parse(expr)
	if raw, _ := preExactRefuteParsed(aAST, iAST, "x", nil); !raw {
		t.Fatalf("precondition: the merged answer must differ from sqrt(x)*sqrt(x+1) on part of C (K != 0), otherwise this proves nothing")
	}
	if refuted, d := preExactIndependentRefutation(expr, merged, "x", nil); refuted {
		t.Fatalf("the merged answer is repaired by the radical transport that ships, and must not be refuted: %s", d)
	}
	// A merged answer that is wrong for a reason the transport cannot repair stays refuted.
	badMerged := "((2*x+1)/4)*sqrt(x^2+x) - (1/4)*log(2*x+1+2*sqrt(x^2+x))"
	if refuted, _ := preExactIndependentRefutation(expr, badMerged, "x", nil); !refuted {
		t.Fatalf("a genuinely wrong merged answer must still be refuted")
	}
}

// --- the decision table ---------------------------------------------------------------------------

func TestAcceptPreExactCandidate23vv_DecisionTable(t *testing.T) {
	const (
		allowed    = "rational-root-sum-xn-plus-1" // on the allowlist
		notAllowed = "chain-rule"                  // not on it
		theorem    = "integration by parts"
		// cbrt is outside both exact field certificates' shapes (preExactExactFieldCertificate: sqrt and
		// exp integrands only; preExactTranscendentalFieldCertificate: no cbrt), and the refuter reads it
		// on the principal branch, so these rows test the allowlist and the refuter, not a certificate.
		expr = "cbrt(x)"
		good = "3/4*x*cbrt(x)"
		bad  = "3/2*x*cbrt(x)"
	)
	if !soundPreExactTheorems[allowed] || soundPreExactTheorems[notAllowed] {
		t.Fatalf("test premise: %q must be allowlisted and %q must not", allowed, notAllowed)
	}
	verified := &VerificationResult{Valid: true, Details: "✓ verified: D(integral) = integrand"}
	skipped := &VerificationResult{Valid: true, Skipped: true, Details: "skipped: unsupported verification syntax"}
	skippedSpelling := newSkipped("skipped: advisory exact field verification exceeds structural work cap")
	undecided := &VerificationResult{Details: "verification failed: difference is non-zero"}
	rejected := &VerificationResult{Details: "rejected by real-axis numeric finite difference: D(integral) does not match the integrand"}

	cases := []struct {
		name     string
		a        preExactAcceptance
		accepted bool
		refuter  bool // the independent refuter must be what declined it
		verdict  preExactVerdict
	}{
		{"verified, correct", preExactAcceptance{Method: notAllowed, TheoremDetails: theorem, Formatted: good, Ver: verified}, true, false, preExactVerified},
		{"verified, correct, no theorem text", preExactAcceptance{Method: notAllowed, Formatted: good, Ver: verified}, true, false, preExactVerified},
		{"verified, WRONG: the refuter declines a circular verification", preExactAcceptance{Method: allowed, TheoremDetails: theorem, Formatted: bad, Ver: verified}, false, true, preExactVerified},
		{"own refutation, correct string", preExactAcceptance{Method: allowed, TheoremDetails: theorem, Formatted: good, Ver: rejected}, false, false, preExactRefuted},
		{"declineHard, correct string", preExactAcceptance{Method: allowed, TheoremDetails: theorem, Formatted: good, DeclineHard: true}, false, false, preExactRefuted},
		{"skipped, allowlisted, theorem, correct", preExactAcceptance{Method: allowed, TheoremDetails: theorem, Formatted: good, Ver: skipped}, true, false, preExactInconclusive},
		{"skipped spelling, allowlisted, correct", preExactAcceptance{Method: allowed, TheoremDetails: theorem, Formatted: good, Ver: skippedSpelling}, true, false, preExactInconclusive},
		{"skipped, allowlisted, WRONG: the allowlist never overrides the refuter", preExactAcceptance{Method: allowed, TheoremDetails: theorem, Formatted: bad, Ver: skipped}, false, true, preExactInconclusive},
		{"skipped, not allowlisted, correct (pending review by default)", preExactAcceptance{Method: notAllowed, TheoremDetails: theorem, Formatted: good, Ver: skipped}, true, false, preExactInconclusive},
		{"skipped, allowlisted, NO theorem text", preExactAcceptance{Method: allowed, Formatted: good, Ver: skipped}, false, false, preExactInconclusive},
		{"skipped, not allowlisted, no theorem text (the old ship-on-skip hole)", preExactAcceptance{Method: notAllowed, Formatted: good, Ver: skipped}, false, false, preExactInconclusive},
		{"no check run, allowlisted, correct", preExactAcceptance{Method: allowed, TheoremDetails: theorem, Formatted: good}, true, false, preExactInconclusive},
		{"no check run, allowlisted, WRONG", preExactAcceptance{Method: allowed, TheoremDetails: theorem, Formatted: bad}, false, true, preExactInconclusive},
		{"no check run, not allowlisted, correct (pending review by default)", preExactAcceptance{Method: notAllowed, TheoremDetails: theorem, Formatted: good}, true, false, preExactInconclusive},
		{"no check run, not allowlisted, WRONG: the default never overrides the refuter", preExactAcceptance{Method: notAllowed, TheoremDetails: theorem, Formatted: bad}, false, true, preExactInconclusive},
		{"undecided symbolic check, allowlisted, correct", preExactAcceptance{Method: allowed, TheoremDetails: theorem, Formatted: good, Ver: undecided}, true, false, preExactInconclusive},
		{"undecided symbolic check, not allowlisted, correct (pending review by default)", preExactAcceptance{Method: notAllowed, TheoremDetails: theorem, Formatted: good, Ver: undecided}, true, false, preExactInconclusive},
		{"theorem text that starts with the skip spelling", preExactAcceptance{Method: allowed, TheoremDetails: "skipped: theorem-certified by the checked identity", Formatted: good, Ver: skipped}, true, false, preExactInconclusive},
	}
	for _, tc := range cases {
		tc.a.Expr, tc.a.Variable = expr, "x"
		d := acceptPreExactCandidate(tc.a)
		if d.Accepted != tc.accepted {
			t.Errorf("%s: accepted=%v, want %v (reason %q)", tc.name, d.Accepted, tc.accepted, d.Reason)
			continue
		}
		if d.Refuted != tc.refuter {
			t.Errorf("%s: refuter=%v, want %v (reason %q)", tc.name, d.Refuted, tc.refuter, d.Reason)
		}
		if d.Verdict != tc.verdict {
			t.Errorf("%s: verdict %v, want %v", tc.name, d.Verdict, tc.verdict)
		}
		if strings.Contains(d.Reason, "skipped:") {
			t.Errorf("%s: trace reason %q contains \"skipped:\"", tc.name, d.Reason)
		}
		if !tc.accepted {
			if d.Verification != nil {
				t.Errorf("%s: a declined candidate must carry no verification record", tc.name)
			}
			continue
		}
		v := d.Verification
		if v == nil || !v.Valid || v.IsSkipped() {
			t.Errorf("%s: the accepted record must be Valid and not skipped: %+v", tc.name, v)
			continue
		}
		if strings.Contains(v.Details, "skipped:") {
			t.Errorf("%s: Details %q contains \"skipped:\" (IsSkipped would read it as a skip)", tc.name, v.Details)
		}
		if strings.HasPrefix(strings.TrimSpace(v.Details), "refuted:") || strings.Contains(v.Details, "refuted:") {
			t.Errorf("%s: Details %q contains \"refuted:\"", tc.name, v.Details)
		}
		if tc.verdict == preExactVerified {
			if v != tc.a.Ver {
				t.Errorf("%s: a genuine verification must be kept unchanged", tc.name)
			}
			continue
		}
		wantPrefix := "theorem-certified (" + tc.a.Method + ")"
		if !soundPreExactTheorems[tc.a.Method] {
			wantPrefix = "legacy theorem text accepted pending review (Ferratica-4wco)"
		}
		for _, want := range []string{wantPrefix, "independent verification inconclusive"} {
			if !strings.Contains(v.Details, want) {
				t.Errorf("%s: Details %q does not contain %q", tc.name, v.Details, want)
			}
		}
	}
}

// --- the extended 256-bit evaluator ---------------------------------------------------------------

// The extended environment evaluates the functions cdEval has and rsEval lacks. Its values must
// agree with cdEval's. The NON-extended environment (every root-sum caller) must still decline the
// extended-only functions (cbrt, arccos, a general power). Since Ferratica-hcfu5 it
// evaluates sinh, cosh and tanh on the same exact kernel, so it must return the extended value bit
// for bit (plain: true): that is the deliberate verdict change of hcfu5, where a float64
// disagreement on a hyperbolic answer is adjudicated instead of left ambiguous.
func TestRsBigEnvExtended23vv(t *testing.T) {
	type fn struct {
		name, expr string
		plain      bool
	}
	cases := []fn{
		{"sinh", "sinh(x)", true}, {"cosh", "cosh(x)", true}, {"tanh", "tanh(x)", true},
		{"cbrt", "cbrt(x+2)", false}, {"acos", "arccos(x/9)", false},
		{"x^x", "x^x", false}, {"irrational exponent", "x^sqrt(2)", false}, {"variable exponent", "(x+1)^(x/3)", false},
		{"mixture", "cosh(x)*tanh(x)+cbrt(x)^2", false},
	}
	for _, tc := range cases {
		e, errs := parser.Parse(tc.expr)
		if len(errs) > 0 {
			t.Fatalf("%s: %v", tc.name, errs)
		}
		one, _ := parser.Parse("1")
		for _, x := range []complex128{complex(-1.7, 0.1), complex(0.35, -0.1), complex(2.3, 0.1), complex(1.1, 3.0)} {
			// diff = D(expr) - 1, so D(expr) = diff + 1 (the integrand must be nonzero for the relative form).
			diffExt, _, ok := rsBigDiffExtMemo(e, one, nil, "x", x, 0, 0, nil, false)
			if !ok {
				t.Errorf("%s at %v: the extended evaluator declined", tc.name, x)
				continue
			}
			d, _ := diffExt.c128()
			got := d + 1
			want, err := cdEval(e, "x", map[string]complex128{"x": x})
			if err != nil {
				t.Errorf("%s at %v: cdEval: %v", tc.name, x, err)
				continue
			}
			if rel := cmplx.Abs(got-want.d) / (cmplx.Abs(want.d) + 1e-300); rel > 1e-10 {
				t.Errorf("%s at %v: extended derivative %v, cdEval %v (relative difference %.3g)", tc.name, x, got, want.d, rel)
			}
			diffPlain, _, okPlain := rsBigDiff(e, one, nil, nil, nil, "x", x, 0, 0)
			switch {
			case tc.plain && !okPlain:
				t.Errorf("%s at %v: the NON-extended evaluator declined (exact since Ferratica-hcfu5)", tc.name, x)
			case tc.plain && mdz9kDist(diffPlain, diffExt) != 0:
				t.Errorf("%s at %v: the NON-extended value differs from the extended one", tc.name, x)
			case !tc.plain && okPlain:
				t.Errorf("%s at %v: the NON-extended evaluator must keep declining an extended-only function", tc.name, x)
			}
		}
	}
}

// --- the csc^2 builder defect found by the gate ---------------------------------------------------

// tryIntegrateLinearTimesCscSquared used the NUMERATOR of a polynomial cofactor with a constant
// denominator: (x/3+1)*csc(2*x)^2 integrated (3+x)*csc(2*x)^2, three times too large.
func TestLinearTimesCscSquared23vv_ConstantDenominator(t *testing.T) {
	cases := []string{
		"(x/3+1)*csc(2*x)^2",
		"(2*x/5+3/7)*csc(3*x+1)^2",
		"(x/7-2/3)*csc((5/2)*x+1)^2",
		"(x/7)*csc(x*(1/2))^2",
		"(-x/2+1/3)*csc(5*x)^2",
		"csc(x)^2*(x/4+3/5)",
		"(x/3)*csc(2*x)^2",
		"(1/3)*csc(2*x)^2",
		"(5/4)*csc(x)^2",
		"x*csc(x)^2",
		"(x+2)*csc(3*x)^2",
	}
	for _, expr := range cases {
		parsed, errs := parser.Parse(expr)
		if len(errs) > 0 {
			t.Fatalf("%q: %v", expr, errs)
		}
		got, ok := tryIntegrateLinearTimesCscSquared(parsed, "x")
		if !ok {
			t.Errorf("%q: the route declined", expr)
			continue
		}
		if good, why := pin23vvAnswerChecks(expr, got, "x"); !good {
			t.Errorf("%q: answer %q is wrong: %s", expr, got, why)
		}
	}
}

// --- end to end -----------------------------------------------------------------------------------

type pin23vv struct {
	name, expr string
	params     []string
	// route is the pre-exact method that shipped the wrong answer on the base tree; blockedBy is the
	// mechanism that must now decline it: "classification" (the route's own verification was a
	// refutation), "refuter" (the independent refuter found a counterexample) or "allowlist"
	// (inconclusive, and the method is not on the allowlist).
	route, blockedBy string
	// fixedAtSource: the route's builder was fixed, so the route now ships the CORRECT answer and no
	// decline is expected.
	fixedAtSource bool
	// shipped / checkAs: the final answer contains a function the off-axis evaluators lack (Ei) in a
	// form that cancels; the test then requires the shipped string to be exactly `shipped` and checks
	// the hand-simplified `checkAs` instead, so a change in the shipped string cannot pass silently.
	shipped, checkAs string
	// vetoed: a NON-pre-exact route (exact core, heuristic cascade) ships the same wrong answer
	// once the pre-exact route is declined; the final-answer refutation veto must withhold it
	// (refutation_veto.go), so the outcome is the Unsupported veto outcome, never a formula.
	vetoed bool
	// repaired: the candidate is refuted but the sign-carrier repair applies, so the final answer is
	// the repaired one (engine service-preexact-candidate, method sign-carrier-repair).
	repaired bool
	// downstream is non-empty when a route that is NOT a pre-exact acceptor still ships a wrong
	// answer for the integrand. The gate cannot decide that; the pin then asserts only that the
	// pre-exact stage no longer ships it, and the residual is reported, not hidden.
	downstream string
}

func TestPreExactAcceptancePins23vv_WrongAnswersAreBlocked(t *testing.T) {
	pins := []pin23vv{
		{name: "W1", expr: "(2*log(x)+2)/(2*log(x)+3)^2", route: "primitive-logarithm-rde", fixedAtSource: true},
		{name: "W2", expr: "(x/3+1)*csc(2*x)^2", route: "affine-polynomial-cosecant-squared-rde", fixedAtSource: true},
		{name: "W3", expr: "3/(x*log(x)*log(2*x))", route: "dependent-log-affine", blockedBy: "classification"},
		{name: "W4", expr: "3/cosh(x)", route: "hyperbolic-elementary-specials", blockedBy: "classification"},
		// W5: the route shipped 2*sqrt(2)*sin(x/2), wrong where cos(x/2) < 0. Fixed at the source: the
		// builder now carries eps = sqrt(base)/(sqrt(2)*h) = +-1 through the integrand's own radical
		// (half_angle_branch_23vv_test.go pins the family, and the old answer's refutation).
		{name: "W5", expr: "sqrt(1+cos(x))", route: "half-angle-half-integer-trig-power", fixedAtSource: true},
		{name: "W6", expr: "x*(((1-x^2)^2)^(1/4)+(1-x^2)^(1/2)+(1-x^2)^(3/2))", route: "affine-monomial-power-pullback", blockedBy: "refuter"},
		// W7: the candidate is refuted, but f^2 = D(G)^2 holds exactly, so the sign-carrier repair ships
		// (f/D(G))*G, checked off-axis below (sign_carrier_repair_23vv_test.go).
		{name: "W7", expr: "sin(x)/sqrt(cos(x)^3)", route: "rational-power-derivative", blockedBy: "refuter", repaired: true},
		{name: "W8", expr: "arcsin(x/a)^2/sqrt(a^2-x^2)", params: []string{"a"}, route: "inverse-function-power-rule", blockedBy: "refuter"},
		// W9, W10: fixed at the source by Ferratica-0y53q.1. The builder used to rewrite
		// log(x^2)/2 as log(x) (wrong for Re x < 0); it now writes log(x^2) = 2*log(x) + c with c a
		// locally constant symbol, so neither route sees the half-plane-only identity. W9 then has no
		// x^x candidate at all (its true antiderivative carries c/2*∫x^x dx where c != 0) and stays
		// Undecided; W10 now ships the correct log(x^2)*exp(x) (formerly with a +-2*Ei(x) pair).
		{name: "W9", expr: "x^x*(log(x^2)/2+1)", route: "variable-exponent-power-log-derivative", fixedAtSource: true},
		{name: "W10", expr: "exp(x)*(log(x^2)+2/x)", route: "hyperexponential-rde-product-rule", fixedAtSource: true,
			shipped: "log(x^2)*exp(x)", checkAs: "exp(x)*log(x^2)"},
		// W11: the route read tanh(x) as an x-free coefficient (the builder treats a call it has no
		// extension for as an opaque constant) and shipped tanh(x)*x*cosh(x) - tanh(x)*sinh(x). The
		// shared affine decomposition now refuses a coefficient that depends on x
		// (affineCoeffStringsFromExpr), so the route declines at its builder and the exact core answers.
		{name: "W11", expr: "x*tanh(x)*cosh(x)", route: "affine-polynomial-hyperbolic-rde", fixedAtSource: true},
		// W12: the route compared the poles 1/2 and 2/4 as texts and divided by their difference. It now tests them as
		// numbers and declines, and the exact core answers -1/(x-1/2) (Ferratica-k0sqv).
		{name: "W12", expr: "1/((x-1/2)*(x-2/4))", route: "rational-simple-linear-factors", fixedAtSource: true},
		{name: "W13", expr: "(x/2+3)*coth(1-x)^2",
			downstream: "no pre-exact route is involved: the exact core's rational-base-case ships ((1/4)*x^2+3*x)*coth(1-x)^2 (a separate builder defect)"},
	}
	for _, pin := range pins {
		pin := pin
		t.Run(pin.name, func(t *testing.T) {
			var outcome *IntegrationOutcome
			var err error
			decisions := observe23vv(func() { outcome, err = integrate23vv(pin.expr, pin.params) })

			if pin.route != "" && !pin.fixedAtSource {
				blocked := false
				for _, d := range decisions {
					if d.method != pin.route || d.d.Accepted {
						continue
					}
					switch pin.blockedBy {
					case "classification":
						blocked = blocked || (d.d.Verdict == preExactRefuted && !d.d.Refuted)
					case "refuter":
						blocked = blocked || d.d.Refuted
					case "allowlist":
						blocked = blocked || (d.d.Verdict == preExactInconclusive && !d.d.Refuted && !soundPreExactTheorems[pin.route])
					}
				}
				if !blocked {
					var seen []string
					for _, d := range decisions {
						seen = append(seen, fmt.Sprintf("%s accepted=%v verdict=%v refuter=%v", d.method, d.d.Accepted, d.d.Verdict, d.d.Refuted))
					}
					t.Errorf("route %s was not declined by %s; decisions: %v", pin.route, pin.blockedBy, seen)
				}
			}
			if err != nil || outcome == nil {
				t.Logf("%s: no outcome (err = %v): not a Success", pin.expr, err)
				return
			}
			shippedByPreExact := outcome.Certificate != nil && outcome.Certificate.Engine == "service-preexact-candidate"
			if pin.downstream != "" {
				if shippedByPreExact {
					t.Errorf("%s: a pre-exact route still ships %q: %s", pin.expr, outcome.Formatted, outcome.Certificate.Method)
				}
				t.Logf("RESIDUAL (not a pre-exact acceptor): %s: status %v, engine %s, answer %q", pin.downstream, outcome.Status, engineOf23vv(outcome), outcome.Formatted)
				return
			}
			if pin.repaired {
				if outcome.Status != IntegrationStatusSuccess || engineOf23vv(outcome) != "service-preexact-candidate/sign-carrier-repair" {
					t.Fatalf("%s: expected the sign-carrier repair, got status %v engine %s answer %q",
						pin.expr, outcome.Status, engineOf23vv(outcome), outcome.Formatted)
				}
				if v := outcome.Certificate.Verification; v == nil || !v.Valid || v.IsSkipped() ||
					!strings.HasPrefix(v.Details, "sign-carrier repaired: eps = f/D(G), eps^2 = 1 exactly (f^2 = D(G)^2)") {
					t.Errorf("%s: the repair record: %+v", pin.expr, outcome.Certificate.Verification)
				}
			}
			if pin.vetoed {
				// The exact core / heuristic cascade ships the same wrong answer with a branch-blind
				// "verified" record; the final-answer veto must have withheld it.
				if outcome.Status == IntegrationStatusSuccess || outcome.Certificate == nil ||
					outcome.Certificate.Engine != "refutation-veto" {
					t.Fatalf("%s: expected the refutation veto outcome, got status %v engine %s answer %q",
						pin.expr, outcome.Status, engineOf23vv(outcome), outcome.Formatted)
				}
				if outcome.Formatted != "Non-elementary integral" || publicIntegrationText(outcome) != UndecidedIntegralText {
					t.Errorf("%s: the vetoed outcome must print as Undecided, got Formatted %q public %q",
						pin.expr, outcome.Formatted, publicIntegrationText(outcome))
				}
				v := outcome.Certificate.Verification
				if v == nil || v.Valid || !strings.HasPrefix(v.Details, "refuted:") || !strings.Contains(v.Details, "256 bits") {
					t.Errorf("%s: the veto certificate must carry the witness, got %+v", pin.expr, v)
				}
				if outcome.Certificate.Verified {
					t.Errorf("%s: the veto outcome must not be Verified", pin.expr)
				}
				return
			}
			if outcome.Status != IntegrationStatusSuccess {
				return // not a Success: nothing is shipped as correct
			}
			answer := outcome.Formatted
			if pin.shipped != "" {
				if answer != pin.shipped {
					t.Fatalf("%s: the shipped answer changed from %q to %q; re-derive checkAs", pin.expr, pin.shipped, answer)
				}
				answer = pin.checkAs
			}
			if good, why := pin23vvAnswerChecks(pin.expr, answer, "x"); !good {
				t.Errorf("%s: shipped as Success by %s but does not check out off-axis: %q: %s", pin.expr, engineOf23vv(outcome), outcome.Formatted, why)
			}
		})
	}
}

func engineOf23vv(o *IntegrationOutcome) string {
	if o == nil || o.Certificate == nil {
		return "?"
	}
	return o.Certificate.Engine + "/" + o.Certificate.Method
}

// Correct answers on the same routes keep succeeding.
func TestPreExactAcceptancePins23vv_CorrectAnswersKeepSucceeding(t *testing.T) {
	cases := []struct{ name, expr string }{
		{"K1", "1/cosh(x)"},
		{"K2", "x*csc(x)^2"},
		{"K3", "1/(x*log(x)*log(2*x))"},
		{"K4", "tan(x)^(3/2)"},
		{"K5", "sqrt(tan(x))/(1+tan(x))"},
		{"K6", "sin(x)^5/cos(x)^(5/2)"},
		{"K7", "x^x*(log(x)+1)"},
		{"K8", "exp(x)*(log(x)+1/x)"},
		{"K9", "1/((x-1)*(x-2))"},
		{"K10", "arcsin(x)^2/sqrt(1-x^2)"},
		{"K11 salv", "x^12/(x^11+1)"},
		{"K12 d523", "sqrt(-sqrt(-1+sec(x))+sqrt(1+sec(x)))"},
	}
	for _, tc := range cases {
		tc := tc
		t.Run(tc.name, func(t *testing.T) {
			o, err := integrate23vv(tc.expr, nil)
			if err != nil || o == nil {
				t.Fatalf("%s: err %v", tc.expr, err)
			}
			if o.Status != IntegrationStatusSuccess {
				t.Fatalf("%s: status %v (engine %s), answer %q", tc.expr, o.Status, engineOf23vv(o), o.Formatted)
			}
			if good, why := pin23vvAnswerChecks(tc.expr, o.Formatted, "x"); !good {
				t.Fatalf("%s: answer %q does not check out off-axis: %s", tc.expr, o.Formatted, why)
			}
			if v := o.Certificate.Verification; o.Certificate.Verified && v != nil {
				if !v.Valid || v.IsSkipped() {
					t.Errorf("%s: Verified=true with a record that is not a clean verification: %+v", tc.expr, v)
				}
			}
		})
	}
}

// An accepted theorem-certified record is Valid, not Skipped, and says what it is, so a consumer
// that rejects skipped records (IntegrateStringWithVerification) still accepts an allowlisted route.
func TestPreExactAcceptance23vv_TheoremCertifiedRecordShape(t *testing.T) {
	o, err := integrate23vv("x^12/(x^11+1)", nil)
	if err != nil || o == nil || o.Certificate == nil {
		t.Fatalf("outcome %v err %v", o, err)
	}
	if o.Certificate.Method != "rational-root-sum-xn-plus-1" {
		t.Skipf("routed to %s on this tree", o.Certificate.Method)
	}
	v := o.Certificate.Verification
	if v == nil || !v.Valid || v.IsSkipped() {
		t.Fatalf("record %+v", v)
	}
	for _, want := range []string{"theorem-certified (rational-root-sum-xn-plus-1)", "independent verification inconclusive", "no counterexample"} {
		if !strings.Contains(v.Details, want) {
			t.Errorf("Details %q lacks %q", v.Details, want)
		}
	}
}

// With opts.Verify off the caller asked for no verification and none is claimed, but a refutation
// still declines (acceptVerifyOptionalPreExact: the five direct routes whose Success was hard-coded).
func TestAcceptVerifyOptionalPreExact23vv_VerifyOff(t *testing.T) {
	off := &IntegrateOptions{Verify: false}
	if ver, ok := acceptVerifyOptionalPreExact(off, "chain-rule", "t", "cbrt(x)", "3/4*x*cbrt(x)", "x", nil); !ok || ver != nil {
		t.Errorf("a correct answer with verification not requested must be accepted with no record, got ok=%v ver=%+v", ok, ver)
	}
	if _, ok := acceptVerifyOptionalPreExact(off, "chain-rule", "t", "cbrt(x)", "3/2*x*cbrt(x)", "x", nil); ok {
		t.Errorf("a refuted answer must be declined even when verification was not requested")
	}
	on := &IntegrateOptions{Verify: true}
	// Pending review is the DEFAULT (Ferratica-4wco): a route that is not allowlisted ships its
	// theorem text as a legacy record -- but only with theorem text, and never over a refutation.
	if ver, ok := acceptVerifyOptionalPreExact(on, "chain-rule", "t", "cbrt(x)", "3/4*x*cbrt(x)", "x", nil); !ok || ver == nil ||
		!strings.HasPrefix(ver.Details, "legacy theorem text accepted pending review (Ferratica-4wco)") {
		t.Errorf("with verification requested and none produced, an unreviewed route ships as legacy pending review, got ok=%v ver=%+v", ok, ver)
	}
	if _, ok := acceptVerifyOptionalPreExact(on, "chain-rule", "", "cbrt(x)", "3/4*x*cbrt(x)", "x", nil); ok {
		t.Errorf("an unreviewed route with NO theorem text and no verification must decline")
	}
	if _, ok := acceptVerifyOptionalPreExact(on, "chain-rule", "t", "cbrt(x)", "3/2*x*cbrt(x)", "x", nil); ok {
		t.Errorf("an unreviewed route must not ship a refuted answer")
	}
	if ver, ok := acceptVerifyOptionalPreExact(on, "monomial-log-integration-by-parts", "t", "cbrt(x)", "3/4*x*cbrt(x)", "x", nil); !ok || ver == nil || !ver.Valid || ver.IsSkipped() {
		t.Errorf("an allowlisted route with no check must ship a theorem-certified record, got ok=%v ver=%+v", ok, ver)
	}
}

func TestAcceptLastResortPreExact23vv(t *testing.T) {
	if ver, ok := acceptLastResortPreExact(nil, "linear-radicand-rationalization", "t", "cbrt(x)", "3/4*x*cbrt(x)", "x"); !ok || ver == nil ||
		!strings.HasPrefix(ver.Details, "legacy theorem text accepted pending review (Ferratica-4wco)") {
		t.Errorf("a last-resort route that is not allowlisted ships as legacy pending review, got ok=%v ver=%+v", ok, ver)
	}
	if _, ok := acceptLastResortPreExact(nil, "linear-radicand-rationalization", "", "cbrt(x)", "3/4*x*cbrt(x)", "x"); ok {
		t.Errorf("a last-resort route with no theorem text must decline")
	}
	if _, ok := acceptLastResortPreExact(nil, "linear-radicand-rationalization", "t", "cbrt(x)", "3/2*x*cbrt(x)", "x"); ok {
		t.Errorf("a last-resort route must not ship a refuted answer")
	}
	ver, ok := acceptLastResortPreExact(nil, "rational-root-sum-xn-plus-1", "t", "cbrt(x)", "3/4*x*cbrt(x)", "x")
	if !ok || ver == nil || !ver.Valid || ver.IsSkipped() || strings.Contains(ver.Details, "skipped:") {
		t.Errorf("an allowlisted route must ship a clean theorem-certified record, got ok=%v ver=%+v", ok, ver)
	}
	if _, ok := acceptLastResortPreExact(nil, "rational-root-sum-xn-plus-1", "t", "cbrt(x)", "3/2*x*cbrt(x)", "x"); ok {
		t.Errorf("the allowlist must never override a refutation")
	}
}

// The acceptance verdict is stated in the structured trace of an accepted candidate.
func TestPreExactAcceptance23vv_TraceStatesTheVerdict(t *testing.T) {
	o, err := IntegrateExpr("x^12/(x^11+1)", "x", &IntegrateOptions{
		AllowSplit: true, AllowHeuristics: true, Verify: true, CollectTrace: true, DisplayMode: AlgebraicLogDisplayExplicit,
	})
	if err != nil || o == nil {
		t.Fatalf("outcome %v err %v", o, err)
	}
	found := false
	for _, e := range o.Trace {
		if e.Title == "Acceptance" && strings.Contains(e.Description, "accepted") {
			found = true
		}
	}
	if !found {
		t.Errorf("no Acceptance trace step among %d entries", len(o.Trace))
	}
}

// A route that returns the "Non-elementary integral" sentinel through an elementary-success
// acceptor must not ship Status Success with it.
func TestAcceptPreExactCandidate23vv_NoAnswerSentinelIsNotACandidate(t *testing.T) {
	for _, f := range []string{"Non-elementary integral", UndecidedIntegralText, "", "   "} {
		d := acceptPreExactCandidate(preExactAcceptance{
			Method: "rational-root-sum-xn-plus-1", TheoremDetails: "t", Expr: "x", Formatted: f, Variable: "x",
			Ver: &VerificationResult{Valid: true, Details: "✓ verified"},
		})
		if d.Accepted {
			t.Errorf("%q must not be accepted as a candidate", f)
		}
	}
}

// An EXACT field certificate of the shipped string is a genuine verification: a route that runs no
// check of its own, and is not on the allowlist, ships when (and only when) the certificate holds.
func TestPreExactExactFieldCertificate23vv(t *testing.T) {
	const notAllowed = "chain-rule" // neither allowlisted nor pending review
	if soundPreExactTheorems[notAllowed] {
		t.Fatalf("test premise: %s must not be allowlisted", notAllowed)
	}
	good := []struct{ expr, answer string }{
		{"x^(1/4)", "(4/5)*x^(5/4)"},
		{"1/(x*sqrt(x+1))", "log((sqrt(x+1)-1)/(sqrt(x+1)+1))"},
		{"1/sqrt(1-x^2)", "arcsin(x)"},
		{"1/(1+sqrt(x))", "2*sqrt(x)-2*log(1+sqrt(x))"},
		{"sqrt(1-x^2)/(1+x^2)", "-arcsin(x)+sqrt(2)*arctan(sqrt(2)*x/sqrt(1-x^2))"},
		{"exp(x)/sqrt(1+exp(x))", "2*sqrt(1+exp(x))"}, // an affine exp carrier in the radicand (gate mode)
	}
	for _, tc := range good {
		d := acceptPreExactCandidate(preExactAcceptance{
			Method: notAllowed, TheoremDetails: "t", Expr: tc.expr, Formatted: tc.answer, Variable: "x",
		})
		if !d.Accepted {
			t.Errorf("%s -> %s: the exact certificate should accept it: %s", tc.expr, tc.answer, d.Reason)
			continue
		}
		v := d.Verification
		if v == nil || !v.Valid || v.IsSkipped() || strings.Contains(v.Details, "skipped:") || strings.HasPrefix(v.Details, "refuted:") ||
			!strings.Contains(v.Details, "verified exactly") {
			t.Errorf("%s: the record must be a clean exact-certificate record, got %+v", tc.expr, v)
		}
	}
	// A wrong answer is never certified (and is refuted by the refuter first).
	if d := acceptPreExactCandidate(preExactAcceptance{
		Method: notAllowed, TheoremDetails: "t", Expr: "1/(x*sqrt(x+1))", Formatted: "2*log((sqrt(x+1)-1)/(sqrt(x+1)+1))", Variable: "x",
	}); d.Accepted {
		t.Errorf("a wrong answer must not be accepted")
	}
	// A radical of an exp with a non-affine argument is outside the tower certificate's shape, and the
	// kernel-substitution certificate proves it (Ferratica-l006o).
	if cert, ok := preExactExactFieldCertificate("x*exp(x^2)/sqrt(1+exp(x^2))", "sqrt(1+exp(x^2))", "x"); ok {
		t.Errorf("exp(x^2) under a radical: outside the tower certificate's shape, got %+v", cert)
	}
	if d := acceptPreExactCandidate(preExactAcceptance{
		Method: notAllowed, TheoremDetails: "t", Expr: "x*exp(x^2)/sqrt(1+exp(x^2))", Formatted: "sqrt(1+exp(x^2))", Variable: "x",
	}); !d.Accepted || d.Verification == nil || !strings.Contains(d.Verification.Details, "kernel-substitution certificate") {
		t.Errorf("exp(x^2) under a radical: want the kernel-substitution certificate, got %+v", d.Verification)
	}
	// Out of the algebraic shape: not attempted, so a non-allowlisted route declines.
	for _, tc := range []struct{ expr, answer string }{
		{"1/(1+x^2)", "atan(x)+0*Si(x)"},                           // special function in the answer
		{"x^(1/4)+sqrt(x+1)", "(4/5)*x^(5/4)+(2/3)*(x+1)^(3/2)"},   // even index with a separate square root
		{"x^(1/3)+(x+1)^(1/3)", "(3/4)*x^(4/3)+(3/4)*(x+1)^(4/3)"}, // two odd radicals are not modelled
		{"1/(x^2+a*x+b)", "(1/(a^2-4*b))^0*0+atan(x)*0+x"},         // wrong, parametric
	} {
		// Outside the certificate's shape no exact certificate is issued (the default of CLAUDE.md
		// section 7 may still ship it as legacy pending review, which is not what this test is about).
		if cert, ok := preExactExactFieldCertificate(tc.expr, tc.answer, "x"); ok {
			t.Errorf("%s -> %s: outside the certificate's shape no exact certificate may be issued: %+v", tc.expr, tc.answer, cert)
		}
		if d := acceptPreExactCandidate(preExactAcceptance{
			Method: notAllowed, TheoremDetails: "t", Expr: tc.expr, Formatted: tc.answer, Variable: "x",
		}); d.Accepted && d.Verification != nil && strings.Contains(d.Verification.Details, "verified exactly") {
			t.Errorf("%s -> %s: outside the certificate's shape the record must not claim an exact certificate: %+v", tc.expr, tc.answer, d.Verification)
		}
	}
	// Ferratica-x6img: ONE odd-index radical whose radicand has a factor of multiplicity coprime to
	// the index is certified (Lang VI Thm 9.1: y^3 = x is irreducible; D((3/4)*x*y) = y).
	if cert, ok := preExactExactFieldCertificate("x^(1/3)", "(3/4)*x^(4/3)", "x"); !ok {
		t.Errorf("x^(1/3) -> (3/4)*x^(4/3): one odd radical must be certified exactly")
	} else if cert == nil || !strings.Contains(cert.Details, "verified exactly") {
		t.Errorf("x^(1/3): expected an exact-certificate record, got %+v", cert)
	}
	// Kummer-DEPENDENT radicals: zero in the builder would certify one region only, so no certificate.
	if cert, ok := preExactExactFieldCertificate("sqrt(x)*sqrt(x+1)+sqrt(x^2+x)", "x*sqrt(x^2+x)", "x"); ok {
		t.Errorf("Kummer-dependent radicals must not be certified: %+v", cert)
	}
	// Size cap: an over-size pair is not attempted.
	var sb strings.Builder
	sb.WriteString("sqrt(x)")
	for i := 0; i < preExactCertMaxNodes; i++ {
		sb.WriteString("+sqrt(x)")
	}
	if _, ok := preExactExactFieldCertificate(sb.String(), "x", "x"); ok {
		t.Errorf("an over-size pair must not be attempted")
	}
}

// The unicode spelling of pi is the constant (false refutation found by the 23vv diagnostic shard run):
// bound as a parameter it refuted the correct pi/2*x for arcsin(x)+arccos(x) and 0 for sin(6*pi).
func TestPreExactRefuterReadsUnicodePiAsTheConstant23vv(t *testing.T) {
	for _, tc := range []struct{ expr, answer string }{
		{"arcsin(x)+arccos(x)", "π/2*x"},
		{"arcsec(x)+arccsc(x)", "π/2*x"},
		{"sin(6*π)", "0"},
		{"π", "π*x"},
		{"cos(x)*π", "π*sin(x)"},
	} {
		if refuted, why := preExactIndependentRefutation(tc.expr, tc.answer, "x", nil); refuted {
			t.Errorf("%s <- %s is correct and must not be refuted: %s", tc.expr, tc.answer, why)
		}
	}
	for _, tc := range []struct{ expr, answer string }{
		{"arcsin(x)+arccos(x)", "π/3*x"},
		// arctan(x) + arccot(x) is −π/2 for x < 0 (arccot(x) = arctan(1/x)), Ferratica-hei75.
		{"arctan(x)+arccot(x)", "π/2*x"},
		{"π", "2*π*x"},
		{"cos(x)*π", "π*cos(x)"},
	} {
		if refuted, _ := preExactIndependentRefutation(tc.expr, tc.answer, "x", nil); !refuted {
			t.Errorf("%s <- %s is wrong and must still be refuted", tc.expr, tc.answer)
		}
	}
}
