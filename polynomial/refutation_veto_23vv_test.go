package polynomial

// Tests for the final-answer refutation veto (refutation_veto.go, Ferratica-23vv).

import (
	"math/cmplx"
	"strings"
	"sync"
	"testing"

	"ferratica/parser"
)

func TestRefutationRecord23vv(t *testing.T) {
	w := newIntegrationRouteWork()
	w.recordRefutation("sqrt(1+cos(x))", "sqrt(2)*(2*(sin((x)/2)))", "witness one")
	// Canonical display form: spelling and parentheses do not matter.
	if got, ok := w.refutationFor("sqrt(1 + cos(x))", "sqrt(2)*(2*(sin(x/2)))"); !ok || got != "witness one" {
		t.Errorf("a respelled but identical pair must match its record, got %q ok=%v", got, ok)
	}
	// A string is refuted FOR AN INTEGRAND.
	if _, ok := w.refutationFor("sqrt(1-cos(x))", "sqrt(2)*(2*(sin((x)/2)))"); ok {
		t.Errorf("the same formula for a different integrand must not match")
	}
	if _, ok := w.refutationFor("sqrt(1+cos(x))", "sin(x)"); ok {
		t.Errorf("a different answer must not match")
	}
	// Rendered root sums are not parseable: whitespace-insensitive match.
	w.recordRefutation("1/(x^2+1)", "Σ_{z: z^2+1 = 0} (1/z)*log(x - z)", "sigma witness")
	if got, ok := w.refutationFor("1/(x^2+1)", "Σ_{z:z^2+1=0} (1/z)*log(x - z)"); !ok || got != "sigma witness" {
		t.Errorf("root-sum spellings differing in whitespace must match, got %q ok=%v", got, ok)
	}
	// A nil context and an empty witness record nothing and never panic.
	var nilWork *integrationRouteWork
	nilWork.recordRefutation("x", "x", "w")
	if _, ok := nilWork.refutationFor("x", "x"); ok {
		t.Errorf("a nil context has no record")
	}
	w.recordRefutation("a", "b", "")
	if _, ok := w.refutationFor("a", "b"); ok {
		t.Errorf("an empty witness must not be recorded")
	}
	// Request-local: another request's context does not see this one.
	other := newIntegrationRouteWork()
	if _, ok := other.refutationFor("sqrt(1+cos(x))", "sqrt(2)*(2*(sin((x)/2)))"); ok {
		t.Errorf("the record must be per request, not package state")
	}
	// Concurrent use of one context is safe.
	var wg sync.WaitGroup
	for i := 0; i < 8; i++ {
		wg.Add(1)
		go func(i int) {
			defer wg.Done()
			w.recordRefutation("f", strings.Repeat("x+", i)+"1", "w")
			w.refutationFor("f", "x+1")
		}(i)
	}
	wg.Wait()
}

func TestVetoRefutedFinalOutcome23vv(t *testing.T) {
	mk := func(formatted string) *IntegrationOutcome {
		return &IntegrationOutcome{
			Expr: "x", Variable: "x", Status: IntegrationStatusSuccess, Semantics: IntegrationSemanticProvedElementary,
			Formatted: formatted, UsedHeuristics: true,
			Certificate: &IntegrationCertificate{Engine: "exact-core", Method: "rational-base-case", Verified: true,
				Verification: &VerificationResult{Valid: true, Details: "✓ verified: D(integral) = integrand"}},
		}
	}
	opts := &IntegrateOptions{}

	// A correct answer is returned unchanged (same pointer).
	good := mk("x^2/2")
	if got := vetoRefutedFinalOutcome("x", "x", opts, good); got != good {
		t.Fatalf("a correct answer must pass through untouched")
	}
	// A refuted one is withheld however it was "verified".
	got := vetoRefutedFinalOutcome("x", "x", opts, mk("x^2"))
	if got.Status == IntegrationStatusSuccess || got.Formatted != "Non-elementary integral" {
		t.Fatalf("a refuted answer must not ship: status %v formatted %q", got.Status, got.Formatted)
	}
	if got.Semantics != IntegrationSemanticUnsupported || publicIntegrationText(got) != UndecidedIntegralText {
		t.Errorf("the veto outcome is unsupported and prints as Undecided, never as a non-elementary claim: %v %q", got.Semantics, publicIntegrationText(got))
	}
	c := got.Certificate
	if c == nil || c.Verified || c.Engine != "refutation-veto" || c.Verification == nil || c.Verification.Valid ||
		!strings.HasPrefix(c.Verification.Details, "refuted:") || !strings.Contains(c.Reason, "exact-core/rational-base-case") {
		t.Errorf("the certificate must carry the witness and name the route whose answer was withheld: %+v", c)
	}
	if strings.Contains(c.Reason, "x^2") && strings.Contains(c.Reason, "formula") {
		t.Errorf("the refuted formula must not be shipped in the certificate: %q", c.Reason)
	}
	if len(got.Residuals) != 1 {
		t.Errorf("the vetoed outcome records the unanswered integrand as a residual: %+v", got.Residuals)
	}
	// Idempotent.
	if again := vetoRefutedFinalOutcome("x", "x", opts, got); again != got {
		t.Errorf("the veto must be idempotent")
	}
	// Sentinels and empty answers are left alone.
	for _, f := range []string{"", "Non-elementary integral", UndecidedIntegralText} {
		o := mk(f)
		if vetoRefutedFinalOutcome("x", "x", opts, o) != o {
			t.Errorf("%q must pass through", f)
		}
	}
	// A rendered root sum is examined too.
	sigma := mk("Σ_{z:z^2+1=0} (1/z)*log(x - z)")
	sigma.Expr = "1/(x^2+1)"
	if v := vetoRefutedFinalOutcome("1/(x^2+1)", "x", opts, sigma); v.Status == IntegrationStatusSuccess {
		t.Errorf("a wrong root sum must be withheld")
	}
	// An error-free nil outcome is a no-op.
	if vetoRefutedFinalOutcome("x", "x", opts, nil) != nil {
		t.Errorf("nil in, nil out")
	}
}

// A recorded refutation withholds the answer even when the final refuter cannot re-find the
// witness (here: a function the evaluators lack), and only for the integrand it was recorded for.
//
// The function is the Bessel function J: neither complex AD nor the 256-bit evaluator reads it, so the refuter alone
// never refutes such an answer. It used to be Si, then li, then FresnelS, then lnGamma, until f3afbf6bd, the vw8l4
// follow-up and Ferratica-2j83o taught the 256-bit evaluator each of them: from then on the refuter confirmed on
// its own that the wrong-integrand probe below is wrong, so the probe no longer isolated the record.
func TestVetoUsesTheRequestRefutationRecord23vv(t *testing.T) {
	const integrand, answer = "-besselj(1, x)", "besselj(0, x)+1"
	opts := &IntegrateOptions{}
	opts.routeWorkContext().recordRefutation(integrand, answer, "rejected by real-axis numeric finite difference")
	mk := func(expr, ans string) *IntegrationOutcome {
		return &IntegrationOutcome{Expr: expr, Variable: "x", Status: IntegrationStatusSuccess, Formatted: ans,
			Certificate: &IntegrationCertificate{Engine: "service-heuristic", Method: "m"}}
	}
	if got := vetoRefutedFinalOutcome(integrand, "x", opts, mk(integrand, answer)); got.Status == IntegrationStatusSuccess {
		t.Errorf("the recorded pair must be withheld although the refuter cannot read besselj")
	} else if !strings.Contains(got.Certificate.Reason, "earlier acceptance gate recorded") {
		t.Errorf("the reason should say the record triggered it: %q", got.Certificate.Reason)
	}
	// The same formula for another integrand is not this record's business.
	const other = "besselj(1, x)"
	if got := vetoRefutedFinalOutcome(other, "x", opts, mk(other, answer)); got.Status != IntegrationStatusSuccess {
		t.Errorf("a record is per (integrand, answer)")
	}
	// A fresh request has no record.
	fresh := &IntegrateOptions{}
	if got := vetoRefutedFinalOutcome(integrand, "x", fresh, mk(integrand, answer)); got.Status != IntegrationStatusSuccess {
		t.Errorf("a fresh request must not see another request's refutations")
	}
}

// With no record at all, the refuter withholds a wrong Si/Ci answer by itself: since f3afbf6bd the
// 256-bit evaluator confirms a float64 Si/Ci witness (Si' = sin(z)/z, Ci' = cos(z)/z, NIST 6.2.9,
// 6.2.11). The right answers pass.
func TestVetoRefutesWrongSiCiWithoutARecord(t *testing.T) {
	mk := func(expr, ans string) *IntegrationOutcome {
		return &IntegrationOutcome{Expr: expr, Variable: "x", Status: IntegrationStatusSuccess, Formatted: ans,
			Certificate: &IntegrationCertificate{Engine: "service-heuristic", Method: "m"}}
	}
	for _, row := range []struct {
		expr, wrong, right string
	}{
		{"sin(2*x)/x", "Si(x)+1", "Si(2*x)"},
		{"cos(2*x)/x", "Ci(x)", "Ci(2*x)"},
		{"sin(x+1)/(x+1)", "Si(x)", "Si(x+1)"},
		{"Si(x+1)", "(x+1)*Si(x+1)", "(x+1)*Si(x+1)+cos(x+1)"},
	} {
		fresh := &IntegrateOptions{}
		if got := vetoRefutedFinalOutcome(row.expr, "x", fresh, mk(row.expr, row.wrong)); got.Status == IntegrationStatusSuccess {
			t.Errorf("%s: the wrong answer %q must be withheld", row.expr, row.wrong)
		}
		if got := vetoRefutedFinalOutcome(row.expr, "x", fresh, mk(row.expr, row.right)); got.Status != IntegrationStatusSuccess {
			t.Errorf("%s: the right answer %q was withheld: %s", row.expr, row.right, got.Certificate.Reason)
		}
	}
}

// The acceptance gates record their refutations on the request's context, so that the veto sees
// them: this is the path from W5's pre-exact refutation to the final answer.
func TestAcceptanceGateRecordsRefutation23vv(t *testing.T) {
	w := newIntegrationRouteWork()
	d := acceptPreExactCandidate(preExactAcceptance{
		Work: w, Method: "chain-rule", TheoremDetails: "t", Expr: "x", Formatted: "x^2", Variable: "x",
	})
	if d.Accepted || !d.Refuted {
		t.Fatalf("x^2 is not an antiderivative of x: %+v", d)
	}
	if witness, ok := w.refutationFor("x", "x^2"); !ok || !strings.Contains(witness, "256 bits") {
		t.Errorf("the refutation must be recorded with its witness, got %q ok=%v", witness, ok)
	}
	// A route's own decisive rejection is recorded too.
	w2 := newIntegrationRouteWork()
	acceptPreExactCandidate(preExactAcceptance{
		Work: w2, Method: "chain-rule", TheoremDetails: "t", Expr: "Si(x)", Formatted: "Ci(x)", Variable: "x",
		Ver: &VerificationResult{Details: "rejected by real-axis numeric finite difference: D(integral) does not match the integrand"},
	})
	if _, ok := w2.refutationFor("Si(x)", "Ci(x)"); !ok {
		t.Errorf("a classification refutation must be recorded")
	}
	// An accepted candidate records nothing.
	w3 := newIntegrationRouteWork()
	acceptPreExactCandidate(preExactAcceptance{Work: w3, Method: "rational-root-sum-xn-plus-1", TheoremDetails: "t", Expr: "x", Formatted: "x^2/2", Variable: "x"})
	if _, ok := w3.refutationFor("x", "x^2/2"); ok {
		t.Errorf("an accepted candidate must not be recorded as refuted")
	}
}

// End to end through the public string entry point: the three pins that a non-pre-exact route used
// to ship after the pre-exact stage declined them.
func TestIntegrateStringVetoesRefutedAnswers23vv(t *testing.T) {
	var seen []string
	restore := setFinalVetoObserver(func(expr, formatted, witness string, o *IntegrationOutcome) {
		seen = append(seen, expr)
	})
	defer restore()
	// sqrt(1+cos(x)) was the first pin here: the half-angle route shipped 2*sqrt(2)*sin(x/2), wrong for
	// cos(x/2) < 0, and the veto withheld it. The route now carries the branch factor
	// eps = sqrt(base)/(sqrt(2)*h) = +-1 through the integrand's own radical (half_angle_branch_23vv_test.go),
	// answers correctly, and so is a control below instead of a veto pin.
	// sin(x)/sqrt(cos(x)^3) was the second pin: its candidate is refuted, but f^2 = D(G)^2 holds exactly,
	// so the sign-carrier repair (sign_carrier_repair.go) now ships (f/D(G))*G instead of the veto
	// (sign_carrier_repair_23vv_test.go). asin(log(x)) replaced it, with the refuted candidate
	// x*arcsin(log(x)) - arcsin(log(x)); the core no longer builds that candidate
	// (Ferratica-fpqoh) and now proves the integral non-elementary (Ferratica-zm7jq).
	for _, expr := range []string{"x^x*(log(x^2)/2+1)", "a*x^x*(log(x^2)/2+1)"} {
		got, err := IntegrateString(expr, "x")
		if err != nil {
			t.Fatalf("%s: %v", expr, err)
		}
		if got != UndecidedIntegralText {
			t.Errorf("%s: IntegrateString returned %q; a vetoed answer is a decline, so it must print the undecided text", expr, got)
		}
		o, _ := IntegrateExpr(expr, "x", nil)
		if o.Status == IntegrationStatusSuccess || publicIntegrationText(o) != UndecidedIntegralText {
			t.Errorf("%s: the public text must be Undecided, got status %v %q", expr, o.Status, publicIntegrationText(o))
		}
	}
	// No row of this corpus reaches the final veto any more: the only one that did was
	// asin(log(x)), whose refuted candidate is no longer built (x^x*(log(x^2)/2+1) never fired it,
	// checked on 30c69174a). The veto itself stays covered by the unit tests above; here it must
	// not fire for a row that has no candidate.
	if len(seen) != 0 {
		t.Errorf("no candidate is built for these rows, yet the final veto fired: %v", seen)
	}
	// The former pin now ships a correct, branch-carrying answer.
	if got, err := IntegrateString("sqrt(1+cos(x))", "x"); err != nil || IsNoElementaryAnswerOutput(got) {
		t.Errorf("sqrt(1+cos(x)) must now be answered, got %q (%v)", got, err)
	} else if good, why := pin23vvAnswerChecks("sqrt(1+cos(x))", got, "x"); !good {
		t.Errorf("sqrt(1+cos(x)) answer %q does not check out: %s", got, why)
	}
	// And a correct answer on the same routes is not touched.
	if got, err := IntegrateString("sqrt(1-cos(x))", "x"); err != nil || IsNoElementaryAnswerOutput(got) {
		t.Logf("sqrt(1-cos(x)) -> %q (%v): informational", got, err)
	}
	if got, err := IntegrateString("x^x*(log(x)+1)", "x"); err != nil || got != "x^x" {
		t.Errorf("x^x*(log(x)+1) must still integrate to x^x, got %q (%v)", got, err)
	}
}

// A declared parameter named e (RUBI's parameter) is still Euler's number to every evaluator and
// to the builder. Binding it to an arbitrary value made the exp-spelled answer for e^(2*x)/(A+B*e^(4*x))
// look refuted (found by the final-answer veto on exponential-carrier-quadratic-denominator).
func TestRefuterDoesNotBindEulersNumber23vv(t *testing.T) {
	const expr = "e^(2*x)/(A+e^(4*x)*B)"
	const answer = "1/(2*sqrt(A)*sqrt(B))*arctan((exp(2*x)*sqrt(B))/sqrt(A))"
	if refuted, d := preExactIndependentRefutation(expr, answer, "x", []string{"A", "B", "e"}); refuted {
		t.Fatalf("e is Euler's number: the answer is right, got a refutation: %s", d)
	}
	if refuted, d := preExactIndependentRefutation(expr, answer, "x", nil); refuted {
		t.Fatalf("without the declared list: %s", d)
	}
	// And a genuinely wrong answer for the same integrand is still refuted with e declared.
	if refuted, _ := preExactIndependentRefutation(expr, "1/(sqrt(A)*sqrt(B))*arctan((exp(2*x)*sqrt(B))/sqrt(A))", "x", []string{"A", "B", "e"}); !refuted {
		t.Fatalf("a wrong coefficient must still be refuted")
	}
}

// Item 3 of the final 23vv round: the exact core's 52,333-character answer for
// sqrt(cos(x)^3*sin(x))/(1+sqrt(tan(x))) (method exact-trig-carrier-algebraic-substitution, core bug
// Ferratica-6iej7) is wrong on the real axis and used to ship as a verified Success. Two
// independent causes kept the veto from seeing it:
//  1. the per-candidate cap of 6000 nodes per side (the answer is ~12900 nodes), now answered by the
//     veto's own cap preExactVetoLimits (60000 nodes, at most 6 flagged samples re-examined at 256 bits);
//  2. the evaluator's absolute 1e-13 guard on sqrt/log arguments: the answer contains the exact constant
//     sqrt(-1/118747255799808) (|.| = 8.4e-15), which made cdEval report "sqrt at zero" at EVERY sample,
//     so no sample was ever compared. In refuter mode a CONSTANT argument (derivative exactly 0) is now
//     evaluated (cdTinyConstantArgument).
//
// The test does not pin the withheld status as the goal: the goal is that no refuted answer ships. If
// 6iej7 is fixed and the core answers correctly, the Success branch applies and is checked instead.
func TestVetoWithholdsHugeRefutedExactCoreAnswer23vv(t *testing.T) {
	const expr = "sqrt(cos(x)^3*sin(x))/(1+sqrt(tan(x)))"
	vetoed := 0
	restore := setFinalVetoObserver(func(e, formatted, witness string, o *IntegrationOutcome) { vetoed++ })
	defer restore()
	o, err := IntegrateExpr(expr, "x", nil)
	if err != nil {
		t.Fatalf("%v", err)
	}
	if o.Status == IntegrationStatusSuccess {
		// A Success must survive the same refuter that withholds the 52k answer.
		if refuted, d := preExactIndependentRefutationLimits(expr, o.Formatted, "x", nil, preExactVetoLimits); refuted {
			t.Fatalf("a refuted answer shipped as Success (%d chars): %s", len(o.Formatted), d)
		}
		return
	}
	if vetoed == 0 {
		t.Logf("not a veto: the pipeline declined the integrand itself (status %v)", o.Status)
	}
}

// The refuter-mode evaluator reads a tiny exact constant under sqrt/log; the default evaluator keeps its
// guard (a zero of u(x) still blows up D(u)/(2 sqrt(u))).
func TestRefuterEvaluatesTinyExactConstants23vv(t *testing.T) {
	a, errs := parser.Parse("sqrt((-1)/118747255799808) + log(1/118747255799808)")
	if len(errs) > 0 {
		t.Fatalf("parse: %v", errs)
	}
	if _, err := cdEval(a, "x", map[string]complex128{"x": 1}); err == nil {
		t.Errorf("the default evaluator must keep its absolute guard")
	}
	v, err := cdEval(a, "x", preExactEvalEnv("x", nil, 1))
	if err != nil {
		t.Fatalf("refuter mode must evaluate a tiny exact constant: %v", err)
	}
	if want := cmplx.Sqrt(complex(-1/118747255799808.0, 0)) + cmplx.Log(complex(1/118747255799808.0, 0)); cmplx.Abs(v.v-want) > 1e-12 || v.d != 0 {
		t.Errorf("got %v want %v", v, want)
	}
	// A variable argument that reaches zero is still undefined in refuter mode.
	b, _ := parser.Parse("sqrt(x)")
	if _, err := cdEval(b, "x", preExactEvalEnv("x", nil, 0)); err == nil {
		t.Errorf("sqrt of a variable zero must stay undefined")
	}
}
