package polynomial

// Ferratica-6mvdk: three-valued labelling of pre-exact answers.
//
// Step (4b) of acceptPreExactCandidate (the CLAUDE.md section 7 override Ferratica-4wco) ships
// an UNREVIEWED route's legacy theorem text when every check was inconclusive. The record it builds
// is Valid (so every caller that accepts a Valid record keeps shipping the answer), but nothing was
// checked: the outcome must say Verified=false and Semantics elementary_pending_review, not
// Verified=true / proved_elementary. These tests pin that split, that verified answers and the
// REVIEWED (allowlisted) step-(4a) answers keep Verified=true, that the printed text is unchanged,
// and that routes built on a pending-review sub-result still accept it and propagate the label.

import (
	"strings"
	"testing"

	"ferratica/parser"
)

const (
	// pending6mvdkMethod is a route that is neither allowlisted nor on the pending list: step (4b)
	// by default (preexact_acceptance_23vv_test.go uses the same one).
	pending6mvdkMethod = "chain-rule"
	// reviewed6mvdkMethod is allowlisted: an inconclusive candidate ships as a theorem certificate.
	reviewed6mvdkMethod = "monomial-log-integration-by-parts"
	pendingPrefix6mvdk  = "legacy theorem text accepted pending review (Ferratica-4wco)"
)

// cbrt(x) integrates to 3/4*x*cbrt(x); no check is run, so the verdict is inconclusive and the
// independent refuter finds no counterexample: the answer is decided by the allowlist / default only.
func gate6mvdk(method string) preExactDecision {
	return acceptPreExactCandidate(preExactAcceptance{
		Method:         method,
		TheoremDetails: "the power rule applied to x^(1/3)",
		Expr:           "cbrt(x)",
		Formatted:      "3/4*x*cbrt(x)",
		Variable:       "x",
	})
}

func TestCertifies6mvdk(t *testing.T) {
	cases := []struct {
		name string
		v    *VerificationResult
		want bool
	}{
		{"nil", nil, false},
		{"genuine", &VerificationResult{Valid: true, Details: "✓ verified: D(integral) = integrand"}, true},
		{"invalid", &VerificationResult{Valid: false, Details: "refuted: witness"}, false},
		{"skipped flag", &VerificationResult{Valid: true, Skipped: true, Details: "skipped: no check"}, false},
		// Ferratica-m3xp8: a skip is the typed verdict, built by newSkipped (Valid=true plus
		// Skipped=true). The Details text "skipped:" alone is no longer read as one.
		{"skipped constructor", newSkipped("skipped: advisory"), false},
		{"route recomputation", newRouteRecomputation("recomputed"), false},
		{"verified constructor", newVerified("✓ verified"), true},
		{"pending review", &VerificationResult{Valid: true, PendingReview: true, Details: "legacy theorem text"}, false},
		{"pending review, even with a clean-looking record", &VerificationResult{Valid: true, PendingReview: true, Details: "✓ verified"}, false},
	}
	for _, tc := range cases {
		if got := tc.v.Certifies(); got != tc.want {
			t.Errorf("%s: Certifies() = %v, want %v", tc.name, got, tc.want)
		}
	}
}

// Step (4b) builds a pending-review record; step (4a) and a genuine verification do not.
func TestGateRecordsArePendingOnlyAtStep4b6mvdk(t *testing.T) {
	d := gate6mvdk(pending6mvdkMethod)
	if !d.Accepted || d.Verification == nil {
		t.Fatalf("an unreviewed route with theorem text and no refutation must ship: %+v", d)
	}
	v := d.Verification
	if !v.PendingReview {
		t.Errorf("step (4b) record must be PendingReview: %+v", v)
	}
	if !v.Valid || v.IsSkipped() {
		t.Errorf("coverage: the pending record must stay Valid and not skipped, so every Valid-accepting caller still ships it: %+v", v)
	}
	if v.Certifies() {
		t.Errorf("a pending-review record must not Certify: %+v", v)
	}
	if !strings.HasPrefix(v.Details, pendingPrefix6mvdk) {
		t.Errorf("Details prefix changed: %q", v.Details)
	}

	// (4a): the reviewed allowlist is NOT pending review.
	d = gate6mvdk(reviewed6mvdkMethod)
	if !d.Accepted || d.Verification == nil {
		t.Fatalf("an allowlisted route must ship: %+v", d)
	}
	if d.Verification.PendingReview || !d.Verification.Certifies() {
		t.Errorf("step (4a) is reviewed, not pending review, and keeps Certifies: %+v", d.Verification)
	}
	if !strings.HasPrefix(d.Verification.Details, "theorem-certified ("+reviewed6mvdkMethod+")") {
		t.Errorf("step (4a) record changed: %q", d.Verification.Details)
	}

	// (3): the route's own genuine verification is kept exactly as it is, whatever the route.
	own := &VerificationResult{Valid: true, Details: "✓ verified: D(integral) = integrand"}
	d = acceptPreExactCandidate(preExactAcceptance{
		Method: pending6mvdkMethod, TheoremDetails: "t", Expr: "cbrt(x)", Formatted: "3/4*x*cbrt(x)", Variable: "x", Ver: own,
	})
	if !d.Accepted || d.Verification != own || own.PendingReview || !own.Certifies() {
		t.Errorf("a genuine verification must be kept unchanged and certify: %+v", d)
	}

	// A refutation never ships, pending or not (the label split does not touch the refuter).
	d = acceptPreExactCandidate(preExactAcceptance{
		Method: pending6mvdkMethod, TheoremDetails: "t", Expr: "cbrt(x)", Formatted: "3/2*x*cbrt(x)", Variable: "x",
	})
	if d.Accepted {
		t.Errorf("a refuted candidate must decline: %+v", d)
	}
}

// newServicePreExactTheoremSuccess used to hard-code Verified: true.
func TestServicePreExactTheoremSuccessLabels6mvdk(t *testing.T) {
	build := func(method string) *IntegrationOutcome {
		return newServicePreExactTheoremSuccess(&IntegrateOptions{}, "cbrt(x)", "x", "3/4*x*cbrt(x)", method, "reason", "the power rule applied to x^(1/3)")
	}

	pending := build(pending6mvdkMethod)
	if pending == nil || pending.Certificate == nil || pending.Certificate.Verification == nil {
		t.Fatalf("an unreviewed route must still ship: %+v", pending)
	}
	if pending.Status != IntegrationStatusSuccess {
		t.Errorf("coverage: Status = %v, want success", pending.Status)
	}
	if pending.Certificate.Verified {
		t.Errorf("a pending-review answer must not be Verified: %+v", pending.Certificate)
	}
	if pending.Semantics != IntegrationSemanticElementaryPendingReview {
		t.Errorf("Semantics = %v, want elementary_pending_review", pending.Semantics)
	}
	if v := pending.Certificate.Verification; !v.PendingReview || !v.Valid || v.IsSkipped() {
		t.Errorf("record: %+v", v)
	}
	if got, want := string(IntegrationSemanticElementaryPendingReview), "elementary_pending_review"; got != want {
		t.Errorf("the semantic's spelling is part of the API: %q, want %q", got, want)
	}
	if pending.Formatted != "3/4*x*cbrt(x)" {
		t.Errorf("the shipped text must not change: %q", pending.Formatted)
	}

	reviewed := build(reviewed6mvdkMethod)
	if reviewed == nil || reviewed.Certificate == nil {
		t.Fatalf("an allowlisted route must ship: %+v", reviewed)
	}
	if !reviewed.Certificate.Verified || reviewed.Semantics != IntegrationSemanticProvedElementary {
		t.Errorf("a reviewed (allowlisted) theorem certificate keeps Verified=true / proved_elementary: verified=%v semantics=%v",
			reviewed.Certificate.Verified, reviewed.Semantics)
	}
	if reviewed.Certificate.Verification.PendingReview {
		t.Errorf("an allowlisted record is not pending review: %+v", reviewed.Certificate.Verification)
	}

	// A refuted candidate declines, as before.
	if refuted := newServicePreExactTheoremSuccess(&IntegrateOptions{}, "cbrt(x)", "x", "3/2*x*cbrt(x)", pending6mvdkMethod, "reason", "t"); refuted != nil {
		t.Errorf("a refuted candidate must decline: %+v", refuted)
	}
}

// classifyIntegrationOutcomeSemantics reads the RECORD, never a stale Semantics: the radical transport
// swaps in an exact certificate and re-derives the label, which must retire the pending label.
func TestClassifySemanticsFollowsTheRecord6mvdk(t *testing.T) {
	mk := func(formatted string, v *VerificationResult) *IntegrationOutcome {
		return &IntegrationOutcome{
			Formatted:   formatted,
			Status:      IntegrationStatusSuccess,
			Certificate: &IntegrationCertificate{Verified: v.Certifies(), Verification: v},
		}
	}
	pendingRec := &VerificationResult{Valid: true, PendingReview: true, Details: "legacy"}
	genuineRec := &VerificationResult{Valid: true, Details: "✓ verified"}

	if got := classifyIntegrationOutcomeSemantics(mk("x*exp(x)", pendingRec)); got != IntegrationSemanticElementaryPendingReview {
		t.Errorf("pending record on a Success outcome: Semantics = %v", got)
	}
	if got := classifyIntegrationOutcomeSemantics(mk("x*exp(x)", genuineRec)); got != IntegrationSemanticProvedElementary {
		t.Errorf("genuine record: Semantics = %v", got)
	}
	// A pending answer is not a CERTIFIED special function either.
	if got := classifyIntegrationOutcomeSemantics(mk("erf(x)", pendingRec)); got != IntegrationSemanticElementaryPendingReview {
		t.Errorf("pending record with a named special function: Semantics = %v", got)
	}
	if got := classifyIntegrationOutcomeSemantics(mk("erf(x)", genuineRec)); got != IntegrationSemanticCertifiedSpecialFunction {
		t.Errorf("genuine record with a named special function: Semantics = %v", got)
	}
	// A stale pending label does not survive a replaced record.
	o := mk("x*exp(x)", genuineRec)
	o.Semantics = IntegrationSemanticElementaryPendingReview
	if got := classifyIntegrationOutcomeSemantics(o); got != IntegrationSemanticProvedElementary {
		t.Errorf("a stale Semantics must not keep a certified record pending: %v", got)
	}
	// Only a Success is labelled: an Unsupported outcome keeps its own semantics.
	u := mk("x*exp(x)", pendingRec)
	u.Status = IntegrationStatusUnsupported
	if got := classifyIntegrationOutcomeSemantics(u); got != IntegrationSemanticUnsupported {
		t.Errorf("an unsupported outcome stays unsupported: %v", got)
	}
}

func TestPendingReviewHelpers6mvdk(t *testing.T) {
	pendingRec := &VerificationResult{Valid: true, PendingReview: true, Details: "legacy"}
	withRecord := &IntegrationOutcome{Certificate: &IntegrationCertificate{Verification: pendingRec}}
	withLabel := &IntegrationOutcome{Semantics: IntegrationSemanticElementaryPendingReview, Certificate: &IntegrationCertificate{}}
	verified := &IntegrationOutcome{Semantics: IntegrationSemanticProvedElementary, Certificate: &IntegrationCertificate{Verified: true, Verification: &VerificationResult{Valid: true, Details: "ok"}}}
	unverified := &IntegrationOutcome{Certificate: &IntegrationCertificate{Verification: &VerificationResult{Valid: true, Skipped: true, Details: "skipped: x"}}}

	for name, tc := range map[string]struct {
		o              *IntegrationOutcome
		pending, taken bool
	}{
		"record":     {withRecord, true, true},
		"label only": {withLabel, true, true},
		"verified":   {verified, false, true},
		"unverified": {unverified, false, false},
		"nil":        {nil, false, false},
		"no cert":    {&IntegrationOutcome{}, false, false},
	} {
		if got := outcomeIsPendingReview(tc.o); got != tc.pending {
			t.Errorf("%s: outcomeIsPendingReview = %v, want %v", name, got, tc.pending)
		}
		if got := outcomeVerifiedOrPendingReview(tc.o); got != tc.taken {
			t.Errorf("%s: outcomeVerifiedOrPendingReview = %v, want %v (the acceptance a bare Certificate.Verified read used to give)", name, got, tc.taken)
		}
	}
	if !anyOutcomePendingReview(verified, withRecord) || anyOutcomePendingReview(verified, unverified, nil) {
		t.Errorf("anyOutcomePendingReview")
	}
	if successSemantics(pendingRec) != IntegrationSemanticElementaryPendingReview ||
		successSemantics(&VerificationResult{Valid: true}) != IntegrationSemanticProvedElementary ||
		successSemantics(nil) != IntegrationSemanticProvedElementary {
		t.Errorf("successSemantics")
	}
	if pendingSemantics(true) != IntegrationSemanticElementaryPendingReview || pendingSemantics(false) != IntegrationSemanticProvedElementary {
		t.Errorf("pendingSemantics")
	}
	rec := pendingReviewRecord("details")
	if !rec.Valid || !rec.PendingReview || rec.IsSkipped() || rec.Certifies() {
		t.Errorf("pendingReviewRecord: %+v", rec)
	}
	// Combining outcomes in the function-algebra routes: pending ranks below every certified label.
	if !(semanticElementaryRank(IntegrationSemanticProvedElementary) < semanticElementaryRank(IntegrationSemanticCertifiedSpecialFunction) &&
		semanticElementaryRank(IntegrationSemanticCertifiedSpecialFunction) < semanticElementaryRank(IntegrationSemanticCertifiedAbelianIntegral) &&
		semanticElementaryRank(IntegrationSemanticCertifiedAbelianIntegral) < semanticElementaryRank(IntegrationSemanticElementaryPendingReview) &&
		semanticElementaryRank(IntegrationSemanticElementaryPendingReview) < semanticElementaryRank(IntegrationSemanticUnsupported)) {
		t.Errorf("semanticElementaryRank order")
	}
}

// The trace of an accepted pending-review candidate must not say a check Passed.
func TestVerificationTraceDoesNotSayPassedForPendingReview6mvdk(t *testing.T) {
	tracer := NewStructuredTracer("x")
	appendServiceVerificationTrace(tracer, &VerificationResult{Valid: true, PendingReview: true, Details: "legacy theorem text accepted pending review"})
	var titles []string
	for _, e := range tracer.Entries() {
		titles = append(titles, e.Title)
		if e.Title == "Passed" {
			t.Fatalf("a pending-review record was traced as Passed: %+v", e)
		}
	}
	if !strings.Contains(strings.Join(titles, ","), "Pending review") {
		t.Errorf("trace titles %v lack the Pending review step", titles)
	}
	tracer = NewStructuredTracer("x")
	appendServiceVerificationTrace(tracer, &VerificationResult{Valid: true, Details: "✓ verified"})
	passed := false
	for _, e := range tracer.Entries() {
		passed = passed || e.Title == "Passed"
	}
	if !passed {
		t.Errorf("a genuine record is still traced as Passed")
	}
}

// --- end to end -----------------------------------------------------------------------------------

func integrate6mvdk(t *testing.T, expr string, params []string) *IntegrationOutcome {
	t.Helper()
	o, err := IntegrateExpr(expr, "x", &IntegrateOptions{
		Params: params, AllowSplit: true, AllowHeuristics: true, Verify: true, DisplayMode: AlgebraicLogDisplayExplicit,
	})
	if err != nil || o == nil || o.Certificate == nil {
		t.Fatalf("%s: outcome %v err %v", expr, o, err)
	}
	return o
}

// This Chebyshev answer uses a fourth root together with sqrt(2).
// Their joint field is outside the single-radical certificate.
const pendingExample6mvdk = "1/(1+4*x^4)^(1/4)"

// The string APIs print the same answer in their own display format (Ferratica-x6img).
const pendingExampleStringAnswer6mvdk = "(1/4)/sqrt(2)*log((-sqrt(2) + ((-1)*(1 + 4*x^4)^(1/4))/x)/(-sqrt(2) + (1 + 4*x^4)^(1/4)/x)) + (-1/2)/sqrt(2)*arctan(((1 + 4*x^4)^(1/4)/x)/sqrt(2))"
const pendingExampleAnswer6mvdk = "(1/4)/sqrt(2)*log((-sqrt(2) + 1/4*(-4)*(1 + 4*x^4)^(1/4)/x^1)/(-sqrt(2) + 1/4*4*(1 + 4*x^4)^(1/4)/x^1)) + ((-1)/2)/sqrt(2)*arctan(((1 + 4*x^4)^(1/4)/x^1)/sqrt(2))"

func TestPendingReviewAnswerIsLabelledPending6mvdk(t *testing.T) {
	o := integrate6mvdk(t, pendingExample6mvdk, nil)
	c := o.Certificate
	if c.Verification == nil || !strings.HasPrefix(c.Verification.Details, "legacy theorem text accepted pending review") {
		t.Fatalf("precondition: %s must take step (4b); route %s/%s record %+v", pendingExample6mvdk, c.Engine, c.Method, c.Verification)
	}
	if o.Status != IntegrationStatusSuccess || !c.Verification.Valid || c.Verification.IsSkipped() || !c.Verification.PendingReview {
		t.Errorf("coverage and record: status %v record %+v", o.Status, c.Verification)
	}
	if c.Verified {
		t.Errorf("Certificate.Verified must be false for a pending-review answer: %+v", c)
	}
	if o.Semantics != IntegrationSemanticElementaryPendingReview {
		t.Errorf("Semantics = %v, want elementary_pending_review", o.Semantics)
	}
	if o.Formatted != pendingExampleAnswer6mvdk {
		t.Errorf("the shipped answer changed: %q", o.Formatted)
	}
}

// Genuinely verified answers keep Verified=true and proved_elementary, whichever route proved them.
func TestVerifiedAnswersKeepTheirLabels6mvdk(t *testing.T) {
	for _, expr := range []string{"x*exp(x)", "1/(1+x^2)", "sin(x)^2", "1/(1+x^4)^(1/4)"} {
		o := integrate6mvdk(t, expr, nil)
		c := o.Certificate
		if o.Status != IntegrationStatusSuccess || !c.Verified || o.Semantics != IntegrationSemanticProvedElementary {
			t.Errorf("%s: status %v verified %v semantics %v (route %s/%s)", expr, o.Status, c.Verified, o.Semantics, c.Engine, c.Method)
		}
		if c.Verification == nil || c.Verification.PendingReview || !c.Verification.Certifies() {
			t.Errorf("%s: record %+v", expr, c.Verification)
		}
	}
}

// A REVIEWED (allowlisted) theorem certificate, step (4a), is not pending review.
func TestReviewedTheoremCertificateStaysVerified6mvdk(t *testing.T) {
	o := integrate6mvdk(t, "x^12/(x^11+1)", nil)
	if o.Certificate.Method != "rational-root-sum-xn-plus-1" {
		t.Skipf("routed to %s on this tree", o.Certificate.Method)
	}
	v := o.Certificate.Verification
	if v == nil || !strings.HasPrefix(v.Details, "theorem-certified (rational-root-sum-xn-plus-1)") {
		t.Fatalf("precondition: allowlisted step (4a) record, got %+v", v)
	}
	if v.PendingReview || !o.Certificate.Verified || o.Semantics != IntegrationSemanticProvedElementary {
		t.Errorf("an allowlisted answer keeps Verified/proved_elementary: pending %v verified %v semantics %v", v.PendingReview, o.Certificate.Verified, o.Semantics)
	}
}

// The text the CLI prints is the formula, unchanged, for a pending-review answer: the label lives in
// the outcome, not in the output (publicIntegrationText only reads Semantics for the no-answer sentinel).
func TestPendingReviewAnswerPrintsUnchanged6mvdk(t *testing.T) {
	o := integrate6mvdk(t, pendingExample6mvdk, nil)
	if o.Semantics != IntegrationSemanticElementaryPendingReview {
		t.Fatalf("precondition: %v", o.Semantics)
	}
	if got := publicIntegrationText(o); got != pendingExampleAnswer6mvdk {
		t.Errorf("publicIntegrationText = %q", got)
	}
	if got, err := IntegrateString(pendingExample6mvdk, "x"); err != nil || got != pendingExampleStringAnswer6mvdk {
		t.Errorf("IntegrateString = %q, %v", got, err)
	}
	if got, err := IntegrateStringWithRenderMode(pendingExample6mvdk, "x", AlgebraicLogDisplayExplicit, OutputSyntaxText); err != nil || got != pendingExampleStringAnswer6mvdk {
		t.Errorf("IntegrateStringWithRenderMode = %q, %v", got, err)
	}
	// IntegrateStringWithVerification keeps accepting a pending-review record (Valid, not skipped):
	// coverage is unchanged.
	if got, err := IntegrateStringWithVerification(pendingExample6mvdk, "x", nil); err != nil || got != pendingExampleAnswer6mvdk {
		t.Errorf("IntegrateStringWithVerification = %q, %v", got, err)
	}
	// The undecided / non-elementary sentinel is untouched by the new semantic.
	sentinel := &IntegrationOutcome{Formatted: "Non-elementary integral", Semantics: IntegrationSemanticElementaryPendingReview}
	if got := publicIntegrationText(sentinel); got != UndecidedIntegralText {
		t.Errorf("a sentinel carrying the pending semantic prints %q, want the undecided text", got)
	}
}

// The exact-core last-resort fallbacks (outcome.Certificate.Verified used to be hard-coded true after
// acceptLastResortPreExact) follow the record as well.
func TestLastResortFallbackFollowsTheRecord6mvdk(t *testing.T) {
	o := integrate6mvdk(t, "x/sqrt(-a^2+2*e*x^2-2*k*x^4)", []string{"a", "e", "k"})
	c := o.Certificate
	if c.Engine != "exact-core-fallback" || c.Method != "odd-cofactor-even-sqrt-quadratic-u-substitution" {
		t.Skipf("routed to %s/%s on this tree", c.Engine, c.Method)
	}
	if c.Verification == nil || !c.Verification.PendingReview {
		t.Skipf("the route is no longer pending review: %+v", c.Verification)
	}
	if o.Status != IntegrationStatusSuccess || !c.Verification.Valid || c.Verified || o.Semantics != IntegrationSemanticElementaryPendingReview {
		t.Errorf("status %v verified %v semantics %v record %+v", o.Status, c.Verified, o.Semantics, c.Verification)
	}
}

// --- consumers ------------------------------------------------------------------------------------

// The pending example is the sub-integral of each consumer below; if its route is ever reviewed, pick
// another unreviewed route's integrand here.
func requirePendingSub6mvdk(t *testing.T, expr string, params []string) {
	t.Helper()
	sub := integrate6mvdk(t, expr, params)
	if !outcomeIsPendingReview(sub) {
		t.Fatalf("precondition: %s must be a pending-review answer, got %v (route %s/%s)", expr, sub.Semantics, sub.Certificate.Engine, sub.Certificate.Method)
	}
}

// integrateByStrippingAlgebraicConstantFactor reads sub.Certificate.Verified and copies sub.Semantics.
func TestConsumerConstantFactorStripPropagatesPending6mvdk(t *testing.T) {
	// The sub-integral needs both a fourth root and a square root.
	requirePendingSub6mvdk(t, "1/(1+4*x^4)^(1/4)", nil)
	o := integrate6mvdk(t, "sqrt(2)*a/(1+4*x^4)^(1/4)", []string{"a"})
	c := o.Certificate
	if c.Method != "algebraic-constant-times-parametric-integrand" {
		t.Fatalf("routed to %s/%s", c.Engine, c.Method)
	}
	if o.Status != IntegrationStatusSuccess {
		t.Errorf("coverage: the pending sub-answer must still be accepted, status %v", o.Status)
	}
	if c.Verified || o.Semantics != IntegrationSemanticElementaryPendingReview {
		t.Errorf("c*f over a pending-review f is pending review: verified %v semantics %v", c.Verified, o.Semantics)
	}
	if !strings.Contains(o.Formatted, "arctan(") {
		t.Errorf("the shipped answer changed: %q", o.Formatted)
	}
}

// integrateDistinctRadicalSum reads sub.Certificate.Verified for every summand.
func TestConsumerDistinctRadicalSumPropagatesPending6mvdk(t *testing.T) {
	// The sub-integral needs both a fourth root and a square root.
	// The spelling a/(1+4*x^4)^(1/4)+... routes its parametric summand through a different, verified route,
	// so the coefficient must sit on the other summand.
	requirePendingSub6mvdk(t, "1/(1+4*x^4)^(1/4)", nil)
	for _, expr := range []string{"1/(1+4*x^4)^(1/4)+a*sqrt(x^2+4)", "1/(1+4*x^4)^(1/4)+a*sqrt(x^2+9)"} {
		o := integrate6mvdk(t, expr, []string{"a"})
		c := o.Certificate
		if c.Method != "linearity-over-distinct-algebraic-extensions" {
			t.Errorf("%s: routed to %s/%s", expr, c.Engine, c.Method)
			continue
		}
		if o.Status != IntegrationStatusSuccess || strings.TrimSpace(o.Formatted) == "" {
			t.Errorf("%s: coverage: status %v answer %q", expr, o.Status, o.Formatted)
		}
		if c.Verified || o.Semantics != IntegrationSemanticElementaryPendingReview {
			t.Errorf("%s: a sum with a pending-review summand is pending review: verified %v semantics %v", expr, c.Verified, o.Semantics)
		}
	}
}

// The nested variant of the linear-radical reparametrization accepts a pending-review image answer
// (it was Verified=true) and ships a pending-review pullback with a Valid record; a verified image
// stays verified.
func TestConsumerNestedReparametrizationPropagatesPending6mvdk(t *testing.T) {
	o := integrate6mvdk(t, "sqrt(x+sqrt(x))", nil)
	c := o.Certificate
	if c.Method != "nested-linear-radical-reparametrization" {
		t.Fatalf("routed to %s/%s", c.Engine, c.Method)
	}
	v := c.Verification
	if v == nil || !v.Valid || v.IsSkipped() || !v.PendingReview {
		t.Fatalf("precondition: the image answer is pending review, record %+v", v)
	}
	if o.Status != IntegrationStatusSuccess || c.Verified || o.Semantics != IntegrationSemanticElementaryPendingReview {
		t.Errorf("status %v verified %v semantics %v", o.Status, c.Verified, o.Semantics)
	}

	verified := integrate6mvdk(t, "sqrt(a+b*sqrt(x))/x", []string{"a", "b"})
	vc := verified.Certificate
	if vc.Method != "nested-linear-radical-reparametrization" || !vc.Verified || verified.Semantics != IntegrationSemanticProvedElementary ||
		vc.Verification == nil || vc.Verification.PendingReview {
		t.Errorf("a verified image keeps Verified/proved_elementary: %s/%s verified %v semantics %v record %+v",
			vc.Engine, vc.Method, vc.Verified, verified.Semantics, vc.Verification)
	}
}

func TestNestedImageEvidenceClassification6mvdk(t *testing.T) {
	// The unverified and rejected cases use a WRONG image answer, so that the gate's exact field
	// certificate (which would decide a correct arctan) cannot rescue them.
	image, got, wrong := "1/(1+x^2)", "arctan(x)", "x^2"
	mk := func(status IntegrationStatus, sem IntegrationSemanticStatus, verified bool, v *VerificationResult) *IntegrationOutcome {
		return &IntegrationOutcome{Formatted: got, Status: status, Semantics: sem,
			Certificate: &IntegrationCertificate{Engine: "e", Method: "m", Verified: verified, Verification: v}}
	}
	pendingRec := &VerificationResult{Valid: true, PendingReview: true, Details: "legacy"}
	withWrong := func(o *IntegrationOutcome, answer string) *IntegrationOutcome {
		o.Formatted = answer
		return o
	}
	for _, tc := range []struct {
		name        string
		sub         *IntegrationOutcome
		wantEv      bool
		wantPending bool
	}{
		{"verified", mk(IntegrationStatusSuccess, IntegrationSemanticProvedElementary, true, &VerificationResult{Valid: true, Details: "ok"}), true, false},
		{"pending with record", mk(IntegrationStatusSuccess, IntegrationSemanticElementaryPendingReview, false, pendingRec), true, true},
		{"pending by label only, status unsupported", mk(IntegrationStatusUnsupported, IntegrationSemanticElementaryPendingReview, false, nil), true, true},
		{"skipped, unverified, wrong answer", withWrong(mk(IntegrationStatusSuccess, IntegrationSemanticProvedElementary, false, &VerificationResult{Valid: true, Skipped: true, Details: "skipped: no check"}), wrong), false, false},
		{"valid non-pending record, wrong answer", withWrong(mk(IntegrationStatusSuccess, IntegrationSemanticProvedElementary, false, &VerificationResult{Valid: true, Details: "ok"}), wrong), true, false},
		{"pending label on a partial status", mk(IntegrationStatusPartial, IntegrationSemanticElementaryPendingReview, false, pendingRec), false, false},
		{"nil", nil, false, false},
	} {
		sub := tc.sub
		answer := got
		if sub != nil {
			answer = sub.Formatted
		}
		ev, pending := nestedImageAnswerEvidenceClassified(image, "x", answer, sub)
		if (ev != "") != tc.wantEv || pending != tc.wantPending {
			t.Errorf("%s: evidence %q pending %v, want evidence %v pending %v", tc.name, ev, pending, tc.wantEv, tc.wantPending)
		}
		if plain := nestedImageAnswerEvidence(image, "x", answer, sub); (plain != "") != tc.wantEv {
			t.Errorf("%s: the unclassified wrapper disagrees: %q", tc.name, plain)
		}
	}
}

// integrateCertifiedSubstitutionImage reads Certificate.Verified of the inner outcome.
func TestConsumerChebyshevImageStillAcceptsPendingInner6mvdk(t *testing.T) {
	defer func(old func(string, string, *IntegrateOptions, ...Tracer) (*IntegrationOutcome, error)) {
		innerIntegrateExprFn = old
	}(innerIntegrateExprFn)
	inner := func(o *IntegrationOutcome) {
		innerIntegrateExprFn = func(string, string, *IntegrateOptions, ...Tracer) (*IntegrationOutcome, error) { return o, nil }
	}
	img, errs := parser.Parse("1/(1+u^2)")
	if len(errs) > 0 || img == nil {
		t.Fatalf("parse: %v", errs)
	}
	mk := func(verified bool, v *VerificationResult) *IntegrationOutcome {
		return &IntegrationOutcome{Formatted: "arctan(u)", Status: IntegrationStatusSuccess,
			Certificate: &IntegrationCertificate{Engine: "service-preexact-candidate", Method: "m", Verified: verified, Verification: v}}
	}
	pendingOutcome := mk(false, &VerificationResult{Valid: true, PendingReview: true, Details: "legacy"})
	pendingOutcome.Semantics = IntegrationSemanticElementaryPendingReview
	inner(pendingOutcome)
	if got, _, ok := integrateCertifiedSubstitutionImage(img, "u"); !ok || got != "arctan(u)" {
		t.Errorf("a pending-review inner outcome was accepted (Verified=true) before the label split and must still be: %q ok=%v", got, ok)
	}
	inner(mk(true, &VerificationResult{Valid: true, Details: "ok"}))
	if _, _, ok := integrateCertifiedSubstitutionImage(img, "u"); !ok {
		t.Errorf("control: a verified inner outcome must be accepted")
	}
	// Unchanged rejections: unverified and not pending, or a skipped record.
	inner(mk(false, &VerificationResult{Valid: true, Details: "ok"}))
	if _, _, ok := integrateCertifiedSubstitutionImage(img, "u"); ok {
		t.Errorf("an unverified, non-pending inner outcome must still be rejected")
	}
	inner(mk(false, &VerificationResult{Valid: true, Skipped: true, Details: "skipped: advisory"}))
	if _, _, ok := integrateCertifiedSubstitutionImage(img, "u"); ok {
		t.Errorf("a skipped inner record must still be rejected")
	}
}

// A pending-review inner outcome is still acceptable inner evidence for the strict rule (its record
// is Valid and not skipped), so the recursive routes keep their coverage.
func TestPendingRecordIsStillInnerEvidence6mvdk(t *testing.T) {
	o := &IntegrationOutcome{Formatted: "arctan(x)", Status: IntegrationStatusSuccess,
		Certificate: &IntegrationCertificate{Engine: "service-preexact-candidate", Method: "m",
			Verification: &VerificationResult{Valid: true, PendingReview: true, Details: "legacy"}}}
	if ok, _ := innerOutcomeEvidence(o); !ok {
		t.Errorf("a pending-review record must remain acceptable inner evidence (coverage unchanged)")
	}
}
