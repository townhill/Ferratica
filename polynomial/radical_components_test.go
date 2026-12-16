package polynomial

// Ferratica-8p61: when an integrand's own square roots are Kummer-DEPENDENT
// (sqrt(x)*sqrt(x+1) + sqrt(x^2+x), sqrt(x)*sqrt(x^3), sqrt(a^2*x)/sqrt(x), sqrt(x^2), ...) the
// integrand is not an element of one field but of a FUNCTION ALGEBRA (Schultz §7 Lemma 7.4): a
// direct product of components, one per sign pattern of the dependencies. Every answer below is
// checked OFF the real axis (requireCorrectAt), including in the regions where the components
// differ, so a region-specific sign error would be caught the same way the historical d0i8/34h2
// defects were.

import (
	"strings"
	"testing"

	"ferratica/parser"
)

// --- A. split unit tests ---------------------------------------------------------------------

func TestComputeSqrtComponentSplit(t *testing.T) {
	for _, tc := range []struct {
		expr      string
		params    []string
		wantDeps  int
		wantExact []bool // per dependency, in discovery order
	}{
		{"sqrt(x)*sqrt(x+1) + sqrt(x^2+x)", nil, 1, []bool{false}},
		{"sqrt(4*x)*sqrt(x)", nil, 1, []bool{true}},
		{"sqrt(2*x)*sqrt(x)", nil, 0, nil},                       // 2 is not a square in Q: independent
		{"sqrt(a^2*x)*sqrt(x)", []string{"a"}, 1, []bool{false}}, // sign of a matters
		{"sqrt(x)*sqrt(x^3)", nil, 1, []bool{false}},
		{"sqrt(x^2)", nil, 1, []bool{false}},
		{"sqrt(x)*sqrt(x+1)", nil, 0, nil},
	} {
		a, errs := parser.Parse(tc.expr)
		if len(errs) > 0 || a == nil {
			t.Fatalf("%s: parse errors: %v", tc.expr, errs)
		}
		split, ok := computeSqrtComponentSplit(a, "x", tc.params)
		if !ok {
			t.Fatalf("%s: computeSqrtComponentSplit declined, expected ok=true", tc.expr)
		}
		if len(split.deps) != tc.wantDeps {
			t.Fatalf("%s: got %d dependencies, want %d", tc.expr, len(split.deps), tc.wantDeps)
		}
		for i, d := range split.deps {
			if tc.wantExact != nil && d.exact != tc.wantExact[i] {
				t.Fatalf("%s: dependency[%d].exact = %v, want %v (W=%s)", tc.expr, i, d.exact, tc.wantExact[i], formatExpr(d.W))
			}
		}
	}

	// sqrt(x^2) -> W = x specifically (not -x, not 2x, ...).
	a, errs := parser.Parse("sqrt(x^2)")
	if len(errs) > 0 {
		t.Fatal(errs)
	}
	split, ok := computeSqrtComponentSplit(a, "x", nil)
	if !ok || len(split.deps) != 1 {
		t.Fatalf("sqrt(x^2): split failed: ok=%v deps=%d", ok, len(split.deps))
	}
	if got := strings.TrimSpace(formatExpr(split.deps[0].W)); got != "x" {
		t.Fatalf("sqrt(x^2): W = %q, want \"x\"", got)
	}
}

// --- B. end to end via IntegrateString -------------------------------------------------------

func TestRadicalComponentsFlagshipAdditive(t *testing.T) {
	// The ticket's own motivating example: sqrt(x)*sqrt(x+1) and sqrt(x^2+x) agree on one
	// component of C and disagree on the other (Corless-Jeffrey Thm 5). The historical
	// (pre-8p61) pipeline merges both into sqrt(x^2+x) and answers wrong on the disagreeing
	// component -- confirmed by complex AD before this file's route existed: the merged-radical
	// answer was off by O(1) at x=-2.5+-0.1i and x=-0.5+-0.1i.
	xs := []complex128{
		complex(-2.5, 0.1), complex(-2.5, -0.1),
		complex(-0.5, 0.1), complex(-0.5, -0.1),
		complex(1.3, 0.1), complex(1.3, -0.1),
		complex(0.2, 1.5), complex(0.2, -1.5),
	}
	for _, expr := range []string{
		"sqrt(x)*sqrt(x+1) + sqrt(x^2+x)",
		"1/(sqrt(x)*sqrt(x+1)) + 1/sqrt(x^2+x)",
	} {
		out, err := IntegrateString(expr, "x")
		if err != nil {
			t.Fatalf("%s: IntegrateString error: %v", expr, err)
		}
		if IsNoElementaryAnswerOutput(out) {
			t.Fatalf("%s: got Non-elementary: %s", expr, out)
		}
		requireCorrectAt(t, expr, out, nil, xs)
	}
}

func TestRadicalComponentsSquareProduct(t *testing.T) {
	// sqrt(x)*sqrt(x^3): x*x^3 = x^4, a dependent pair (W = x*sqrt(x)).
	xs := []complex128{
		complex(-1.7, 0.1), complex(-1.7, -0.1),
		complex(1.3, 0.1), complex(1.3, -0.1),
		complex(0.3, 2.0), complex(0.3, -2.0),
		complex(-0.4, 1.2), complex(-0.4, -1.2),
	}
	expr := "sqrt(x)*sqrt(x^3)"
	out, err := IntegrateString(expr, "x")
	if err != nil {
		t.Fatalf("%s: IntegrateString error: %v", expr, err)
	}
	if IsNoElementaryAnswerOutput(out) {
		t.Fatalf("%s: got Non-elementary: %s", expr, out)
	}
	requireCorrectAt(t, expr, out, nil, xs)
}

func TestRadicalComponentsSelfSquare(t *testing.T) {
	// sqrt(x^2) is dependent against the (empty) basis all by itself: a square by itself,
	// W = x. |x| is genuinely region-dependent (this is exactly ∫|x|dx in disguise).
	xs := []complex128{
		complex(-1.7, 0.1), complex(-1.7, -0.1),
		complex(1.3, 0.1), complex(1.3, -0.1),
		complex(0.1, 0.5), complex(0.1, -0.5),
	}
	for _, expr := range []string{"sqrt(x^2)", "x*sqrt(x^2)"} {
		out, err := IntegrateString(expr, "x")
		if err != nil {
			t.Fatalf("%s: IntegrateString error: %v", expr, err)
		}
		if IsNoElementaryAnswerOutput(out) {
			t.Fatalf("%s: got Non-elementary: %s", expr, out)
		}
		requireCorrectAt(t, expr, out, nil, xs)
	}
}

func TestRadicalComponentsParametricSign(t *testing.T) {
	// sqrt(a^2*x)/sqrt(x) + x: a^2*x/x = a^2, but sqrt(a^2) = a only up to sign -- the
	// dependency is non-exact because the SIGN OF THE PARAMETER a matters, not just the sign
	// of x. Checked at both a positive and a negative value of a.
	expr := "sqrt(a^2*x)/sqrt(x) + x"
	out, err := IntegrateString(expr, "x")
	if err != nil {
		t.Fatalf("%s: IntegrateString error: %v", expr, err)
	}
	if IsNoElementaryAnswerOutput(out) {
		t.Fatalf("%s: got Non-elementary: %s", expr, out)
	}
	xs := []complex128{complex(1.3, 0.1), complex(1.3, -0.1), complex(-1.7, 0.1), complex(-1.7, -0.1)}
	requireCorrectAt(t, expr, out, []map[string]complex128{{"a": 2.3}}, xs)
	requireCorrectAt(t, expr, out, []map[string]complex128{{"a": -1.3}}, xs)
}

func TestRadicalComponentsExactDependencyNoIndicator(t *testing.T) {
	// x*sqrt(4*x)*sqrt(x): the dependency is EXACTLY signed (4x/x = 4 = 2^2, a positive
	// rational square), so Corless-Jeffrey Thm 5 says no branch split is needed at all: the
	// answer should contain no indicator function built from a sqrt(4*x)/sqrt(x) quotient, and
	// the certificate should not claim the function-algebra-components method (there is only
	// one component here, not two).
	expr := "x*sqrt(4*x)*sqrt(x)"
	out, err := IntegrateString(expr, "x")
	if err != nil {
		t.Fatalf("%s: IntegrateString error: %v", expr, err)
	}
	if IsNoElementaryAnswerOutput(out) {
		t.Fatalf("%s: got Non-elementary: %s", expr, out)
	}
	requireCorrectAt(t, expr, out, nil, []complex128{
		complex(0.7, 0.1), complex(0.7, -0.1), complex(-1.7, 0.1), complex(-1.7, -0.1),
	})
	if strings.Contains(out, "sqrt(4*x)") && strings.Contains(out, "sqrt(x)") {
		t.Fatalf("exact-dependency answer still carries a sqrt(4*x)/sqrt(x) quotient: %s", out)
	}
	outcome, err := IntegrateExpr(expr, "x", DefaultIntegrateOptions())
	if err != nil {
		t.Fatalf("%s: IntegrateExpr error: %v", expr, err)
	}
	if outcome.Certificate != nil && outcome.Certificate.Method == "function-algebra-components" {
		t.Fatalf("%s: exact dependency should not use the function-algebra-components method, got Method=%s Reason=%s",
			expr, outcome.Certificate.Method, outcome.Certificate.Reason)
	}
}

func TestRadicalComponentsIndependentUntouched(t *testing.T) {
	// sqrt(x)*sqrt(x+1) has no dependent radical at all: this route must not engage, and the
	// existing (radical_branch_transport.go-covered) handling must be unchanged.
	outcome, err := IntegrateExpr("sqrt(x)*sqrt(x+1)", "x", DefaultIntegrateOptions())
	if err != nil {
		t.Fatalf("IntegrateExpr error: %v", err)
	}
	if outcome.Certificate != nil && outcome.Certificate.Method == "function-algebra-components" {
		t.Fatalf("independent integrand incorrectly routed through function-algebra-components: %+v", outcome.Certificate)
	}
}

// --- C. Certificate.Method / Reason on the flagship case ---------------------------------------

func TestRadicalComponentsCertificate(t *testing.T) {
	expr := "sqrt(x)*sqrt(x+1) + sqrt(x^2+x)"
	outcome, err := IntegrateExpr(expr, "x", DefaultIntegrateOptions())
	if err != nil {
		t.Fatalf("IntegrateExpr error: %v", err)
	}
	if outcome.Status != IntegrationStatusSuccess {
		t.Fatalf("expected Status=success, got %v", outcome.Status)
	}
	if outcome.Certificate == nil || outcome.Certificate.Method != "function-algebra-components" {
		t.Fatalf("expected Certificate.Method=function-algebra-components, got %+v", outcome.Certificate)
	}
	if !outcome.Certificate.Verified {
		t.Fatalf("expected Certificate.Verified=true, got %+v", outcome.Certificate)
	}
	if !strings.Contains(outcome.Certificate.Reason, "Schultz") {
		t.Fatalf("Certificate.Reason does not mention Schultz: %s", outcome.Certificate.Reason)
	}
}

// Radicands over transcendental constants (pi, e) are outside F = Q(params)(x), so the split
// must decline them rather than treat sqrt(2/pi)*sqrt(pi/2) as a branch split. When it did, the
// Fresnel antiderivatives failed verification and sin(x^2) came back "Non-elementary" (found in the
// c3q0 gate, 2026-09-27; fixed in sqrtRadicandRational).
// --- D. Ferratica-81g2 stage 2: realizedSqrtComponents wired into integration ----------

// stage2RadicalComponentSamples are the sample points the task spec (Ferratica-81g2 stage
// 2) names for checking the new omit-unrealized-components behaviour.
var stage2RadicalComponentSamples = []complex128{
	complex(1.3, 0.1), complex(1.3, -0.1),
	complex(-1.7, 0.1), complex(-1.7, -0.1),
	complex(0.2, 1.5), complex(0.2, -1.5),
	complex(-0.3, 1.5), complex(-0.3, -1.5),
	complex(2.5, 0.1), complex(2.5, -0.1),
}

// TestRadicalComponentsOmitsUnrealizedNoIndicator: sqrt(1-x)*sqrt(1+x) = sqrt(1-x^2) identically
// on all of C (opposite slopes, never both negative at once), so the eps=-1 component occurs on
// no region of C (component_realization_test.go's matching table row) and must be omitted
// entirely: the answer is just the (only) +1 component's own antiderivative, with NO indicator
// function multiplied in -- unlike the pre-81g2 answer
// "(1 + sqrt(1 - x^2)/(sqrt(1 - x)*sqrt(1 + x)))/2*(...)".
func TestRadicalComponentsOmitsUnrealizedNoIndicator(t *testing.T) {
	expr := "sqrt(1-x)*sqrt(1+x) + sqrt(1-x^2)"
	out, err := IntegrateString(expr, "x")
	if err != nil {
		t.Fatalf("%s: IntegrateString error: %v", expr, err)
	}
	if IsNoElementaryAnswerOutput(out) {
		t.Fatalf("%s: got Non-elementary: %s", expr, out)
	}
	if strings.Contains(out, "sqrt(1 - x^2)/") {
		t.Fatalf("%s: answer still carries an indicator built from sqrt(1 - x^2)/...: %s", expr, out)
	}
	requireCorrectAt(t, expr, out, nil, stage2RadicalComponentSamples)
}

// TestRadicalComponentsOmitsUnrealizedNoIndicatorQuotient: 1/sqrt(x) and sqrt(1/x) agree
// identically off the real axis and DIFFER on the negative half line (sqrt(1/x) = -1/sqrt(x) for
// x < 0, Aslaksen/Corless-Jeffrey §5.2, p.32). Until Ferratica-k0co7 only the open regions of
// C counted, so this test pinned a one-component answer with NO sqrt(1/x)/... indicator,
// 4*sqrt(x), whose derivative 2/sqrt(x) is wrong for x < 0 where the integrand is 0. Variables are
// real, so the component that occurs only on the real axis is realized: the answer must now carry
// the indicator and be right on both half lines (it is 0 for x < 0).
func TestRadicalComponentsOmitsUnrealizedNoIndicatorQuotient(t *testing.T) {
	expr := "1/sqrt(x) + sqrt(1/x)"
	out, err := IntegrateString(expr, "x")
	if err != nil {
		t.Fatalf("%s: IntegrateString error: %v", expr, err)
	}
	if IsNoElementaryAnswerOutput(out) {
		t.Fatalf("%s: got Non-elementary: %s", expr, out)
	}
	if !strings.Contains(out, "sqrt(1/x)") {
		t.Fatalf("%s: the real-axis component needs the indicator built from sqrt(1/x), got %s", expr, out)
	}
	requireCorrectAt(t, expr, out, nil, stage2RadicalComponentSamples)
	realLine := append(ve7d1Reals(-6.3, -2.5, -0.55, 0.35, 1.3, 4.7), complex(-2.5, 0.3), complex(1.5, -0.2))
	if bad := ve7d1Mismatches(t, expr, out, realLine); len(bad) != 0 {
		t.Fatalf("%s: answer %s is wrong at real x:\n  %s", expr, out, strings.Join(bad, "\n  "))
	}
}

// TestRadicalComponentsBothRealizedUnchanged: sqrt(x)*sqrt(x+1) and sqrt(x^2+x) genuinely disagree
// on two different regions of C (both components ARE realized), so behaviour must be unchanged
// from before 81g2: still correct, still combined via the general indicator form.
func TestRadicalComponentsBothRealizedUnchanged(t *testing.T) {
	expr := "sqrt(x)*sqrt(x+1) + sqrt(x^2+x)"
	out, err := IntegrateString(expr, "x")
	if err != nil {
		t.Fatalf("%s: IntegrateString error: %v", expr, err)
	}
	if IsNoElementaryAnswerOutput(out) {
		t.Fatalf("%s: got Non-elementary: %s", expr, out)
	}
	requireCorrectAt(t, expr, out, nil, stage2RadicalComponentSamples)
}

// TestRadicalComponentsNonElementaryTransfer: (x+1)(x^3+x+1) = x^4+x^3+x^2+2x+1, so
// 1/sqrt(x^4+x^3+x^2+2*x+1) is Kummer-dependent with 1/(sqrt(x+1)*sqrt(x^3+x+1)). The pre-81g2
// pipeline reached "Non-elementary" through a branch-blind merge of the two radicals into one
// field; stage 2 must now reach the SAME verdict, but by TRANSFERRING it from the realized
// component whose own IntegrateExpr outcome is itself proved/certified non-elementary.
func TestRadicalComponentsNonElementaryTransfer(t *testing.T) {
	expr := "1/(sqrt(x+1)*sqrt(x^3+x+1)) + 1/sqrt(x^4+x^3+x^2+2*x+1)"
	outcome, err := IntegrateExpr(expr, "x", nil)
	if err != nil {
		t.Fatalf("IntegrateExpr(%q) error: %v", expr, err)
	}
	if outcome.Status != IntegrationStatusNonElementary {
		t.Fatalf("expected Status=non_elementary, got %v (outcome=%+v)", outcome.Status, outcome)
	}
	if outcome.Certificate == nil || !strings.Contains(outcome.Certificate.Reason, "transferred from component") {
		var reason string
		if outcome.Certificate != nil {
			reason = outcome.Certificate.Reason
		}
		t.Fatalf("expected Certificate.Reason to contain \"transferred from component\", got %q", reason)
	}
	t.Logf("Certificate.Reason: %s", outcome.Certificate.Reason)

	// Only the VERDICT transfers (review of PR #127): the global outcome is a proved
	// non-elementary verdict about the ORIGINAL integrand, carrying no structure, trace or
	// extension data of the component integrand it was derived from.
	if outcome.Expr != expr || outcome.Variable != "x" {
		t.Fatalf("outcome must describe the original integrand: Expr=%q Variable=%q", outcome.Expr, outcome.Variable)
	}
	if outcome.Semantics != IntegrationSemanticProvedNonElementary {
		t.Fatalf("Semantics = %v, want proved non-elementary (a component-local abelian classification must not transfer)", outcome.Semantics)
	}
	if outcome.ExactResult == nil || outcome.ExactResult.IsElementary || outcome.ExactResult.NonElementaryPart != nil {
		t.Fatalf("ExactResult must be a bare non-elementary verdict (no component NonElementaryPart), got %+v", outcome.ExactResult)
	}
	if !strings.Contains(outcome.ExactResult.NonElementaryReason, "transferred from component") {
		t.Fatalf("ExactResult.NonElementaryReason = %q, want it to record the transfer", outcome.ExactResult.NonElementaryReason)
	}
	if got := publicIntegrationText(outcome); got != "Non-elementary integral" {
		t.Fatalf("publicIntegrationText = %q, want %q", got, "Non-elementary integral")
	}
	if len(outcome.Extensions) != 0 || len(outcome.Residuals) != 0 || len(outcome.Assumptions) != 0 {
		t.Fatalf("component Extensions/Residuals/Assumptions must not transfer: %d/%d/%d",
			len(outcome.Extensions), len(outcome.Residuals), len(outcome.Assumptions))
	}
	if outcome.Certificate.Verification != nil || outcome.Certificate.Verified {
		t.Fatalf("a non-elementary verdict carries no answer to verify: Verified=%v Verification=%+v",
			outcome.Certificate.Verified, outcome.Certificate.Verification)
	}
}

// TestRadicalComponentsTransferIsFresh exercises the transfer with a STUBBED component
// outcome (review of PR #127, defects (a) and (b)): the result must be a fresh outcome for the
// original integrand that shares no pointer with the component, so extending its reason cannot
// mutate the component's own certificate, and nothing component-specific leaks into it.
func TestRadicalComponentsTransferIsFresh(t *testing.T) {
	const note = "; transferred from component eps=(-1), sample x = 0.5+0.1i"
	const origExpr = "1/(sqrt(x+1)*sqrt(x^3+x+1)) + 1/sqrt(x^4+x^3+x^2+2*x+1)"
	stubs := map[string]func() *IntegrationOutcome{
		"proved, reason on ExactResult": func() *IntegrationOutcome {
			return &IntegrationOutcome{
				Expr: "component", Variable: "x",
				Status: IntegrationStatusNonElementary, Semantics: IntegrationSemanticProvedNonElementary,
				Formatted: "Non-elementary integral",
				ExactResult: &IntegrationResult{
					NonElementaryPart:   &RationalFunc{},
					NonElementaryReason: "  first-kind obstruction on the component  ",
				},
				Certificate:    &IntegrationCertificate{Engine: "exact-core", Method: "algebraic", Reason: "certificate reason"},
				Trace:          []IntegrationTraceEntry{{Title: "component trace"}},
				Assumptions:    []IntegrationAssumption{{}},
				Extensions:     []FieldExtensionInfo{{}},
				Residuals:      []IntegrationResidual{{}},
				UsedHeuristics: true,
			}
		},
		"abelian classification does not transfer": func() *IntegrationOutcome {
			return &IntegrationOutcome{
				Status: IntegrationStatusNonElementary, Semantics: IntegrationSemanticCertifiedAbelianIntegral,
				Formatted: "Non-elementary integral",
				ExactResult: &IntegrationResult{
					NonElementaryReason:    "abelian integral of the first kind",
					NonElementarySemantics: IntegrationSemanticCertifiedAbelianIntegral,
				},
				Certificate: &IntegrationCertificate{Reason: "abelian integral of the first kind"},
			}
		},
		"reason only on the certificate": func() *IntegrationOutcome {
			return &IntegrationOutcome{
				Status: IntegrationStatusNonElementary, Semantics: IntegrationSemanticProvedNonElementary,
				Formatted:   "Non-elementary integral",
				Certificate: &IntegrationCertificate{Reason: " certificate-only reason "},
			}
		},
		"no reason anywhere, no certificate": func() *IntegrationOutcome {
			return &IntegrationOutcome{
				Status: IntegrationStatusNonElementary, Semantics: IntegrationSemanticProvedNonElementary,
				Formatted: "Non-elementary integral",
			}
		},
	}
	wantReason := map[string]string{
		"proved, reason on ExactResult":            "first-kind obstruction on the component",
		"abelian classification does not transfer": "abelian integral of the first kind",
		"reason only on the certificate":           "certificate-only reason",
		"no reason anywhere, no certificate":       "the component integrand is proved non-elementary",
	}
	for name, mk := range stubs {
		t.Run(name, func(t *testing.T) {
			comp := mk()
			var compCertBefore IntegrationCertificate
			if comp.Certificate != nil {
				compCertBefore = *comp.Certificate
			}
			var compResultBefore IntegrationResult
			if comp.ExactResult != nil {
				compResultBefore = *comp.ExactResult
			}
			got := transferComponentNonElementary(origExpr, "x", comp, note)

			if got.Expr != origExpr || got.Variable != "x" {
				t.Fatalf("Expr/Variable = %q/%q, want the original integrand", got.Expr, got.Variable)
			}
			if got.Status != IntegrationStatusNonElementary || got.Semantics != IntegrationSemanticProvedNonElementary {
				t.Fatalf("Status/Semantics = %v/%v, want non_elementary/proved non-elementary", got.Status, got.Semantics)
			}
			if publicIntegrationText(got) != "Non-elementary integral" {
				t.Fatalf("publicIntegrationText = %q", publicIntegrationText(got))
			}
			if classifyIntegrationOutcome(got) != IntegrationStatusNonElementary {
				t.Fatalf("classifyIntegrationOutcome = %v, want non_elementary", classifyIntegrationOutcome(got))
			}
			if classifyIntegrationOutcomeSemantics(got) != IntegrationSemanticProvedNonElementary {
				t.Fatalf("classifyIntegrationOutcomeSemantics = %v, want proved non-elementary", classifyIntegrationOutcomeSemantics(got))
			}
			wantFull := wantReason[name] + note
			if got.ExactResult == nil || got.ExactResult.IsElementary || got.ExactResult.NonElementaryPart != nil ||
				got.ExactResult.NonElementarySemantics != "" || got.ExactResult.NonElementaryReason != wantFull {
				t.Fatalf("ExactResult = %+v, want a bare non-elementary verdict with reason %q", got.ExactResult, wantFull)
			}
			if got.Certificate == nil || got.Certificate.Reason != wantFull || got.Certificate.Verification != nil {
				t.Fatalf("Certificate = %+v, want reason %q and no verification", got.Certificate, wantFull)
			}
			if len(got.Trace) != 0 || len(got.Assumptions) != 0 || len(got.Extensions) != 0 || len(got.Residuals) != 0 {
				t.Fatalf("component Trace/Assumptions/Extensions/Residuals leaked into the transferred outcome: %+v", got)
			}
			if got.UsedHeuristics != comp.UsedHeuristics {
				t.Fatalf("UsedHeuristics = %v, want %v", got.UsedHeuristics, comp.UsedHeuristics)
			}

			// Defect (b): no aliasing with the component, and the component is unchanged.
			if comp.Certificate != nil {
				if got.Certificate == comp.Certificate {
					t.Fatal("transferred Certificate aliases the component's Certificate")
				}
				if *comp.Certificate != compCertBefore {
					t.Fatalf("component Certificate mutated: before %+v, after %+v", compCertBefore, *comp.Certificate)
				}
			}
			if comp.ExactResult != nil {
				if got.ExactResult == comp.ExactResult {
					t.Fatal("transferred ExactResult aliases the component's ExactResult")
				}
				if comp.ExactResult.NonElementaryReason != compResultBefore.NonElementaryReason ||
					comp.ExactResult.NonElementaryPart != compResultBefore.NonElementaryPart {
					t.Fatalf("component ExactResult mutated: before %+v, after %+v", compResultBefore, *comp.ExactResult)
				}
			}
		})
	}
}

func TestRadicalComponentsDeclineTranscendentalRadicands(t *testing.T) {
	for _, s := range []string{"sqrt(2/pi)*sqrt(pi/2)*x", "sqrt(pi)*sqrt(4*pi)*x", "sqrt(exp(1)*x)*sqrt(x)"} {
		e, errs := parser.Parse(s)
		if len(errs) > 0 {
			t.Fatalf("parse %q: %v", s, errs)
		}
		if split, ok := computeSqrtComponentSplit(e, "x", radicalTransportParams("x", e)); ok && len(split.deps) > 0 {
			t.Fatalf("%s: transcendental radicands must not produce a component split", s)
		}
	}
	for _, expr := range []string{"sin(x^2)", "cos(x^2)"} {
		got, err := IntegrateString(expr, "x")
		if err != nil || !strings.Contains(got, "Fresnel") {
			t.Fatalf("IntegrateString(%q) = %q, %v; want a Fresnel answer", expr, got, err)
		}
	}
}
