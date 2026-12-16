package polynomial

import (
	"strings"
	"testing"
	"time"

	"ferratica/parser"
)

// Ferratica-4lhz4: purely algebraic integrands with a NESTED radical whose innermost
// radicals all share one affine radicand, such as 1/(b*x^(1/2)+a*x)^(1/2) or sqrt(a+b*sqrt(x))/x,
// are pulled back by y = L^(1/n) to a one-level radical tower over K(y) before the exact core sees
// them (integrate_linear_radical_reparametrization.go). Left alone they reach the core as the
// half-rewritten tower Q(x)(y1)(y2) (y2^2 = a*x + b*y1, baseVar = y1) and either print a false
// "Non-elementary integral" or never terminate.

type nestedLinearRadicalCase struct {
	expr   string
	params []string
}

var nestedLinearRadicalCases = []nestedLinearRadicalCase{
	// The shapes of the hang: x^(1/2) with outer exponent -1/2 and -3/2, with a polynomial and a
	// radical numerator.
	{"1/(b*x^(1/2)+a*x)^(1/2)", []string{"a", "b"}},
	{"x/(b*x^(1/2)+a*x)^(1/2)", []string{"a", "b"}},
	{"1/(b*x^(1/2)+a*x)^(3/2)", []string{"a", "b"}},
	{"x^(1/2)/(b*x^(1/2)+a*x)^(1/2)", []string{"a", "b"}},
	{"x^2/(b*x^(1/2)+a*x)^(1/2)", []string{"a", "b"}},
	// sqrt(a + b*sqrt(x)) over x and x*sqrt(...).
	{"sqrt(a+b*sqrt(x))/x", []string{"a", "b"}},
	{"1/(x*sqrt(a+b*sqrt(x)))", []string{"a", "b"}},
	// Parameter-free.
	{"1/sqrt(1+1/sqrt(x))", nil},
	{"sqrt(3+(-1)/sqrt(x))", nil},
	{"sqrt(x+sqrt(x))", nil},
	// Cube-root innermost radical: x^(2/3) = y^2 with y^3 = x.
	{"x*sqrt(b*x^(2/3)+a*x)", []string{"a", "b"}},
	// Two outer radicals over the one innermost radical.
	{"x^(1/2)*sqrt(-1+sqrt(x))*sqrt(1+sqrt(x))", nil},
	// Affine innermost radicand with a slope and an offset.
	{"sqrt(1+sqrt(2*x+3))", nil},
}

// nestedLinearRadicalParamSets are two complex bindings of every parameter used; complex values on
// purpose (a radical of a symbolic parameter has no sign).
var nestedLinearRadicalParamSets = []map[string]complex128{
	{"a": complex(2.3, 0.4), "b": complex(1.7, -0.3)},
	{"a": complex(-1.3, 0.5), "b": complex(2.9, 0.2)},
}

// nestedLinearRadicalSampleXs are off the real axis and away from the poles and branch points of
// every case above.
var nestedLinearRadicalSampleXs = []complex128{
	complex(0.7, 0.3), complex(1.9, 0.4), complex(0.4, -0.6), complex(2.6, 0.2),
}

func nestedLinearRadicalKey(tc nestedLinearRadicalCase) string {
	return blPolySubprocKey("nested-linear-radical-reparametrization", tc.expr)
}

func init() {
	for _, tc := range nestedLinearRadicalCases {
		tc := tc
		BLRegisterSubprocCase(nestedLinearRadicalKey(tc), func(t *testing.T) {
			checkNestedLinearRadicalCase(t, tc)
		})
	}
}

// checkNestedLinearRadicalCase integrates tc end to end and checks the printed answer by complex
// automatic differentiation at two complex parameter sets and four complex sample points, then
// shows the checker rejects the answer plus x.
func checkNestedLinearRadicalCase(t *testing.T, tc nestedLinearRadicalCase) {
	t.Helper()
	got, err := IntegrateStringWithParams(tc.expr, "x", tc.params)
	if err != nil {
		t.Fatalf("%s: error: %v", tc.expr, err)
	}
	if strings.TrimSpace(got) == "" || IsNoElementaryAnswerOutput(got) ||
		isNonElementaryOutputString(got) {
		t.Fatalf("%s: expected an elementary antiderivative, got %q", tc.expr, got)
	}
	sets := nestedLinearRadicalParamSets
	if len(tc.params) == 0 {
		sets = []map[string]complex128{{}}
	}
	tol := 1e-8
	if answerHasRootSum(got) {
		tol = 1e-6 // the root-sum evaluator differentiates by a central difference
	}
	for si, set := range sets {
		bound := map[string]complex128{}
		for _, p := range tc.params {
			bound[p] = set[p]
		}
		v, verr := verifyByComplexADAtRootSumAware(got, tc.expr, "x", bound, nestedLinearRadicalSampleXs)
		if verr != nil {
			t.Fatalf("%s: verifier error at parameter set %d: %v (answer %q)", tc.expr, si, verr, got)
		}
		if v.checked < 2 {
			t.Fatalf("%s: only %d sample(s) usable at parameter set %d (excluded %v); answer %q",
				tc.expr, v.checked, si, v.excluded, got)
		}
		if v.worst > tol {
			t.Fatalf("%s: the answer does not differentiate to the integrand at parameter set %d: worst relative error %.3g (> %.0e)\nanswer: %s",
				tc.expr, si, v.worst, tol, got)
		}
		t.Logf("%s: parameter set %d: %d samples checked, worst relative error %.3g", tc.expr, si, v.checked, v.worst)
		// Negative control: the same checker must reject the answer plus x.
		neg, nerr := verifyByComplexADAtRootSumAware("("+got+") + x", tc.expr, "x", bound, nestedLinearRadicalSampleXs)
		if nerr != nil {
			t.Fatalf("%s: negative-control verifier error: %v", tc.expr, nerr)
		}
		if neg.checked < 1 || neg.worst <= 1e-3 {
			t.Fatalf("%s: negative control not rejected (checked %d, worst %.3g): the verifier is vacuous", tc.expr, neg.checked, neg.worst)
		}
		t.Logf("%s: negative control (answer + x) rejected, worst %.3g", tc.expr, neg.worst)
	}
}

// TestNestedLinearRadicalEndToEnd runs every case through IntegrateStringWithParams under the
// process-isolated hang guard: before the route these either printed a false "Non-elementary
// integral" or hung in the exact core (1/(b*x^(1/2)+a*x)^(1/2)).
func TestNestedLinearRadicalEndToEnd(t *testing.T) {
	for _, tc := range nestedLinearRadicalCases {
		tc := tc
		t.Run(tc.expr, func(t *testing.T) {
			BLRunBounded(t, nestedLinearRadicalKey(tc), parallelLoadTimeout(120*time.Second))
		})
	}
}

// ---------------------------------------------------------------------------------------------
// Route-level checks
// ---------------------------------------------------------------------------------------------

func nestedLinearRadicalRouteOpts(params []string) *IntegrateOptions {
	opts := DefaultIntegrateOptions()
	opts.Params = append([]string(nil), params...)
	return opts
}

func init() {
	BLRegisterSubprocCase("nested-linear-radical-reparametrization/route-accepts", func(t *testing.T) {
		for _, tc := range []nestedLinearRadicalCase{
			{"sqrt(x+sqrt(x))", nil},
			{"sqrt(a+b*sqrt(x))/x", []string{"a", "b"}},
			{"1/(b*x^(1/2)+a*x)^(1/2)", []string{"a", "b"}},
		} {
			out, ok := integrateByLinearRadicalReparametrization(tc.expr, "x", nestedLinearRadicalRouteOpts(tc.params))
			if !ok || out == nil {
				t.Fatalf("%s: the nested route declined", tc.expr)
			}
			c := out.Certificate
			// Ferratica-6mvdk: sqrt(x+sqrt(x)) has its image integral shipped by an unreviewed
			// route on legacy theorem text (pending review), so the pullback is pending review as well:
			// the route still ACCEPTS it (Valid record), but Verified=false and the label says so. This
			// pin used to expect Verified=true / proved_elementary for it. The other two cases have a
			// verified image and keep both.
			wantPending := tc.expr == "sqrt(x+sqrt(x))"
			if c == nil || c.Engine != "linear-radical-reparametrization" || c.Method != "nested-linear-radical-reparametrization" || c.Verified == wantPending {
				t.Fatalf("%s: unexpected certificate (want pending review: %v) %+v", tc.expr, wantPending, c)
			}
			if c.Verification != nil && c.Verification.PendingReview != wantPending {
				t.Fatalf("%s: record PendingReview = %v, want %v: %+v", tc.expr, c.Verification.PendingReview, wantPending, c.Verification)
			}
			if c.Verification == nil || !c.Verification.Valid || c.Verification.IsSkipped() || strings.TrimSpace(c.Verification.Details) == "" {
				t.Fatalf("%s: the verification record must be valid, not skipped, and name its evidence: %+v", tc.expr, c.Verification)
			}
			for _, want := range []string{"Trager", "4lhz4"} {
				if !strings.Contains(c.Reason, want) {
					t.Fatalf("%s: reason must cite %q: %s", tc.expr, want, c.Reason)
				}
			}
			if strings.Contains(c.Reason, "p.134") {
				t.Fatalf("%s: a transcendental-tower page (Bronstein p.134) must not be cited for the algebraic case: %s", tc.expr, c.Reason)
			}
			wantSemantics := IntegrationSemanticProvedElementary
			if wantPending {
				wantSemantics = IntegrationSemanticElementaryPendingReview
			}
			if out.Status != IntegrationStatusSuccess || out.Semantics != wantSemantics {
				t.Fatalf("%s: status %q semantics %q, want %q", tc.expr, out.Status, out.Semantics, wantSemantics)
			}
			if strings.TrimSpace(out.Formatted) == "" || isNonElementaryOutputString(out.Formatted) || containsExposedInternalVar(out.Formatted, "x") {
				t.Fatalf("%s: bad answer %q", tc.expr, out.Formatted)
			}
		}
	})

	BLRegisterSubprocCase("nested-linear-radical-reparametrization/route-declines", func(t *testing.T) {
		declines := []nestedLinearRadicalCase{
			// (ii) purely algebraic and NOT nested: the existing routes keep these.
			{"sqrt(1+x)", nil},
			{"1/sqrt(a+b*x)", []string{"a", "b"}},
			{"sqrt(x)/(1+x)", nil},
			{"x^(1/3)/(1+x)", nil},
			// (iii) different innermost radicands: sqrt(1+x), and the x inside sqrt(1+sqrt(x)).
			{"sqrt(1+x)*sqrt(1+sqrt(x))", nil},
			{"sqrt(x)*sqrt(1+sqrt(x+1))", nil},
			// (iv) still nested after the pullback (sqrt(1+sqrt(1+y)) over y = sqrt(x)) is no longer a decline:
			// the route recurses while the nesting depth decreases (batch 09, TestB09NestedLinearRadicalRows).
			// innermost radicand not affine.
			{"sqrt(1+sqrt(x^2+1))", nil},
			// zero slope.
			{"sqrt(1+sqrt(0*x+1))", nil},
			// transcendental integrands keep the single-radicand gate: nested or two radicands decline.
			{"sin(sqrt(1+sqrt(x)))", nil},
			{"exp(x)/sqrt(x^2+1)", nil},
		}
		for _, tc := range declines {
			if out, ok := integrateByLinearRadicalReparametrization(tc.expr, "x", nestedLinearRadicalRouteOpts(tc.params)); ok {
				t.Fatalf("%s: route must decline, got %+v", tc.expr, out)
			}
		}
	})

	BLRegisterSubprocCase("nested-linear-radical-reparametrization/transcendental-unchanged", func(t *testing.T) {
		// (v) an existing transcendental-tower case keeps its route, its method and its acceptance.
		for _, expr := range []string{"exp(sqrt(x))", "exp(sqrt(2*x+1))/sqrt(2*x+1)"} {
			out, ok := integrateByLinearRadicalReparametrization(expr, "x", nestedLinearRadicalRouteOpts(nil))
			if !ok || out == nil {
				t.Fatalf("%s: the transcendental route declined", expr)
			}
			if out.Certificate == nil || out.Certificate.Method != "genus-zero-linear-radical-reparametrization" {
				t.Fatalf("%s: unexpected certificate %+v", expr, out.Certificate)
			}
			if out.Status != IntegrationStatusSuccess || isNonElementaryOutputString(out.Formatted) {
				t.Fatalf("%s: expected an elementary answer, got %q %q", expr, out.Status, out.Formatted)
			}
			if !verifyAntiderivativeNumeric(expr, out.Formatted, "x", nil) {
				t.Fatalf("%s: answer %q does not differentiate back", expr, out.Formatted)
			}
		}
	})
}

func TestNestedLinearRadicalRouteAccepts(t *testing.T) {
	BLRunBounded(t, "nested-linear-radical-reparametrization/route-accepts", parallelLoadTimeout(120*time.Second))
}

func TestNestedLinearRadicalRouteDeclines(t *testing.T) {
	BLRunBounded(t, "nested-linear-radical-reparametrization/route-declines", parallelLoadTimeout(120*time.Second))
}

func TestNestedLinearRadicalTranscendentalRouteUnchanged(t *testing.T) {
	BLRunBounded(t, "nested-linear-radical-reparametrization/transcendental-unchanged", parallelLoadTimeout(120*time.Second))
}

// TestCollectInnermostLinearRadicals pins the gate of the nested collector: what it accepts and
// reports (n, nested, radicand), and what it refuses.
func TestCollectInnermostLinearRadicals(t *testing.T) {
	type want struct {
		ok, nested bool
		n          int64
		radicand   string
	}
	cases := []struct {
		expr string
		want want
	}{
		{"sqrt(x+sqrt(x))", want{true, true, 2, "x"}},
		{"sqrt(a+b*sqrt(x))/x", want{true, true, 2, "x"}},
		{"x*sqrt(b*x^(2/3)+a*x)", want{true, true, 3, "x"}},
		{"sqrt(1+sqrt(2*x+3))", want{true, true, 2, "2*x + 3"}},
		// lcm of the innermost indices: sqrt(x) and x^(1/3) give n = 6.
		{"sqrt(x^(1/2)+x^(1/3))", want{true, true, 6, "x"}},
		// not nested: a single level of radicals.
		{"sqrt(1+x)", want{ok: false}},
		{"sqrt(x)+x^(1/3)", want{ok: false}},
		// different innermost radicands.
		{"sqrt(1+x)*sqrt(1+sqrt(x))", want{ok: false}},
		// not affine.
		{"sqrt(1+sqrt(x^2+1))", want{ok: false}},
		// zero slope.
		{"sqrt(1+sqrt(0*x+1))", want{ok: false}},
		// n = lcm(5, 7, 11) exceeds maxLinearRadicalReparametrizationIndex.
		{"sqrt(x^(1/5)+x^(1/7)+x^(1/11))", want{ok: false}},
	}
	for _, tc := range cases {
		parsed, errs := parser.Parse(tc.expr)
		if len(errs) > 0 || parsed == nil {
			t.Fatalf("%s: parse failed: %v", tc.expr, errs)
		}
		info, nested, ok := collectInnermostLinearRadicals(parsed, "x")
		if ok != tc.want.ok {
			t.Fatalf("%s: ok = %v, want %v", tc.expr, ok, tc.want.ok)
		}
		if !ok {
			continue
		}
		if nested != tc.want.nested || info.n != tc.want.n {
			t.Fatalf("%s: nested=%v n=%d, want nested=%v n=%d", tc.expr, nested, info.n, tc.want.nested, tc.want.n)
		}
		if got := formatExpr(info.radicand); got != tc.want.radicand {
			t.Fatalf("%s: radicand %q, want %q", tc.expr, got, tc.want.radicand)
		}
	}
}

// TestNestedImageAnswerEvidenceNeedsEvidence: the nested variant never ships an image answer that
// carries no evidence; a wrong answer with a missing or skipped record is not evidence, a verified
// certificate is.
func TestNestedImageAnswerEvidenceNeedsEvidence(t *testing.T) {
	const image = "2*x/sqrt(1+x)"
	wrong := &IntegrationOutcome{Status: IntegrationStatusSuccess, Formatted: "x^2"}
	if ev := nestedImageAnswerEvidence(image, "x", "x^2", wrong); ev != "" {
		t.Fatalf("a wrong answer with no record must carry no evidence, got %q", ev)
	}
	skipped := &IntegrationOutcome{
		Status: IntegrationStatusSuccess, Formatted: "x^2",
		Certificate: &IntegrationCertificate{Engine: "e", Method: "m", Verification: newSkipped("skipped: not checked")},
	}
	if ev := nestedImageAnswerEvidence(image, "x", "x^2", skipped); ev != "" {
		t.Fatalf("a skipped record must carry no evidence, got %q", ev)
	}
	if ev := nestedImageAnswerEvidence(image, "x", "x^2", nil); ev != "" {
		t.Fatalf("a nil outcome must carry no evidence, got %q", ev)
	}
	verified := &IntegrationOutcome{
		Status: IntegrationStatusSuccess, Formatted: "x^2",
		Certificate: &IntegrationCertificate{Engine: "e", Method: "m", Verified: true},
	}
	if ev := nestedImageAnswerEvidence(image, "x", "x^2", verified); ev == "" {
		t.Fatalf("a verified certificate must be evidence")
	}
	// A verified record does not make a special-function, residual or non-elementary image outcome
	// elementary.
	for _, mutate := range []func(o *IntegrationOutcome){
		func(o *IntegrationOutcome) { o.Semantics = IntegrationSemanticCertifiedSpecialFunction },
		func(o *IntegrationOutcome) { o.Semantics = IntegrationSemanticCertifiedAbelianIntegral },
		func(o *IntegrationOutcome) { o.Semantics = IntegrationSemanticUnsupportedSpecialFunction },
		func(o *IntegrationOutcome) { o.Semantics = IntegrationSemanticProvedNonElementary },
		func(o *IntegrationOutcome) { o.Semantics = IntegrationSemanticPartialResidual },
		func(o *IntegrationOutcome) { o.Status = IntegrationStatusPartial },
		func(o *IntegrationOutcome) { o.Status = IntegrationStatusNonElementary },
		func(o *IntegrationOutcome) { o.Status = IntegrationStatusTimeout },
	} {
		o := *verified
		mutate(&o)
		if ev := nestedImageAnswerEvidence(image, "x", "x^2", &o); ev != "" {
			t.Fatalf("an outcome with status %q and semantics %q must carry no evidence, got %q", o.Status, o.Semantics, ev)
		}
	}
}

// TestNestedImageAnswerEvidenceRootSumNumeric: the exact core classifies a root-sum answer whose
// in-field verification it skipped as Unsupported although it prints a formula. That answer carries
// evidence only through the numeric root-sum check, which accepts the right answer and rejects a
// perturbed one.
func TestNestedImageAnswerEvidenceRootSumNumeric(t *testing.T) {
	const image = "2*x/(b*x+a*x^2)^(1/2)"
	const right = "(2)*(sqrt(x^2*a + x*b)/a + Σ_{z: -4*a^3*z^2 + b^2 = 0} z*log((-2*z*a / x)*sqrt(x^2*a + x*b) + b))"
	const wrong = "(2)*(sqrt(x^2*a + x*b)/a + Σ_{z: -4*a^3*z^2 + b^2 = 0} z*log((-2*z*a / x)*sqrt(x^2*a + x*b) + 2*b))"
	mk := func(ans string) *IntegrationOutcome {
		return &IntegrationOutcome{
			Status: IntegrationStatusUnsupported, Semantics: IntegrationSemanticUnsupported, Formatted: ans,
			Certificate: &IntegrationCertificate{Engine: "service-heuristic", Method: "algebraic",
				Verification: newSkipped("skipped: algebraic sqrt/log display form")},
		}
	}
	if ev := nestedImageAnswerEvidence(image, "x", right, mk(right)); !strings.Contains(ev, "root-sum") {
		t.Fatalf("the correct root-sum answer must carry the numeric root-sum evidence, got %q", ev)
	}
	if ev := nestedImageAnswerEvidence(image, "x", wrong, mk(wrong)); ev != "" {
		t.Fatalf("a perturbed root-sum answer must carry no evidence, got %q", ev)
	}
}
