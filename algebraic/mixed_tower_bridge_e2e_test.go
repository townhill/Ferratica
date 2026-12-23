package algebraic_test

import (
	"strings"
	"testing"

	"ferratica/polynomial"
)

// Ferratica-6nbz4, end to end through the public API: a nested radical tower over a log or
// exp monomial reaches the mixed case as ONE curve over the monomial
// (polynomial/nested_tower_hook.go, algebraic/mixed_tower_bridge.go).
//
// Pinned here: that the hand-off happens, that what the stage certifies is reported verified, that the
// six targets of the bead are decided ON THE CURVE by the mixed case (TestNestedTowerTargets6nbz4),
// and that verdicts held before the stage are kept. The same targets, their variations and the
// non-elementary controls are pinned by verdict in polynomial/nested_radical_tower_e2e_test.go.

func nestedTowerIntegrate(t *testing.T, integrand string) *polynomial.IntegrationOutcome {
	t.Helper()
	out, err := polynomial.IntegrateExpr(integrand, "x", polynomial.DefaultIntegrateOptions())
	if err != nil || out == nil {
		t.Fatalf("IntegrateExpr(%s): outcome %v, error %v", integrand, out, err)
	}
	return out
}

// nestedTowerDerivative is d/dx primitive as the CLI's diff prints it (DiffPartialString): the chain
// rule applied to the expression as written, not brought over a common denominator. The form matters
// to the routes around the core: DifferentiateString's single fraction of the first three must-keep
// functions is undecided with and without this stage.
func nestedTowerDerivative(t *testing.T, primitive string) string {
	t.Helper()
	d, err := polynomial.DiffPartialString(primitive, []string{"x"})
	if err != nil || d.Text == "" {
		t.Fatalf("d/dx %s: %q, error %v", primitive, d.Text, err)
	}
	return d.Text
}

// nestedTowerTraceStep returns the first trace step with one of the titles whose text contains want.
func nestedTowerTraceStep(out *polynomial.IntegrationOutcome, want string, titles ...string) (polynomial.IntegrationTraceEntry, bool) {
	for _, e := range out.Trace {
		for _, title := range titles {
			if e.Title == title && strings.Contains(e.Description+" "+e.Formula+" "+e.Message, want) {
				return e, true
			}
		}
	}
	return polynomial.IntegrationTraceEntry{}, false
}

func nestedTowerHasSection(out *polynomial.IntegrationOutcome, title string) bool {
	for _, e := range out.Trace {
		if e.Type == polynomial.IntegrationTraceSectionStart && e.Title == title {
			return true
		}
	}
	return false
}

func nestedTowerRequireVerifiedAntiderivative(t *testing.T, out *polynomial.IntegrationOutcome) {
	t.Helper()
	if out.Status != polynomial.IntegrationStatusSuccess || out.Semantics != polynomial.IntegrationSemanticProvedElementary ||
		!polynomial.AnswerVerified(out) {
		verdict, _ := polynomial.OutcomeVerificationVerdict(out)
		t.Fatalf("want a verified elementary antiderivative, got status %v, semantics %v, verification %q, answer %q",
			out.Status, out.Semantics, verdict, out.Formatted)
	}
}

// The hand-off fires through the public API: the trace records the re-presentation with its curve F
// and the generator identities, and the mixed case runs on that curve. No verdict is asserted.
func TestNestedTowerHookFiresThroughPublicAPI6nbz4(t *testing.T) {
	for _, tc := range []struct {
		integrand string
		kind      string // of the monomial
		curve     string // F with %s for the generator, as the trace prints it
		identity  string
	}{
		{"1/((log(x)-1)*sqrt(x+sqrt(x+log(x))))", "logarithmic", "y4^4 - 2*x*y4^2 - t1 + x^2 - x", "y2 = y4^2 - x"},
		{"1/((exp(x)-1)*sqrt(x+sqrt(x+exp(x))))", "exponential", "y4^4 - 2*x*y4^2 - t1 + x^2 - x", "y2 = y4^2 - x"},
	} {
		t.Run(tc.integrand, func(t *testing.T) {
			out := nestedTowerIntegrate(t, tc.integrand)
			step, ok := nestedTowerTraceStep(out, "ONE curve over the "+tc.kind+" monomial", "Nested tower re-presentation")
			if !ok {
				t.Fatalf("no re-presentation step in the trace (%d entries)", len(out.Trace))
			}
			if !strings.Contains(step.Formula, "F = "+tc.curve) || !strings.Contains(step.Formula, tc.identity) {
				t.Fatalf("re-presentation step does not carry the curve and the identities: %q", step.Formula)
			}
			if !nestedTowerHasSection(out, "Mixed case on the re-presented tower (Bronstein 1990)") {
				t.Fatalf("the mixed case did not run on the re-presented curve")
			}
			if _, ok := nestedTowerTraceStep(out, tc.curve, "Curve model"); !ok {
				t.Fatalf("the mixed case's curve model is not F")
			}
			// Whatever the outcome, it is not a non-elementary verdict from a declined stage.
			if out.Semantics == polynomial.IntegrationSemanticProvedNonElementary {
				if _, proved := nestedTowerTraceStep(out, "proved on", "Verdict on the tower"); !proved {
					t.Fatalf("a non-elementary verdict without the tower's proof step: %q", out.Formatted)
				}
			}
		})
	}
}

// The six targets of the bead. With y2^2 = x + theta and y3^2 = x + y2, targets 1 and 2 are
// d/dx log((y3 - x)/(y3 + x)) written as one fraction; targets 3 to 6 are the CLI's derivative of the
// named primitive. Each is decided on the re-presented curve by the mixed case (the trace has the
// transport step, which only an antiderivative verified on the curve gets), is reported verified, and
// its printed answer differentiates back to the integrand at complex points off the cuts, which is
// independent of the engine's own certificate. Target 5's curve has degree 6: the stage takes it ahead
// of the wrapper's compositum hang guard.
func TestNestedTowerTargets6nbz4(t *testing.T) {
	for _, tc := range []struct {
		name      string
		integrand string // given directly, or
		primitive string // the CLI's derivative of this
	}{
		{name: "1 log quotient over log as one fraction",
			integrand: "(x*(1+(1+1/x)/(2*sqrt(x+log(x))))-2*(x+sqrt(x+log(x))))/(sqrt(x+sqrt(x+log(x)))*(x+sqrt(x+log(x))-x^2))"},
		{name: "2 log quotient over exp as one fraction",
			integrand: "(x*(1+(1+exp(x))/(2*sqrt(x+exp(x))))-2*(x+sqrt(x+exp(x))))/(sqrt(x+sqrt(x+exp(x)))*(x+sqrt(x+exp(x))-x^2))"},
		{name: "3 log quotient over log",
			primitive: "log((sqrt(x+sqrt(x+log(x)))-x)/(sqrt(x+sqrt(x+log(x)))+x))"},
		{name: "4 algebraic part and log quotient over a cube of log",
			primitive: "x*sqrt(x+sqrt(x+log(x)^3))+log((sqrt(x+sqrt(x+log(x)^3))-x)/(sqrt(x+sqrt(x+log(x)^3))+x))"},
		{name: "5 cube root over a square root",
			primitive: "x*(x+sqrt(x+log(x)))^(1/3)+log((x+sqrt(x+log(x)))^(1/3)-1)"},
		{name: "6 two monomials",
			primitive: "log((sqrt(exp(x)+sqrt(x+log(x)))-x)/(sqrt(exp(x)+sqrt(x+log(x)))+x))"},
	} {
		t.Run(tc.name, func(t *testing.T) {
			integrand := tc.integrand
			if tc.primitive != "" {
				integrand = nestedTowerDerivative(t, tc.primitive)
			}
			out := nestedTowerIntegrate(t, integrand)
			nestedTowerRequireVerifiedAntiderivative(t, out)
			if !nestedTowerHasSection(out, "Mixed case on the re-presented tower (Bronstein 1990)") {
				t.Fatalf("the mixed case did not run on the re-presented curve")
			}
			if _, ok := nestedTowerTraceStep(out, "written in the tower's own generators", "Transport to the tower"); !ok {
				t.Fatalf("the answer was not decided on the re-presented curve")
			}
			assertRenderedPrimitive(t, integrand, out.Formatted, nestedTowerSamples, 1e-8)
		})
	}
}

// The bead's two non-elementary controls and a cube-root sibling (degree 6, ahead of the hang guard).
// The verdict is proved on the curve: the trace has the tower's verdict step, and the reason names the
// criterion (Bronstein 1990, Prop 2.9) and that F is irreducible, without which the criterion, a
// theorem about a field, would not apply.
func TestNestedTowerNonElementaryControls6nbz4(t *testing.T) {
	for _, integrand := range []string{
		"1/((log(x)-1)*sqrt(x+sqrt(x+log(x))))",
		"1/((exp(x)-1)*sqrt(x+sqrt(x+exp(x))))",
		"1/((log(x)-1)*(x+sqrt(x+log(x)))^(1/3))",
	} {
		t.Run(integrand, func(t *testing.T) {
			out := nestedTowerIntegrate(t, integrand)
			if out.Semantics != polynomial.IntegrationSemanticProvedNonElementary {
				t.Fatalf("semantics %v, want a proved non-elementary verdict; answer %q", out.Semantics, out.Formatted)
			}
			step, ok := nestedTowerTraceStep(out, "proved on", "Verdict on the tower")
			if !ok {
				t.Fatalf("a non-elementary verdict without the tower's proof step")
			}
			for _, want := range []string{"Bronstein 1990 Prop 2.9", "irreducible over"} {
				if !strings.Contains(step.Formula, want) {
					t.Fatalf("the proof step does not carry %q: %s", want, step.Formula)
				}
			}
		})
	}
}

// Out of scope for the re-presentation: a nested radical with no monomial under it. The mixed case
// never runs on it and the answer is what it was (the declines themselves, with their reasons, are
// pinned by the unit tests in polynomial/nested_tower_representation_test.go).
func TestNestedTowerHookDeclinesWithoutMonomial6nbz4(t *testing.T) {
	out := nestedTowerIntegrate(t, "x*sqrt(1+sqrt(x))")
	if nestedTowerHasSection(out, "Mixed case on the re-presented tower (Bronstein 1990)") {
		t.Fatalf("the mixed case ran on a tower with no monomial")
	}
	nestedTowerRequireVerifiedAntiderivative(t, out)
}

// Three nested square roots (one curve of degree 8) are in the re-presentation's scope, but the
// wrapper's compositum hang guard returns before the stage. The guard is silent, so the stage's step
// says so: the trace names the guard, says the tower itself is in scope, and the request stays
// undecided, never non-elementary.
func TestNestedTowerHangGuardIsNamedInTrace6nbz4(t *testing.T) {
	out := nestedTowerIntegrate(t, "sqrt(x+sqrt(x+sqrt(x+log(x))))")
	step, ok := nestedTowerTraceStep(out, "compositum hang guard", "Nested tower re-presentation")
	if !ok {
		t.Fatalf("the trace does not say that the hang guard kept the tower out of the stage")
	}
	for _, want := range []string{"was not reached", "scope test accepts this tower (one curve of degree 8", "not a statement about the integral"} {
		if !strings.Contains(step.Description, want) {
			t.Fatalf("the step does not say %q: %s", want, step.Description)
		}
	}
	if nestedTowerHasSection(out, "Mixed case on the re-presented tower (Bronstein 1990)") {
		t.Fatalf("the mixed case ran behind the hang guard")
	}
	if out.Status == polynomial.IntegrationStatusNonElementary || out.Semantics == polynomial.IntegrationSemanticProvedNonElementary {
		t.Fatalf("a guard decline was reported as a proof: status %v, semantics %v", out.Status, out.Semantics)
	}
}

// What this stage decides: derivatives of functions of the tower with no new logarithm. Hermite
// reduction on the curve integrates them, the result is verified there by exact differentiation, and
// the answer comes back in the tower's own radicals. Before this stage the same answers were found by
// the parallel Risch ansatz and reported unverified.
func TestNestedTowerDecidesDerivativesOfTowerFunctions6nbz4(t *testing.T) {
	for _, primitive := range []string{
		"x*sqrt(x+sqrt(x+log(x)))",
		"x^2*sqrt(1+sqrt(x+exp(x)))",
		"sqrt(x+log(x))*sqrt(x+sqrt(x+log(x)))",
		"x/sqrt(x+sqrt(x+exp(x)))",
		// Towers whose curve is a pure radical, Y^4 = x^2*(x + theta): the drivers' radical path.
		// These are the elementary siblings of TestNestedTowerRadicalCurveVerdicts6nbz4.
		"x*sqrt(x*sqrt(x+log(x)))",
		"x*sqrt(x*sqrt(x+exp(x)))",
		"sqrt(x*sqrt(x+log(x)))/x",
	} {
		t.Run(primitive, func(t *testing.T) {
			integrand := nestedTowerDerivative(t, primitive)
			out := nestedTowerIntegrate(t, integrand)
			nestedTowerRequireVerifiedAntiderivative(t, out)
			// The certificate is this stage's: verified on the curve, transported to the tower, and
			// reported by the service as such.
			if _, ok := nestedTowerTraceStep(out, "written in the tower's own generators", "Transport to the tower"); !ok {
				t.Fatalf("the answer was not decided on the re-presented curve")
			}
			if details := out.Certificate.Verification.Details; !strings.Contains(details, "nested radical tower over a log or exp monomial") {
				t.Fatalf("verification record does not name the route: %q", details)
			}
			// Independent of the engine's own certificate: the printed answer differentiates back to
			// the integrand at complex points with Re x > 1, away from the cuts of log and sqrt.
			assertRenderedPrimitive(t, integrand, out.Formatted, nestedTowerSamples, 1e-8)
		})
	}
}

// nestedTowerSamples have Re x > 1, so log(x), x + log(x), x + exp(x) and the nested radicands stay
// off the negative real axis.
var nestedTowerSamples = []complex128{
	complex(1.7, 0.3), complex(2.3, -0.4), complex(3.1, 0.6), complex(1.4, -0.2), complex(2.8, 0.9), complex(3.6, -0.7),
}

// The reducible control: y2^2 = log(x), y3^2 = (x + y2)^2, so the tower is not a field. The answer is
// the one returned before this stage; it is now certified by exact differentiation in the tower RING
// (equivalently on the curve, whose F is squarefree and reducible), hence on both components, and the
// trace reports the tower as reducible with the witness.
func TestNestedTowerReducibleControlIsVerified6nbz4(t *testing.T) {
	const integrand = "sqrt(x^2+log(x)+2*x*sqrt(log(x)))/x"
	out := nestedTowerIntegrate(t, integrand)
	nestedTowerRequireVerifiedAntiderivative(t, out)
	// Whichever stage certified it (the curve's own exact check, or the tower-ring check of the
	// existing call's result), the certificate's step says that the tower is not a field.
	step, ok := nestedTowerTraceStep(out, "REDUCIBLE", "Transport to the tower", "Tower-ring certificate")
	if !ok {
		t.Fatalf("no certificate step naming the tower reducible in the trace")
	}
	if !strings.Contains(step.Description, "checked by multiplying the factors out") || !strings.Contains(step.Description, "hence in every one of them") {
		t.Fatalf("the reducibility is not reported with its witness: %q", step.Description)
	}
	assertRenderedPrimitive(t, integrand, out.Formatted, nestedTowerSamples, 1e-8)
	// The same answer as before the certificate: ((2/3)*y2^3 + x)*y3/(y2 + x) in the builder's form.
	text, err := polynomial.IntegrateString(integrand, "x")
	const want = "(((2/3)*log(x)^2 + (-2/3)*sqrt(log(x))*x*log(x) - x^2 + sqrt(log(x))*x)*sqrt(log(x) + x^2 + 2*sqrt(log(x))*x))/(log(x) - x^2)"
	if err != nil || text != want {
		t.Fatalf("answer changed: %q (err %v), want %q", text, err, want)
	}
}

// Verdicts held before this stage and kept by it: each integrand is the derivative of the named
// function as the CLI's diff prints it (or is given directly), and each is still integrated and
// verified. On the first three the mixed case declines on the re-presented curve and the existing
// routes answer as before.
func TestNestedTowerMustKeepVerdicts6nbz4(t *testing.T) {
	for _, tc := range []struct {
		name      string
		primitive string // "" when integrand is given directly
		integrand string
	}{
		{name: "log quotient over exp", primitive: "log((sqrt(x+sqrt(x+exp(x)))-x)/(sqrt(x+sqrt(x+exp(x)))+x))"},
		{name: "triple-nested log quotient over exp", primitive: "log((sqrt(x+sqrt(x+sqrt(x+exp(x))))-x)/(sqrt(x+sqrt(x+sqrt(x+exp(x))))+x))"},
		{name: "log of a tower element", primitive: "log(x+sqrt(x+sqrt(x+exp(x))))"},
		{name: "nested radical over parameters", integrand: "1/(b*x^(1/2)+a*x)^(1/2)"},
	} {
		t.Run(tc.name, func(t *testing.T) {
			integrand := tc.integrand
			if tc.primitive != "" {
				integrand = nestedTowerDerivative(t, tc.primitive)
			}
			nestedTowerRequireVerifiedAntiderivative(t, nestedTowerIntegrate(t, integrand))
		})
	}
}

// Antiderivatives with a NEW logarithm, over towers whose curve is a radical: the drivers' log part
// finds the logarithm on the curve, and its argument is transported back with the rest. The printed
// answer is checked by differentiation at complex points, which does not go through the transport.
// Before this stage the same answers were reported unverified. (Over a general curve the log part of
// the drivers still declines, and such integrands keep the answer and the status they had.)
func TestNestedTowerDecidesLogarithmsOnRadicalCurves6nbz4(t *testing.T) {
	for _, primitive := range []string{
		"x*sqrt(x*sqrt(x+log(x))) + log(x+sqrt(x*sqrt(x+log(x))))",
		"sqrt(x*sqrt(x+exp(x))) + log(1+sqrt(x*sqrt(x+exp(x))))",
		"x + log(sqrt(x+log(x))+sqrt(x*sqrt(x+log(x))))",
		"x*sqrt(x*sqrt(x+log(x))) + 3*log(x^2+sqrt(x+log(x)))",
	} {
		t.Run(primitive, func(t *testing.T) {
			integrand := nestedTowerDerivative(t, primitive)
			out := nestedTowerIntegrate(t, integrand)
			nestedTowerRequireVerifiedAntiderivative(t, out)
			if _, ok := nestedTowerTraceStep(out, "written in the tower's own generators", "Transport to the tower"); !ok {
				t.Fatalf("the answer was not decided on the re-presented curve")
			}
			if !strings.Contains(out.Formatted, "log(") {
				t.Fatalf("the answer has no logarithm: %q", out.Formatted)
			}
			assertRenderedPrimitive(t, integrand, out.Formatted, nestedTowerSamples, 1e-8)
		})
	}
}

// nestedTowerReason is the proof text of a proved non-elementary outcome, and fails the test for any
// other outcome.
func nestedTowerReason(t *testing.T, integrand string, out *polynomial.IntegrationOutcome) string {
	t.Helper()
	if out.Status != polynomial.IntegrationStatusNonElementary || out.Semantics != polynomial.IntegrationSemanticProvedNonElementary ||
		out.Certificate == nil || strings.TrimSpace(out.Certificate.Reason) == "" {
		t.Fatalf("%s: want a proved non-elementary verdict with its reason, got status %v, semantics %v: %q", integrand, out.Status, out.Semantics, out.Formatted)
	}
	return out.Certificate.Reason
}

// A nested tower can be a RADICAL curve: sqrt(x*sqrt(x+log(x))) is Y with Y^4 = x^2*(x + theta). The
// mixed case's radical path then proves integrals over it non-elementary, and the verdict is passed
// on because F is certified irreducible. Each nested integrand is checked against the same function
// written with ONE radical, which never reaches this stage: both must be proved, by the same proof
// (the nested reason is the single-radical reason followed by the re-presentation). Before this stage
// the nested forms were undecided.
//
// First row by hand: with Y^4 = x^2*(x + t), t = log(x), DY/Y = (2*t + 3*x + 1)/(4*x*(t + x)), and
// INT Y = B*Y needs B' + (DY/Y)*B = 1 in Q(x)(t). A pole of B at t + x would have order 1/4, so B is
// a polynomial in t; its leading coefficient b has b' + b/(2*x) = 0 unless deg B = 0, and a constant
// degree leaves b*(x + 1)/(4*x) = 0 against b' + b/(2*x) = 1. No solution.
func TestNestedTowerRadicalCurveVerdicts6nbz4(t *testing.T) {
	for _, tc := range []struct{ nested, single, curve string }{
		{"sqrt(x*sqrt(x+log(x)))", "(x^2*(x+log(x)))^(1/4)", "y4^4 - x^2*t1 - x^3"},
		{"x*sqrt(x*sqrt(x+log(x)))", "x*(x^2*(x+log(x)))^(1/4)", "y4^4 - x^2*t1 - x^3"},
		{"1/sqrt(x*sqrt(x+log(x)))", "1/(x^2*(x+log(x)))^(1/4)", "y4^4 - x^2*t1 - x^3"},
		{"sqrt(x*sqrt(x+exp(x)))", "(x^2*(x+exp(x)))^(1/4)", "y4^4 - x^2*t1 - x^3"},
		{"sqrt(log(x)*sqrt(x+log(x)))", "(log(x)^2*(x+log(x)))^(1/4)", "y4^4 - t1^3 - x*t1^2"},
		{"sqrt(x*sqrt(x+log(x)^2))", "(x^2*(x+log(x)^2))^(1/4)", "y4^4 - x^2*t1^2 - x^3"},
	} {
		t.Run(tc.nested, func(t *testing.T) {
			nested := nestedTowerIntegrate(t, tc.nested)
			reason := nestedTowerReason(t, tc.nested, nested)
			if _, ok := nestedTowerTraceStep(nested, "F = "+tc.curve, "Nested tower re-presentation"); !ok {
				t.Fatalf("the tower was not re-presented as the curve %s", tc.curve)
			}
			if _, ok := nestedTowerTraceStep(nested, "the same differential field", "Verdict on the tower"); !ok {
				t.Fatalf("the verdict was not proved on the re-presented curve")
			}
			single := nestedTowerIntegrate(t, tc.single)
			if nestedTowerHasSection(single, "Mixed case on the re-presented tower (Bronstein 1990)") {
				t.Fatalf("%s reached the nested-tower stage, so it is not an independent presentation", tc.single)
			}
			want := nestedTowerReason(t, tc.single, single)
			if !strings.HasPrefix(reason, want+"; proved on the tower ") || !strings.Contains(reason, "F = "+tc.curve) {
				t.Fatalf("the nested proof is not the single-radical proof on the re-presented curve:\n nested: %s\n single: %s", reason, want)
			}
		})
	}
}

// A verdict the stage cannot stand behind is withheld, and the request ends as it did before
// (undecided), never as a proof.
//
//   - Two monomials: theta = log(log(x)) is not the first generator over Q(x), so F is not certified
//     irreducible here and the tower is not known to be a field.
//   - Builder constants: log(x^2) - 2*log(x) is 0 for Re x > 0 (Corless-Jeffrey 1996, eq. 5), so each
//     integrand below is there the exact derivative of its first term's primitive. The mixed case, which
//     takes the constant for an indeterminate, reported a proof on these (measured before the rule for
//     builder constants was added). The stage now declines an integrand with any constant symbol before
//     the curve call (CLAUDE.md §7 override, nestedTowerConstantSymbols in the polynomial package), and
//     the rule for builder constants stands behind that.
func TestNestedTowerVerdictWithheld6nbz4(t *testing.T) {
	withConstant := func(primitive, term string) string {
		return nestedTowerDerivative(t, primitive) + " + " + term
	}
	for _, tc := range []struct{ name, integrand, step, says, why string }{
		{"two monomials", "sqrt(x*sqrt(x+log(log(x))))",
			"Mixed case declined", "verdict is withheld", "F was not certified irreducible here"},
		{"log(x^2) - 2*log(x)", withConstant("x*sqrt(x*sqrt(x+log(x)))", "(log(x^2)-2*log(x))*sqrt(x*sqrt(x+log(x)))"),
			"Nested tower re-presentation", "the stage does not act", "carries the constant symbol(s)"},
		{"log(x^3) - 3*log(x)", withConstant("x*sqrt(x*sqrt(x+log(x)))", "(log(x^3)-3*log(x))*sqrt(x*sqrt(x+log(x)))"),
			"Nested tower re-presentation", "the stage does not act", "carries the constant symbol(s)"},
		{"constant times another power", withConstant("x*sqrt(x*sqrt(x+log(x)))", "(log(x^2)-2*log(x))/sqrt(x*sqrt(x+log(x)))"),
			"Nested tower re-presentation", "the stage does not act", "carries the constant symbol(s)"},
	} {
		t.Run(tc.name, func(t *testing.T) {
			out := nestedTowerIntegrate(t, tc.integrand)
			if out.Status == polynomial.IntegrationStatusNonElementary || out.Semantics == polynomial.IntegrationSemanticProvedNonElementary {
				t.Fatalf("%s was reported non-elementary: %q", tc.integrand, out.Formatted)
			}
			if _, ok := nestedTowerTraceStep(out, tc.says, tc.step); !ok {
				t.Fatalf("the trace does not say %q (step %q)", tc.says, tc.step)
			}
			if _, ok := nestedTowerTraceStep(out, tc.why, tc.step); !ok {
				t.Fatalf("the decline does not give its reason %q", tc.why)
			}
		})
	}
}
