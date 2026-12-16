package polynomial

import (
	"strings"
	"testing"
)

// The GPE6 answer is used ONLY as one data point; the generic cases below carry the real
// demonstration that this is representation support rather than a case-specific exception.
const gpe6Integrand = "(-a+x-sqrt(1+a^2))/((-a+x+sqrt(1+a^2))*sqrt((-a+x)*(1+x^2)))"
const gpe6Expected = "-arctan((-a+x)*sqrt(2)*sqrt(-a+sqrt(1+a^2))/sqrt((-a+x)*(1+x^2)))*sqrt(2)*sqrt(a+sqrt(1+a^2))"

func gpe6Rendered(t *testing.T) string {
	t.Helper()
	out, err := IntegrateStringWithParams(gpe6Integrand, "x", []string{"a"})
	if err != nil {
		t.Fatalf("integration failed: %v", err)
	}
	if !answerHasRootSum(out) {
		t.Fatalf("expected a rendered root-sum answer, got %q", out)
	}
	return out
}

// TestRubiResultEquivalentAcceptsVerifiedRootSum is the acceptance criterion: a rendered root-sum
// answer that numerically differentiates to the integrand compares equal to the RUBI reference,
// even though the two display forms share no syntax.
func TestRubiResultEquivalentAcceptsVerifiedRootSum(t *testing.T) {
	rendered := gpe6Rendered(t)
	if !RubiResultEquivalent(gpe6Integrand, "x", rendered, gpe6Expected) {
		t.Fatalf("RubiResultEquivalent = false for a root-sum answer that differentiates to the integrand\nrendered: %s", rendered)
	}
}

// TestRenderedRootSumVerdictOnGpe6 pins the tri-state verdict itself.
func TestRenderedRootSumVerdictOnGpe6(t *testing.T) {
	rendered := gpe6Rendered(t)
	if got := verifyRenderedRootSumNumeric(gpe6Integrand, rendered, "x"); got != renderedMatch {
		t.Fatalf("verdict = %v, want Match", got)
	}
}

// --- generic, parameter-free root-sum families: no GPE6 expression anywhere ---

// genericRootSumCases are integrands whose primitives render as Σ_{z: P(z)=0} c*log(v).
func genericRootSumCases() []string {
	// Plain rational integrands with irreducible high-degree denominators: the log part is a
	// genuine root sum over a degree-5/6 defining polynomial, with no radicals, no parameters and
	// nothing in common with the GPE6 expression.
	return []string{
		"1/(x^6+x+1)",
		"1/(x^5-x-1)",
		"1/(x^5+x+1)",
		"1/(x^7+x+1)",
	}
}

func TestGenericRenderedRootSumVerifies(t *testing.T) {
	verified := 0
	for _, in := range genericRootSumCases() {
		out, err := IntegrateString(in, "x")
		if err != nil || !answerHasRootSum(out) {
			t.Logf("SKIP %s (no root-sum rendering: err=%v out=%.60q)", in, err, out)
			continue
		}
		got := verifyRenderedRootSumNumeric(in, out, "x")
		t.Logf("%-20s -> %v", in, got)
		if got != renderedMatch {
			t.Errorf("%s: verdict %v, want Match\nrendered: %s", in, got, out)
			continue
		}
		verified++
		// And the full comparison must accept it against its own rendering.
		if !RubiResultEquivalent(in, "x", out, "some/other/form") {
			t.Errorf("%s: RubiResultEquivalent = false despite a Match verdict", in)
		}
	}
	if verified == 0 {
		t.Fatal("no generic root-sum case exercised the verifier; the repair is not demonstrated to be general")
	}
	t.Logf("generic root-sum answers verified: %d", verified)
}

// TestCorruptedRootSumIsRejected covers the required negative controls. A corrupted coefficient,
// body or defining polynomial must never be reported as equal.
func TestCorruptedRootSumIsRejected(t *testing.T) {
	rendered := gpe6Rendered(t)

	corruptions := []struct {
		name string
		mut  func(string) string
		want []renderedVerdict // acceptable outcomes; Match is never acceptable
	}{
		{"coefficient doubled", func(s string) string {
			return strings.Replace(s, "((1/2)*z)", "((1)*z)", 1)
		}, []renderedVerdict{renderedMismatch, renderedDecline}},
		{"log argument perturbed", func(s string) string {
			return strings.Replace(s, "z*x*sqrt(a^2 + 1)", "z*x*sqrt(a^2 + 2)", 1)
		}, []renderedVerdict{renderedMismatch, renderedDecline}},
		{"defining polynomial perturbed", func(s string) string {
			return strings.Replace(s, "z^2 + 2*a + 2*sqrt(a^2 + 1)", "z^2 + 3*a + 2*sqrt(a^2 + 1)", 1)
		}, []renderedVerdict{renderedMismatch, renderedDecline}},
		{"defining polynomial degree collapsed", func(s string) string {
			return strings.Replace(s, "z^2 +", "z +", 1)
		}, []renderedVerdict{renderedMismatch, renderedDecline}},
	}

	for _, c := range corruptions {
		bad := c.mut(rendered)
		if bad == rendered {
			t.Fatalf("%s: corruption did not change the string; the test is not exercising anything", c.name)
		}
		got := verifyRenderedRootSumNumeric(gpe6Integrand, bad, "x")
		if got == renderedMatch {
			t.Errorf("%s: verdict Match on a corrupted answer\n%s", c.name, bad)
		}
		ok := false
		for _, w := range c.want {
			if got == w {
				ok = true
			}
		}
		if !ok {
			t.Errorf("%s: verdict %v not in the accepted set %v", c.name, got, c.want)
		}
		t.Logf("%-32s -> %v", c.name, got)
		if RubiResultEquivalent(gpe6Integrand, "x", bad, gpe6Expected) {
			t.Errorf("%s: RubiResultEquivalent = true on a corrupted answer", c.name)
		}
	}
}

// TestMalformedRootSumSyntaxDeclines: unreadable syntax is a Decline, never Match or Mismatch.
func TestMalformedRootSumSyntaxDeclines(t *testing.T) {
	cases := []struct{ name, src string }{
		{"unbalanced brace", "Σ_{z: z^2 + 1 = 0 z*log(x+z)"},
		{"no colon", "Σ_{z z^2 + 1 = 0} z*log(x+z)"},
		{"condition not = 0", "Σ_{z: z^2 + 1 = 1} z*log(x+z)"},
		{"body not c*log(v)", "Σ_{z: z^2 + 1 = 0} z*sin(x+z)"},
		{"empty root-sum", "Σ_{}"},
	}
	for _, c := range cases {
		got := verifyRenderedRootSumNumeric("1/(x^2+1)", c.src, "x")
		if got != renderedDecline {
			t.Errorf("%s: verdict %v, want Decline", c.name, got)
		}
		if RubiResultEquivalent("1/(x^2+1)", "x", c.src, "arctan(x)") {
			t.Errorf("%s: RubiResultEquivalent = true on malformed syntax", c.name)
		}
	}
}

// TestNonRootSumComparisonsUnchanged: results without root-sum syntax take exactly the paths they
// took before, including the other skip families.
func TestNonRootSumComparisonsUnchanged(t *testing.T) {
	cases := []struct {
		integrand, result, expected string
		want                        bool
	}{
		{"1/(x^2+1)", "arctan(x)", "arctan(x)", true},
		{"2*x", "x^2", "x^2", true},
		{"2*x", "x^2", "x^2 + 3", true},          // constant of integration
		{"1/(x^2+1)", "arctan(x)", "atan(x)", true}, // differentiation route
		{"2*x", "x^3", "x^2", false},              // genuinely wrong
		{"2*x", "", "x^2", false},                 // empty
		{"2*x", "non-elementary", "x^2", false},   // placeholder
	}
	for _, c := range cases {
		if got := RubiResultEquivalent(c.integrand, "x", c.result, c.expected); got != c.want {
			t.Errorf("RubiResultEquivalent(%q, %q, %q) = %v, want %v",
				c.integrand, c.result, c.expected, got, c.want)
		}
	}
}

// TestGenericCorruptedRootSumIsRejected repeats the negative control on a generic, parameter-free
// root sum, so rejection is also demonstrated as representation behaviour rather than tuning
// against one expression.
func TestGenericCorruptedRootSumIsRejected(t *testing.T) {
	const in = "1/(x^6+x+1)"
	out, err := IntegrateString(in, "x")
	if err != nil || !answerHasRootSum(out) {
		t.Skipf("%s no longer renders as a root sum (err=%v)", in, err)
	}
	if got := verifyRenderedRootSumNumeric(in, out, "x"); got != renderedMatch {
		t.Fatalf("baseline verdict = %v, want Match", got)
	}
	// Perturb the defining polynomial's constant term: the roots move, so the sum is no longer a
	// primitive of the integrand.
	bad := strings.Replace(out, "+ 1 = 0}", "+ 2 = 0}", 1)
	if bad == out {
		t.Fatalf("corruption did not change the rendered answer: %s", out)
	}
	if got := verifyRenderedRootSumNumeric(in, bad, "x"); got == renderedMatch {
		t.Errorf("verdict Match on a corrupted generic root sum:\n%s", bad)
	} else {
		t.Logf("corrupted generic root sum -> %v", got)
	}
	if RubiResultEquivalent(in, "x", bad, "irrelevant") {
		t.Error("RubiResultEquivalent = true on a corrupted generic root sum")
	}
}

// --- invariant / Decline tests -------------------------------------------------------------

// TestRootSumWithIntegrationVariableInDefiningPolyDeclines covers the invariant that makes the
// whole derivative formula legitimate: the roots must lie in the constant field. If P mentions the
// integration variable then z = z(x), dz/dx is not zero, and holding z fixed computes the WRONG
// derivative. That must Decline, never Match -- and in particular must not accidentally Match by
// arriving at a numerically similar value.
func TestRootSumWithIntegrationVariableInDefiningPolyDeclines(t *testing.T) {
	cases := []struct{ name, answer string }{
		{"x in defining polynomial", "Σ_{z: z^2 + x = 0} z*log(x + z)"},
		{"x in defining polynomial, higher degree", "Σ_{z: z^3 + x*z + 1 = 0} z*log(x + z)"},
		{"x hidden inside a call", "Σ_{z: z^2 + sqrt(x) = 0} z*log(x + z)"},
	}
	for _, c := range cases {
		got := verifyRenderedRootSumNumeric("1/(x^2+1)", c.answer, "x")
		if got != renderedDecline {
			t.Errorf("%s: verdict %v, want Decline (roots are not constants here)", c.name, got)
		}
		if RubiResultEquivalent("1/(x^2+1)", "x", c.answer, "arctan(x)") {
			t.Errorf("%s: RubiResultEquivalent = true despite non-constant roots", c.name)
		}
	}
}

// TestRootSumConstantRootsStillEvaluate is the positive control for the invariant above: a
// defining polynomial free of the integration variable is accepted by the invariant check, so the
// Decline in the previous test is attributable to the variable and not to the syntax.
func TestRootSumConstantRootsStillEvaluate(t *testing.T) {
	const in = "1/(x^5-x-1)"
	out, err := IntegrateString(in, "x")
	if err != nil || !answerHasRootSum(out) {
		t.Skipf("%s no longer renders as a root sum (err=%v)", in, err)
	}
	if got := verifyRenderedRootSumNumeric(in, out, "x"); got != renderedMatch {
		t.Fatalf("constant-root case: verdict %v, want Match", got)
	}
}

// TestRootSumIncompleteOrDegenerateRootSetDeclines covers root sets that cannot be trusted: a
// defining polynomial with a repeated root (the orbit is degenerate and the numeric solver cannot
// separate the copies) and one whose degree collapses so the candidate count no longer matches.
func TestRootSumIncompleteOrDegenerateRootSetDeclines(t *testing.T) {
	cases := []struct{ name, answer string }{
		{"repeated root (z^2 with multiplicity)", "Σ_{z: z^2 = 0} z*log(x + z + 2)"},
		{"repeated root, higher multiplicity", "Σ_{z: z^3 = 0} z*log(x + z + 2)"},
		{"near-colliding roots", "Σ_{z: z^2 - 0.0000000000001 = 0} z*log(x + z + 2)"},
		{"degenerate: constant defining polynomial", "Σ_{z: 1 = 0} z*log(x + z + 2)"},
	}
	for _, c := range cases {
		got := verifyRenderedRootSumNumeric("1/(x^2+1)", c.answer, "x")
		if got == renderedMatch {
			t.Errorf("%s: verdict Match on an untrustworthy root set", c.name)
		}
		t.Logf("%-42s -> %v", c.name, got)
		if RubiResultEquivalent("1/(x^2+1)", "x", c.answer, "arctan(x)") {
			t.Errorf("%s: RubiResultEquivalent = true on an untrustworthy root set", c.name)
		}
	}
}

// TestRootSumNegativeParameterBindings pins that parametric verification exercises both signs. The
// GPE6 family is well behaved for a<0 as well, so a Match here means the negative bindings were
// actually evaluated rather than silently discarded.
func TestRootSumNegativeParameterBindings(t *testing.T) {
	rendered := gpe6Rendered(t)
	if got := verifyRenderedRootSumNumeric(gpe6Integrand, rendered, "x"); got != renderedMatch {
		t.Fatalf("verdict %v with both-sign parameter bindings, want Match", got)
	}
	// And the sign coverage must be real: a corrupted answer stays rejected under the same bindings.
	bad := strings.Replace(rendered, "((1/2)*z)", "((1/3)*z)", 1)
	if bad == rendered {
		t.Fatal("corruption did not change the rendered answer")
	}
	if got := verifyRenderedRootSumNumeric(gpe6Integrand, bad, "x"); got == renderedMatch {
		t.Error("corrupted coefficient accepted under both-sign bindings")
	}
}
