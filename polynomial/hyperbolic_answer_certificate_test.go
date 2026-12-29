package polynomial

import (
	"strings"
	"testing"
)

func integrateWithABForTest(t *testing.T, expr string, nested bool) *IntegrationOutcome {
	t.Helper()
	opts := DefaultIntegrateOptions()
	opts.Params = []string{"a", "b"}
	opts.nestedWork = nested
	outcome, err := IntegrateExpr(expr, "x", opts)
	if err != nil {
		t.Fatalf("IntegrateExpr(%s): %v", expr, err)
	}
	return outcome
}

// The first three were certified on main, where the core stopped with an error and the fallback
// through E = exp(u) answered; 6.7 lines 1032 and 1035 of the RUBI corpus are the first two. The last
// two were answered by the core on main, correct and labelled unsupported.
func TestHyperbolicRootSumAnswerOfTheCoreIsCertified(t *testing.T) {
	for _, expr := range []string{
		"sinh(x)^2/(a+b*sinh(2*x))",
		"cosh(x)^2/(a+b*cosh(2*x))",
		"cosh(x)/(a+b*cosh(2*x))",
		"1/(a+b*sinh(2*x))",
		"sinh(x)^2/(a+b*cosh(2*x))",
	} {
		t.Run(expr, func(t *testing.T) {
			o := integrateWithABForTest(t, expr, false)
			if !strings.Contains(o.Formatted, "Σ") {
				t.Fatalf("not a root sum, the row tests nothing: %s", o.Formatted)
			}
			if o.Status != IntegrationStatusSuccess || o.Semantics != IntegrationSemanticProvedElementary ||
				!o.Certificate.Verified || !o.Certificate.Verification.Certifies() {
				t.Fatalf("%s/%s verified=%v (%s)\nanswer: %s", o.Status, o.Semantics, o.Certificate.Verified,
					o.Certificate.Verification.Details, o.Formatted)
			}
		})
	}
}

// Only the printed answer to this integrand is certified: not a wrong one, not a record that says the
// check failed, and not the answer to a nested request.
func TestHyperbolicRootSumCertificateNeedsTheCheck(t *testing.T) {
	const expr = "1/(a+b*sinh(2*x))"
	answered := integrateWithABForTest(t, expr, true)
	if !answerHasRootSum(answered.Formatted) {
		t.Fatalf("not a root sum: %s", answered.Formatted)
	}
	// The tower ring certifies this root sum now (tower_ring_root_sum.go). The record it had before, a skipped
	// check, is what a sum over the roots of a polynomial of higher degree still has.
	withRecord := func(record *VerificationResult) *IntegrationOutcome {
		outcome, certificate := *answered, *answered.Certificate
		certificate.Verified, certificate.Verification = false, record
		outcome.Certificate = &certificate
		outcome.Status = classifyIntegrationOutcome(&outcome)
		outcome.Semantics = classifyIntegrationOutcomeSemantics(&outcome)
		return &outcome
	}
	nested := withRecord(newSkipped(rootSumDisplayFormSkipReason))
	if !outcomeIsUncertifiedCoreAnswer(nested) {
		t.Fatalf("an answer that was not checked is labelled %s/%s", nested.Status, nested.Semantics)
	}
	opts := DefaultIntegrateOptions()
	if got := certifyHyperbolicAnswer(expr, "x", opts, nested); got == nested || !got.Certificate.Verified {
		t.Fatalf("the correct answer was not certified: %s", nested.Formatted)
	}
	if nested.Certificate.Verified || nested.Status == IntegrationStatusSuccess {
		t.Fatal("the outcome passed in was changed")
	}
	inner := DefaultIntegrateOptions()
	inner.nestedWork = true
	if got := certifyHyperbolicAnswer(expr, "x", inner, nested); got != nested {
		t.Error("the answer to a nested request was relabelled")
	}

	for name, integrand := range map[string]string{
		"another integrand":   "2/(a+b*sinh(2*x))",
		"wrong sign of b":     "1/(a-b*sinh(2*x))",
		"no hyperbolic calls": "1/(a+b*(exp(2*x)-exp(-2*x))/2)",
	} {
		if got := certifyHyperbolicAnswer(integrand, "x", opts, nested); got != nested {
			t.Errorf("%s: certified for %s", name, integrand)
		}
	}
	inconclusive := withRecord(newInconclusive(nil, "for the test"))
	if got := certifyHyperbolicAnswer(expr, "x", opts, inconclusive); got != inconclusive {
		t.Error("a record that is not a skip was replaced")
	}
}

// Finite differences on the real axis are not a certificate. The check of the printed answer is one for
// a function of a hyperbolic call, unless a radical of x is in it.
func TestConsistentHyperbolicAnswerNeedsTheCheckAndNoRadical(t *testing.T) {
	answered := func(formatted string) *IntegrationOutcome {
		return &IntegrationOutcome{
			Formatted: formatted,
			Status:    IntegrationStatusSuccess,
			Certificate: &IntegrationCertificate{
				Engine:       "exact-core",
				Verification: newNumericallyConsistent("for the test"),
			},
		}
	}
	for _, tc := range []struct {
		name, integrand, answer string
		certified               bool
	}{
		{"correct", "(tan(cosh(x))^2+1)*sinh(x)", "tan(cosh(x))", true},
		{"wrong", "(tan(cosh(x))^2+1)*sinh(x)", "tan(cosh(x))^2", false},
		{"off by a term", "(tan(cosh(x))^2+1)*sinh(x)", "tan(cosh(x)) + x/1000", false},
		// The check cannot evaluate an unknown function and declines; only a match certifies.
		{"the check declines", "(tan(cosh(x))^2+1)*sinh(x)", "tan(cosh(x)) + 0*NoSuchFunction(x)", false},
		// The exact check decides these two, which the rendered check must leave alone.
		{"no function of a hyperbolic call", "(tan(exp(x))^2+1)*exp(x) + sinh(x)", "tan(exp(x)) + cosh(x)", true},
		{"radical in the answer", "cos(cosh(x))*sinh(x)", "sin(sqrt(cosh(x)^2))", false},
		{"radical in the integrand", "cos(cosh(x))*sinh(x)*sqrt(x)/sqrt(x)", "sin(cosh(x))", true},
		{"equal on half the plane", "cos(cosh(x))*sinh(x)*sqrt(x^2)/x", "sin(cosh(x))", false},
		{"root of a square in the answer", "sinh(x)+1", "cosh(x)+sqrt(x^2)", false},
		{"power of a square in the answer", "sinh(x)+3*x^2", "cosh(x)+(x^2)^(3/2)", false},
		{"root of an exponential", "sinh(x)+exp(x/2)/2", "cosh(x)+sqrt(exp(x))", false},
		{"cube root", "(cosh(2*x)+sinh(2*x))^(1/3)", "(3/2)*cbrt(cosh(2*x)+sinh(2*x))", true},
		{"cube root, wrong factor", "(cosh(2*x)+sinh(2*x))^(1/3)", "(2/3)*cbrt(cosh(2*x)+sinh(2*x))", false},
		{"root as a power", "cos(cosh(x))*sinh(x)", "sin((cosh(x)^3)^(1/3))", false},
	} {
		t.Run(tc.name, func(t *testing.T) {
			before := answered(tc.answer)
			after := certifyHyperbolicAnswer(tc.integrand, "x", DefaultIntegrateOptions(), before)
			if got := after.Certificate.Verified; got != tc.certified {
				t.Fatalf("verified = %v, want %v", got, tc.certified)
			}
			if !tc.certified && after != before {
				t.Error("the outcome was replaced")
			}
			if tc.certified && (after.Semantics != IntegrationSemanticProvedElementary || before.Certificate.Verified) {
				t.Errorf("semantics %s; input changed: %v", after.Semantics, before.Certificate.Verified)
			}
		})
	}
}

func TestHyperbolicRootSumRadicalGuard(t *testing.T) {
	const block = "Σ_{z: z^2 + 1/(4*a) = 0} z*log(x + 2*a*z)"
	for _, tc := range []struct {
		integrand, answer string
		eligible          bool
	}{
		{"cosh(x)+1/(x^2+a)", "sinh(x) + " + block, true},
		{"cosh(x)+sqrt(x)/(x^2+a)", "sinh(x) + " + block, false},
		{"cosh(x)+1/(x^2+a)", "sqrt(x) + " + block, false},
		{"cosh(x)+1/(x^2+a)", "Σ_{z: z^2 + 1 = 0} z*log(sqrt(x)+z)", false},
		{"cosh(x)+1/(x^2+a)", "Σ_{z: z^2 + 1 = 0} sqrt(x)*log(x+z)", false},
	} {
		o := &IntegrationOutcome{Formatted: tc.answer, Status: IntegrationStatusUnsupported, Certificate: &IntegrationCertificate{Engine: "exact-core", Verification: newSkipped("root sum")}}
		if got := hyperbolicAnswerAwaitsRenderedCheck(tc.integrand, "x", o); got != tc.eligible {
			t.Errorf("%s with %s: eligible = %v", tc.integrand, tc.answer, got)
		}
	}
}
