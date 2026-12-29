package polynomial

import (
	"strings"
	"testing"
	"time"
)

func exactCoreForTest(t *testing.T, expr string) (*integrationExactCore, *IntegrateOptions) {
	t.Helper()
	opts := &IntegrateOptions{AllowSplit: true, AllowHeuristics: true, Verify: true}
	core, err := integrateExprExactCore(expr, "x", opts, nil)
	if err != nil || core == nil {
		t.Fatalf("integrateExprExactCore(%s): core %v, error %v", expr, core, err)
	}
	return core, opts
}

// Ferratica-11w7i. A second pass that returns no antiderivative does not remove the one the
// exact core verified: the core's answer comes back as public text, and it is an antiderivative.
func TestCertifiedCoreAnswerIsKeptWhenTheSecondPassHasNone(t *testing.T) {
	for _, expr := range []string{
		"x*exp(x)",
		"1/(x*log(x))",
		"exp(x)/(exp(x)+1)",
		"(2*x*exp(x^2)*log(x)+exp(x^2)/x)",
		"1/(1+tan(x)^2)",
	} {
		t.Run(expr, func(t *testing.T) {
			core, opts := exactCoreForTest(t, expr)
			if core.Result == nil || !core.Result.IsElementary || !core.Verification.Certifies() {
				t.Fatalf("the exact core did not verify an elementary answer for %s", expr)
			}
			for _, lost := range []string{"", "  ", "Non-elementary integral", UndecidedIntegralText} {
				text, ok := certifiedCoreAnswerFor(core, "x", opts, lost)
				if !ok {
					t.Fatalf("second pass returned %q: the core's answer was not kept", lost)
				}
				if containsExposedInternalVar(text, "x") || containsInternalServiceVar(text, core.Extensions, "x") {
					t.Fatalf("the kept answer names a generator of the tower: %s", text)
				}
				if ver := VerifyByDifferentiation(expr, text, "x"); !ver.Certifies() {
					t.Fatalf("the kept answer %s is not verified as an antiderivative of %s: %+v", text, expr, ver)
				}
			}
		})
	}
}

// exactCoreAnswerKeptStep is the trace step the service records when the rule acts.
const exactCoreAnswerKeptStep = "Exact core answer kept"

func traceHasStep(o *IntegrationOutcome, title string) bool {
	for _, e := range o.Trace {
		if e.Title == title {
			return true
		}
	}
	return false
}

// The wiring in the service. A second pass that ends with the sentinel, or with nothing, does not
// remove the answer the exact core verified: the service ships the core's answer and says so in the
// trace. Without the stub the second pass answers these rows itself and the rule does not act.
func TestServiceKeepsTheCoreAnswerWhenTheSecondPassEndsWithoutOne(t *testing.T) {
	// Rows the service sends to the second pass: some requests are answered before it.
	rows := []string{"x*exp(x)", "x^2*exp(x)", "exp(x)/(exp(x)+1)", "x*log(x)", "(2*x*exp(x^2)*log(x)+exp(x^2)/x)"}
	for _, expr := range rows {
		o, err := IntegrateExpr(expr, "x", nil)
		if err != nil || o == nil || o.Status != IntegrationStatusSuccess {
			t.Fatalf("%s: outcome %+v, error %v", expr, o, err)
		}
		if traceHasStep(o, exactCoreAnswerKeptStep) {
			t.Fatalf("%s: the rule acted although the second pass was not stubbed", expr)
		}
	}

	saved := secondPassAfterCore
	defer func() { secondPassAfterCore = saved }()
	for _, lost := range []string{"Non-elementary integral", ""} {
		calls := 0
		secondPassAfterCore = func(string, string, []string, bool, AlgebraicLogDisplayMode, time.Time, *integrationRouteWork, coreFinding, ...Tracer) (string, error) {
			calls++
			return lost, nil
		}
		exercised := 0
		for _, expr := range rows {
			before := calls
			o, err := IntegrateExpr(expr, "x", nil)
			if err != nil || o == nil {
				t.Fatalf("%s: outcome %v, error %v", expr, o, err)
			}
			if calls == before {
				t.Logf("%s: answered before the second pass", expr)
				continue
			}
			exercised++
			if o.Status != IntegrationStatusSuccess || isNonElementaryOutputString(o.Formatted) || strings.TrimSpace(o.Formatted) == "" {
				t.Fatalf("%s, second pass returned %q: want the core's answer, got %s: %q", expr, lost, o.Status, o.Formatted)
			}
			if !traceHasStep(o, exactCoreAnswerKeptStep) {
				t.Fatalf("%s, second pass returned %q: the trace has no step %q", expr, lost, exactCoreAnswerKeptStep)
			}
			if ver := VerifyByDifferentiation(expr, o.Formatted, "x"); !ver.Certifies() {
				t.Fatalf("%s: the shipped answer %s is not verified: %+v", expr, o.Formatted, ver)
			}
		}
		if exercised < 3 {
			t.Fatalf("second pass returned %q: only %d rows reached the second pass; the test needs three", lost, exercised)
		}
	}
}

// The rule replaces nothing the second pass did return.
func TestCertifiedCoreAnswerLeavesAnAnswerOfTheSecondPassAlone(t *testing.T) {
	core, opts := exactCoreForTest(t, "x*exp(x)")
	for _, answered := range []string{"(x - 1)*exp(x)", "x", "Ei(x)"} {
		if text, ok := certifiedCoreAnswerFor(core, "x", opts, answered); ok {
			t.Fatalf("second pass returned %q and the rule replaced it with %q", answered, text)
		}
	}
}

// It needs a verified elementary result: a decline, a result without a certifying record and a
// missing core give nothing, and neither does a text that names a generator of the tower.
func TestCertifiedCoreAnswerNeedsAVerifiedElementaryResult(t *testing.T) {
	const lost = "Non-elementary integral"
	if text, ok := certifiedCoreAnswerFor(nil, "x", &IntegrateOptions{}, lost); ok {
		t.Fatalf("no core, and the rule returned %q", text)
	}
	declined, opts := exactCoreForTest(t, "exp(x^2)")
	if declined.Result != nil && declined.Result.IsElementary {
		t.Fatal("exp(x^2) came back elementary")
	}
	if text, ok := certifiedCoreAnswerFor(declined, "x", opts, lost); ok {
		t.Fatalf("the core has no elementary answer, and the rule returned %q", text)
	}

	core, opts := exactCoreForTest(t, "x*exp(x)")
	if _, ok := certifiedCoreAnswerFor(core, "x", nil, lost); ok {
		t.Fatal("no options, and the rule returned an answer")
	}
	for name, record := range map[string]*VerificationResult{
		"no record":      nil,
		"skipped record": newSkipped("skipped: not checked"),
	} {
		unverified := *core
		unverified.Verification = record
		if text, ok := certifiedCoreAnswerFor(&unverified, "x", opts, lost); ok {
			t.Fatalf("%s, and the rule returned %q", name, text)
		}
	}

	text, ok := certifiedCoreAnswerFor(core, "x", opts, lost)
	if !ok || !strings.Contains(text, "exp") {
		t.Fatalf("want the core's answer in exp(x), got %q (%v)", text, ok)
	}
	named := *core
	named.Extensions = append(append([]FieldExtensionInfo(nil), core.Extensions...), FieldExtensionInfo{Var: "exp"})
	if leaked, ok := certifiedCoreAnswerFor(&named, "x", opts, lost); ok {
		t.Fatalf("the text names a generator of the tower, and the rule returned %q", leaked)
	}
}
