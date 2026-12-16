package polynomial

import (
	"strings"
	"testing"
)

// After a proof by the logarithmic mixed case (Bronstein 1990, Part 2; algebraic/mixed_log_case.go),
// the special-function routes that decline after a core proof still answer (user decision of
// 2026-12-11, Ferratica-pasar). The mixed case proves the √(log) family non-elementary, and
// these routes answer it in erf/erfi or incomplete Gamma functions, certified against the integrand:
// the answer agrees with the proof. Older proofs keep blocking them.

func TestOutcomeProofBlocksSpecialAnswers(t *testing.T) {
	const reason = MixedLogCaseProofPrefix + ": algebraic part: ..."
	proved := func(mixed bool, reported, recorded string) *IntegrationOutcome {
		return &IntegrationOutcome{
			Status:      IntegrationStatusNonElementary,
			Certificate: &IntegrationCertificate{Engine: "exact-core", Reason: reported},
			ExactResult: &IntegrationResult{NonElementaryReason: recorded, NonElementaryByMixedLogCase: mixed},
		}
	}
	cases := []struct {
		name string
		o    *IntegrationOutcome
		want bool
	}{
		{"no outcome", nil, false},
		{"a decline", &IntegrationOutcome{Status: IntegrationStatusUnsupported, Formatted: UndecidedIntegralText}, false},
		{"an older proof", proved(false, reason, reason), true},
		{"the mixed case's proof", proved(true, reason, reason), false},
		{"the mark beside another reported proof", proved(true, "residue criterion", reason), true},
		{"the mark beside another recorded proof", proved(true, reason, "residue criterion"), true},
		{"the reason with aliases restored", proved(true, MixedLogCaseProofPrefix+": n*e*b", MixedLogCaseProofPrefix+": n*ee*b"), false},
		{"the mark with no recorded reason", proved(true, "", ""), true},
		{"a proof with no exact result", &IntegrationOutcome{Status: IntegrationStatusNonElementary,
			Certificate: &IntegrationCertificate{Reason: reason}}, true},
	}
	for _, c := range cases {
		if got := outcomeProofBlocksSpecialAnswers(c.o); got != c.want {
			t.Errorf("%s: outcomeProofBlocksSpecialAnswers = %v, want %v", c.name, got, c.want)
		}
	}
}

// TestSpecialAnswersFollowMixedLogCaseProof: without the heuristic routes the core's outcome is the
// mixed case's proof; with them, the route that answered the row before the mixed case existed
// answers it again (RUBI 3.1/3.3 rows; each was PASS before and NONELEMENTARY without the decision).
func TestSpecialAnswersFollowMixedLogCaseProof(t *testing.T) {
	for _, c := range []struct {
		integrand, params, method string
	}{
		{"x^3*sqrt(log(a*x^n))", "a,n", logChartMethod},
		{"1/(x^2*sqrt(log(a*x^n)))", "a,n", logChartMethod},
		{"(f+g*x)/sqrt(a+b*log(c*(d+e*x)^n))", "a,b,c,d,e,f,g,n", logChartMethod},
		{"log(x)/sqrt(a+b*log(x))", "a,b", "derivative-divides"},
		{"(A+B*log(x))/sqrt(a-b*log(x))", "A,B,a,b", "derivative-divides"},
		{"(a+b*log(c*x^n))^(1/2)", "a,b,c,n", "exp-gamma"},
	} {
		t.Run(strings.ReplaceAll(c.integrand, "/", "|"), func(t *testing.T) {
			params := strings.Split(c.params, ",")
			core, err := IntegrateExpr(c.integrand, "x", &IntegrateOptions{Params: params, Verify: true})
			if err != nil {
				t.Fatal(err)
			}
			if !outcomeProvesNonElementary(core) || core.ExactResult == nil || !core.ExactResult.NonElementaryByMixedLogCase ||
				!strings.Contains(core.Certificate.Reason, "logarithmic mixed case") {
				t.Fatalf("the core's outcome is not the mixed case's proof: status %q, certificate %+v", core.Status, core.Certificate)
			}
			if outcomeProofBlocksSpecialAnswers(core) {
				t.Fatalf("the mixed case's proof blocks the special-function routes")
			}
			out, err := IntegrateExpr(c.integrand, "x", &IntegrateOptions{Params: params, AllowSplit: true, AllowHeuristics: true, Verify: true})
			if err != nil {
				t.Fatal(err)
			}
			if out.Status != IntegrationStatusSuccess || out.Certificate == nil || out.Certificate.Method != c.method ||
				!out.Certificate.Verified || !containsNamedSpecialFunction(out.Formatted) {
				t.Fatalf("status %q, certificate %+v, answer %s", out.Status, out.Certificate, out.Formatted)
			}
		})
	}
}

// TestOlderProofsStillBlockSpecialAnswers is the control: a proof from another step of the core keeps
// the verdict, although derivative-divides would answer x*log(log(x)) - Ei(log(x)) and Ei(exp(x)).
func TestOlderProofsStillBlockSpecialAnswers(t *testing.T) {
	for _, integrand := range []string{"log(log(x))", "exp(exp(x))"} {
		out, err := IntegrateExpr(integrand, "x", &IntegrateOptions{AllowSplit: true, AllowHeuristics: true, Verify: true})
		if err != nil {
			t.Fatalf("%s: %v", integrand, err)
		}
		if !outcomeProvesNonElementary(out) || !outcomeProofBlocksSpecialAnswers(out) {
			t.Errorf("%s: status %q, formatted %s; want the older proof, which blocks the routes", integrand, out.Status, out.Formatted)
		}
	}
}
