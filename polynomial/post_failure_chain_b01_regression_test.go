package polynomial

import (
	"testing"
)

// Regressions of the RUBI independent suites batch 01 pins that RUBI batches 20 and 21 introduced
// (Ferratica-d3ix8). Both pins failed the same way run alone and in their shard of the gate: neither
// depended on test order.

// TestDerivativeDividesDeclinesRefutedCandidateB01: since batch 20 the derivative-divides route also tries
// partner substitutions (u = sin(x) beside cos(x)), and for log(e^cos(x)) it built the candidate
// log(e^cos(x))*tan(x). That candidate passes the route's both-sign sweep, which samples only where
// log(e^w) = w, but log(e^w) = w + 2*pi*i*K(w) (Corless-Jeffrey 1996, eq. 5), so it is wrong wherever
// K(cos(x)) != 0. The final veto withheld it, and because the route had already returned, the by-parts rewrite of
// the post-failure chain never ran: TestRubiIndependentSuitesRowsB01 printed Undecided for log(e^cos(x)) and
// log(e^sin(x)). The route now declines a candidate the veto's refuter disproves, and the chain answers. The
// variations are the other e^(trig) rows that the refuted candidate turned into Undecided.
func TestDerivativeDividesDeclinesRefutedCandidateB01(t *testing.T) {
	params := []string{"e"} // the corpus declares e; as the base of a variable exponent it stays Euler's number
	for _, integrand := range []string{
		"log(e^cos(x))",
		"log(e^sin(x))",
		"log(e^cos(2*x))",
		"log(e^sin(3*x+1))",
		"log(e^tan(x))",
	} {
		t.Run(integrand, func(t *testing.T) {
			opts := DefaultIntegrateOptions()
			opts.Params = params
			if dd, ok := derivativeDividesFallbackOutcome(integrand, "x", nil, opts, nil); ok && dd != nil {
				if refuted, detail := preExactIndependentRefutationLimits(integrand, dd.Formatted, "x", params, preExactVetoLimits); refuted {
					t.Fatalf("derivative-divides returned a refuted candidate %q: %s", dd.Formatted, detail)
				}
			}
			got, err := IntegrateStringWithParams(integrand, "x", params)
			if err != nil {
				t.Fatalf("IntegrateStringWithParams: %v", err)
			}
			if IsNoElementaryAnswerOutput(got) {
				t.Fatalf("no answer: %s", got)
			}
			if !RubiResultEquivalent(integrand, "x", got, "") {
				t.Errorf("not certified: %s", got)
			}
			if RubiResultEquivalent(integrand, "x", "(11/10)*("+got+")", "") {
				t.Errorf("the 11/10 copy compared equal: %s", got)
			}
		})
	}
}

// TestPostFailureRewriteChainKeepsProvedVerdictsB01 pins the property TestPostFailureRewritesKeepVerdictsB01 is named
// for, at the chain itself: after the core's proof the post-failure rewrite chain adds no answer. The end-to-end test
// sees only the final text, and three later routes (quartic elliptic, even quartic, quadratic power) also had to stop
// answering after a proof (TestBatch20And21RoutesKeepTheCoreProofD3ix8), so it cannot tell which stage kept the verdict.
func TestPostFailureRewriteChainKeepsProvedVerdictsB01(t *testing.T) {
	for _, integrand := range []string{
		"x/((x+2)*sqrt(1+x^4))", // Trager's finite-place certificate
		"1/((x-1)*sqrt(x^6+1))", // the same on a genus-2 curve
		"exp(exp(x))^2+x",       // the exp-of-exp decider; the additive split's Ei sum must not replace it
	} {
		t.Run(integrand, func(t *testing.T) {
			coreOpts := DefaultIntegrateOptions()
			coreOpts.AllowHeuristics = false
			core, err := IntegrateExpr(integrand, "x", coreOpts)
			if err != nil || core == nil {
				t.Fatalf("core-level IntegrateExpr: %v", err)
			}
			if !outcomeProvesNonElementary(core) {
				t.Fatalf("core-level status=%q semantics=%q, want the proved verdict", core.Status, core.Semantics)
			}
			if out, ok := postFailureRewriteFallbackOutcome(integrand, "x", core, DefaultIntegrateOptions(), nil); ok {
				t.Fatalf("the rewrite chain answered after the proof: %s", out.Formatted)
			}
		})
	}
}
