package polynomial

import (
	"strings"
	"testing"
	"time"
)

// TestPhase6HigherDegreeNonMonomialDeclines pins the Ferratica-z8bf safety mandate:
// higher-degree non-monomial radical-compositum denominators (the deferred Phase-6 family, which
// needs a cyclotomic/Kummer norm + Galois descent not yet implemented) must DECLINE CLEANLY — never
// hang. These previously drove the generic integrator's residue Norm/resultant over the degree-∏d_i
// compositum curve into a super-polynomial blow-up. compositumRadicalModelTooLarge now also declines
// when the compositum extension degree ∏ d_i exceeds maxCompositumExtensionDegree (so a degree-3×
// degree-3 compositum, ∏=9 at sum-model 9 < 12, is caught). Algebraic CONSTANTS (minimal poly with
// no base-variable dependence, e.g. √2) are excluded from the count, so a single radical of x over
// an algebraic-constant coefficient field is unaffected.
var phase6DeclineCases = []string{
	"1/((1+x)^(1/3)+(1+x^2)^(1/3))",
	"1/(1+(1+x)^(1/3)+(1+x^2)^(1/3))",
	"1/((1+x)^(1/4)+(1-x)^(1/4))",
	"(1+x^2)^(1/3)*(1+x^3)^(1/3)",
}

// Ferratica-2hdo/xfts: process isolation replaces an unjoined goroutine raced against
// time.After. Only PASS/FAIL crosses the process boundary, so each ROW is registered as its own
// case and each subtest becomes a single bounded call. The table is hoisted so the registration
// and the test cannot drift apart. The bound is a LAST-RESORT HANG BOUND.
// The original worker swallowed panics with a bare recover and never sent a result, so a panic
// surfaced as a timeout. In the child a panic fails the case directly.
func init() {
	for _, expr := range phase6DeclineCases {
		expr := expr
		BLRegisterSubprocCase(blPolySubprocKey("radical-compositum-phase6-decline", expr), func(t *testing.T) {
			got, _ := IntegrateString(expr, "x", NoOpTracer{})
			if strings.TrimSpace(got) == "" || !IsNoElementaryAnswerOutput(got) {
				t.Fatalf("expected a clean non-elementary decline for %q, got %q", expr, got)
			}
		})
	}
}

func TestPhase6HigherDegreeNonMonomialDeclines(t *testing.T) {
	for _, expr := range phase6DeclineCases {
		expr := expr
		t.Run("decline/"+expr, func(t *testing.T) {
			BLRunBounded(t, blPolySubprocKey("radical-compositum-phase6-decline", expr),
				parallelLoadTimeout(120*time.Second))
		})
	}

	// Degree-2 composita and single radicals (incl. over an algebraic-constant field) are
	// unaffected. These never carried the timer-worker pattern, so they stay in-process.
	mustIntegrate := map[string]string{
		"1/(sqrt(1+x)*sqrt(1-x))":             "arcsin(x)",
		"1/(sqrt(1+x)+sqrt(1-x))":             "",
		"x^2/(1+x^3)^(1/2) + x/(1+x^2)^(1/3)": "",
	}
	for expr, want := range mustIntegrate {
		expr, want := expr, want
		t.Run("keep/"+expr, func(t *testing.T) {
			got, _ := IntegrateString(expr, "x", NoOpTracer{})
			if strings.TrimSpace(got) == "" || IsNoElementaryAnswerOutput(got) {
				t.Fatalf("Phase-6 guard wrongly declined %q: got %q", expr, got)
			}
			if want != "" && !strings.Contains(got, want) {
				t.Fatalf("expected %q to contain %q, got %q", expr, want, got)
			}
		})
	}
}
