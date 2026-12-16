package polynomial

import (
	"os"
	"sync"
	"testing"
	"time"

	"ferratica/internal/loadbudget"
)

// Ferratica-yb5nk (HANG_INVESTIGATION.md, section 8 C): the constant-ratio radicand route
// (integrate_constant_ratio_square_radicand.go) and the odd-parity / Euler / half-angle charts
// (oddParityIntegratePart) sent their inner integrals as FRESH requests (integrateInnerOutcome), each
// with its own routeWork. The request-local algebraic-core memo (algebraic_core_memo.go) lives on
// routeWork, so the same image reached the algebraic integrator again from every level: on RUBI
// 4.3.1.2 rows 229-231 a request made 32 integrator calls for 20 distinct inputs, and the 12
// repeats cost 5-12 s of a 20-37 s request (before Ferratica-cz847 each repeat of the
// Euler image was a ~380 s Riemann-Roch search). As stages of the parent request
// (inheritRequestLimits) the inner integrals share its memo, so an input runs at most once.

// yb5nkCoreRuns wraps the registered algebraic integrator for the duration of the test and counts
// its runs per memo key (algebraicCoreMemoKey: the key the memo itself uses, so two runs with one
// key are exactly the runs a shared memo would have served). Memo hits never reach the wrapper.
func yb5nkCoreRuns(t *testing.T) func() map[string]int {
	t.Helper()
	prev := AlgebraicIntegratorForTest()
	if prev == nil {
		t.Fatal("no algebraic integrator registered")
	}
	var mu sync.Mutex
	runs := map[string]int{}
	RegisterAlgebraicIntegrator(func(fNum, fDen, minimalPoly *PolyOverField, baseVar, extVar string, D *DiffOperator, field *DifferentialField, tracer Tracer) (*IntegrationResult, error) {
		key, ok := algebraicCoreMemoKey(fNum, fDen, &Extension{Var: extVar, MinimalPoly: minimalPoly}, baseVar, field)
		if ok {
			mu.Lock()
			runs[key]++
			mu.Unlock()
		}
		return prev(fNum, fDen, minimalPoly, baseVar, extVar, D, field, tracer)
	})
	t.Cleanup(func() { RegisterAlgebraicIntegrator(prev) })
	return func() map[string]int {
		mu.Lock()
		defer mu.Unlock()
		out := make(map[string]int, len(runs))
		for k, v := range runs {
			out[k] = v
		}
		return out
	}
}

// TestInnerRequestsShareAlgebraicCoreMemoYb5nk: within one request of the RUBI 4.3.1.2 rows, the
// algebraic integrator runs at most once per input, and the answer is still the certified
// special-function answer. Row 229 (power 3/2) runs always; rows 230-231 are opt-in.
func TestInnerRequestsShareAlgebraicCoreMemoYb5nk(t *testing.T) {
	powers := []string{"3"}
	if os.Getenv("BL_SLOW_TESTS") != "" {
		powers = append(powers, "5", "7")
	}
	for _, k := range powers {
		expr := "1/((e*sec(c+d*x))^(" + k + "/2)*(a+i*a*tan(c+d*x)))"
		t.Run("power "+k+"/2", func(t *testing.T) {
			snapshot := yb5nkCoreRuns(t)
			type result struct {
				outcome *IntegrationOutcome
				err     error
			}
			done := make(chan result, 1)
			start := time.Now()
			go func() {
				o, err := integrateStringOutcome(expr, "x", []string{"a", "c", "d", "e"}, AlgebraicLogDisplayExplicit)
				done <- result{o, err}
			}()
			var r result
			select {
			case r = <-done:
			case <-time.After(loadbudget.Scale(150 * time.Second)):
				t.Fatalf("integrate %s did not finish in 150 s", expr)
			}
			if r.err != nil {
				t.Fatalf("integrate %s: %v", expr, r.err)
			}
			if r.outcome.Status != IntegrationStatusSuccess ||
				r.outcome.Semantics != IntegrationSemanticCertifiedSpecialFunction {
				t.Fatalf("status %s / %s, want the certified special-function answer (answer %q)",
					r.outcome.Status, r.outcome.Semantics, r.outcome.Formatted)
			}
			runs := snapshot()
			total, repeats := 0, 0
			for _, n := range runs {
				total += n
				if n > 1 {
					repeats += n - 1
				}
			}
			t.Logf("%s: %v, %d integrator runs for %d distinct inputs", expr, time.Since(start).Round(time.Millisecond), total, len(runs))
			if repeats > 0 {
				t.Fatalf("%d integrator runs repeated an input already integrated in this request: the inner requests do not share the memo", repeats)
			}
		})
	}
}
