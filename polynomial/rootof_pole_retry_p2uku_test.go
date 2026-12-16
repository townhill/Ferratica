package polynomial

import (
	"testing"
	"time"

	"ferratica/internal/loadbudget"
)

// Ferratica-p2uku: y/(x - c) on y^n + y = x has a simple pole at the unramified places over
// x = c. The algebraic router's first pass sends it to the logarithmic part; when that declines,
// the pole-diversion retry used to send it to the polynomial route, whose coupled system (degree
// >= 3: a rational part only) cannot succeed, since no D(g) has a simple pole at an unramified
// finite place (Trager Ch.4 Lemmas 4.1-4.2, pp.266-267). It ran more than 9 minutes on the sqrt(2)
// row and more than 120 s on the others. The retry now declines at once (algebraic/
// pole_retry_futile.go).
//
// Each integral is elementary (x = y^n + y makes it rational in y), so a non-elementary verdict
// would be wrong; a decline or a verified answer is accepted. The answers need a root sum over
// the residues of a quintic or quartic, which the RootOf route cannot read back yet
// (Ferratica-k9g94).
func TestRootOfSimplePoleRetryFinishesP2uku(t *testing.T) {
	for _, expr := range []string{
		"RootOf(y^5+y-x,y)/(x-sqrt(2))",
		"RootOf(y^5+y-x,y)/(x^2+1)",
		"RootOf(y^4+y-x,y)/(x-sqrt(3))",
	} {
		t.Run(expr, func(t *testing.T) {
			tracer := &captureTracer{}
			outcome := p2ukuOutcome(t, expr, p2ukuBudget, tracer)
			if outcome.Status == IntegrationStatusNonElementary {
				t.Fatalf("%s is elementary (rational in y), got a non-elementary verdict: %s", expr, outcome.Formatted)
			}
			// The row must reach the retry and take its decline, or the bound above tests nothing.
			if !tracer.hasStepPrefix("Pole-diversion retry|Skipped") {
				t.Fatalf("%s did not reach the pole-diversion retry's decline", expr)
			}
		})
	}
}

// p2ukuBudget bounds each row: 1-3 s with the fix on an idle machine, more than 120 s before it.
// Scaled for shard load.
const p2ukuBudget = 60 * time.Second

// p2ukuOutcome runs integrateStringOutcome under a load-scaled wall-clock bound.
func p2ukuOutcome(t *testing.T, expr string, budget time.Duration, tracers ...Tracer) *IntegrationOutcome {
	t.Helper()
	type result struct {
		outcome *IntegrationOutcome
		err     error
	}
	done := make(chan result, 1)
	start := time.Now()
	go func() {
		o, err := integrateStringOutcome(expr, "x", nil, AlgebraicLogDisplayExplicit, tracers...)
		done <- result{o, err}
	}()
	select {
	case r := <-done:
		if r.err != nil {
			t.Fatalf("integrate %s: %v", expr, r.err)
		}
		t.Logf("%s: status %s in %v", expr, r.outcome.Status, time.Since(start).Round(time.Millisecond))
		return r.outcome
	case <-time.After(loadbudget.Scale(budget)):
		t.Fatalf("integrate %s did not finish in %v: the pole-diversion retry is solving the coupled system again", expr, budget)
	}
	return nil
}
