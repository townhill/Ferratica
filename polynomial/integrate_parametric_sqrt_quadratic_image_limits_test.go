package polynomial

// The request limits of the OUTER integration reach the delegated sqrt-quadratic image
// (Ferratica-5aztz, Codex P2 "Preserve the outer request limits in the inner pipeline").
//
// integrateParametricSqrtQuadraticImage hands the image of the power pullback to the whole
// pipeline. That inner request used to be built from a fresh IntegrateOptions: no absolute
// deadline, no shared routeWork. An outer IntegrateOptions.TimeLimit therefore did not bound it
// (the recursive pipeline could run through every one of its stages after the outer window had
// closed), and the outer structural work budget did not see it.

import (
	"errors"
	"sync"
	"testing"
	"time"

	"ferratica/ast"
	"ferratica/parser"
)

// The first of the three RUBI 1.1.3.4 rows; its image under u = x^4 is the delegated conic.
const sqrtQuadraticPullbackRow = "x^3/((a+b*x^8)*sqrt(c+d*x^8))"

// innerRequestProbe replaces the inner integration entry point. It records the options of the
// FIRST inner request (the delegated image: it is made before any request the image's own
// pipeline makes) and lets every request through to the real integrator. before, when set, runs
// ahead of the first request only.
type innerRequestProbe struct {
	mu     sync.Mutex
	calls  int
	opts   *IntegrateOptions
	seenAt time.Time
}

func installInnerRequestProbe(t *testing.T, before func()) *innerRequestProbe {
	t.Helper()
	probe := &innerRequestProbe{}
	prev := innerIntegrateExprFn
	innerIntegrateExprFn = func(expr, variable string, opts *IntegrateOptions, tracers ...Tracer) (*IntegrationOutcome, error) {
		probe.mu.Lock()
		probe.calls++
		first := probe.calls == 1
		if first {
			probe.opts, probe.seenAt = opts, time.Now()
		}
		probe.mu.Unlock()
		if first && before != nil {
			before()
		}
		return prev(expr, variable, opts, tracers...)
	}
	t.Cleanup(func() { innerIntegrateExprFn = prev })
	return probe
}

func (p *innerRequestProbe) snapshot() (calls int, opts *IntegrateOptions, seenAt time.Time) {
	p.mu.Lock()
	defer p.mu.Unlock()
	return p.calls, p.opts, p.seenAt
}

func sqrtQuadraticPullbackOuterOpts(limit time.Duration, work *integrationRouteWork) *IntegrateOptions {
	return &IntegrateOptions{
		Params:          []string{"a", "b", "c", "d"},
		AllowSplit:      true,
		AllowHeuristics: true,
		Verify:          true,
		DisplayMode:     AlgebraicLogDisplayExplicit,
		TimeLimit:       limit,
		routeWork:       work,
	}
}

// The delegated request keeps the outer request's ABSOLUTE deadline (the window is not restarted
// and not dropped) and runs on the outer request's structural work.
func TestParametricSqrtQuadraticImageInheritsTheOuterRequest(t *testing.T) {
	limit := parallelLoadTimeout(10 * time.Minute)
	work := newIntegrationRouteWork()
	probe := installInnerRequestProbe(t, nil)

	started := time.Now()
	out, err := IntegrateExpr(sqrtQuadraticPullbackRow, "x", sqrtQuadraticPullbackOuterOpts(limit, work))
	if err != nil || out == nil {
		t.Fatalf("outer integration failed: out=%v err=%v", out, err)
	}
	calls, inner, seenAt := probe.snapshot()
	if calls == 0 || inner == nil {
		t.Fatalf("the image of %s was never delegated to the pipeline", sqrtQuadraticPullbackRow)
	}
	if inner.deadlineNano == 0 {
		t.Errorf("the delegated request has no deadline: the outer TimeLimit %v does not bound it", limit)
	} else if d := inner.integrationDeadline(); d.Before(started.Add(limit)) || d.After(seenAt.Add(limit)) {
		// The outer window was resolved at IntegrateExpr entry, after `started` and before the
		// inner request began; a restarted window would end after seenAt + limit.
		t.Errorf("the delegated request's deadline %v is not the outer request's (between %v and %v)",
			d, started.Add(limit), seenAt.Add(limit))
	}
	if inner.routeWork != work {
		t.Errorf("the delegated request does not share the outer routeWork (inner %p, outer %p)", inner.routeWork, work)
	}
}

// An outer TimeLimit that expires while the delegated image is being integrated must stop that
// request. The probe stands in for the inner pipeline running past the outer window: it waits out
// the window, then runs the real integrator, which checks the request's deadline at its entry and
// at every stage boundary. Without the inherited deadline the inner pipeline runs to completion
// and the outer request returns an answer long after its TimeLimit.
func TestParametricSqrtQuadraticImageStopsAtTheOuterDeadline(t *testing.T) {
	limit := parallelLoadTimeout(2 * time.Second)
	probe := installInnerRequestProbe(t, func() { time.Sleep(limit + limit/4) })

	out, err := IntegrateExpr(sqrtQuadraticPullbackRow, "x", sqrtQuadraticPullbackOuterOpts(limit, nil))
	calls, inner, _ := probe.snapshot()
	if calls == 0 || inner == nil {
		t.Fatalf("the image was not delegated within %v, so the outer deadline never reached the route under test", limit)
	}
	if !errors.Is(err, errIntegrationTimeLimit) {
		formatted := ""
		if out != nil {
			formatted = out.Formatted
		}
		t.Fatalf("the delegated integration ran past the outer TimeLimit %v and the request still returned (err=%v, answer %.80q): want errIntegrationTimeLimit",
			limit, err, formatted)
	}
}

func parseSqrtQuadraticRow(t *testing.T, src string) ast.Expr {
	t.Helper()
	expr, errs := parser.Parse(src)
	if len(errs) > 0 || expr == nil {
		t.Fatalf("%s: parse error %v", src, errs)
	}
	return expr
}

// A parent request whose window has closed, or whose structural work is spent, does not start the
// delegated integration at all: the route declines, which is "not handled", never a verdict.
func TestParametricSqrtQuadraticImageDeclinesWhenTheParentRequestIsSpent(t *testing.T) {
	image := parseSqrtQuadraticRow(t, "1/(4*(a+b*u^2)*sqrt(c+d*u^2))")
	verified := &VerificationResult{Valid: true, Details: "stub"}

	t.Run("a live parent delegates once, on its deadline and work", func(t *testing.T) {
		calls := stubInnerIntegration(t, "arctan(u)", IntegrationStatusSuccess, verified)
		parent := &IntegrateOptions{TimeLimit: time.Hour}
		parent.resolveIntegrationDeadline()
		out, ok := integrateParametricSqrtQuadraticImage(image, "u", parent)
		if !ok || out != "arctan(u)" || *calls != 1 {
			t.Fatalf("a live parent request must delegate once and return the answer: ok=%v out=%q calls=%d", ok, out, *calls)
		}
	})
	t.Run("an expired deadline", func(t *testing.T) {
		calls := stubInnerIntegration(t, "arctan(u)", IntegrationStatusSuccess, verified)
		parent := &IntegrateOptions{TimeLimit: time.Hour}
		parent.resolveIntegrationDeadline()
		parent.deadlineNano = time.Now().Add(-time.Second).UnixNano()
		if out, ok := integrateParametricSqrtQuadraticImage(image, "u", parent); ok {
			t.Fatalf("an expired parent request still delegated and accepted %q", out)
		}
		if *calls != 0 {
			t.Errorf("%d inner integrations were started after the parent's deadline", *calls)
		}
	})
	t.Run("an exhausted work budget", func(t *testing.T) {
		calls := stubInnerIntegration(t, "arctan(u)", IntegrationStatusSuccess, verified)
		parent := &IntegrateOptions{}
		work := parent.routeWorkContext()
		probeExpr := parseSqrtQuadraticRow(t, "x+1")
		for work.chargeSubintegration(probeExpr) {
		}
		if out, ok := integrateParametricSqrtQuadraticImage(image, "u", parent); ok {
			t.Fatalf("a parent with no structural work left still delegated and accepted %q", out)
		}
		if *calls != 0 {
			t.Errorf("%d inner integrations were started with the parent's work spent", *calls)
		}
	})
	t.Run("no parent request keeps the unbounded behaviour", func(t *testing.T) {
		calls := stubInnerIntegration(t, "arctan(u)", IntegrationStatusSuccess, verified)
		if out, ok := integrateParametricSqrtQuadraticImage(image, "u", nil); !ok || out != "arctan(u)" || *calls != 1 {
			t.Fatalf("a request-less caller must still be served: ok=%v out=%q calls=%d", ok, out, *calls)
		}
	})
}

// Variations over the family: the inherited limits must reach every member the route delegates,
// whatever the monomial degree or the placement of the radical.
func TestParametricSqrtQuadraticImageInheritsTheOuterRequestAcrossTheFamily(t *testing.T) {
	for _, row := range []string{
		"x^11/((a+b*x^8)*sqrt(c+d*x^8))",
		"x/((a+b*x^4)*sqrt(c+d*x^4))",
		"x^3*sqrt(c+d*x^8)/(a+b*x^8)",
	} {
		t.Run(row, func(t *testing.T) {
			limit := parallelLoadTimeout(10 * time.Minute)
			work := newIntegrationRouteWork()
			probe := installInnerRequestProbe(t, nil)
			out, err := IntegrateExpr(row, "x", sqrtQuadraticPullbackOuterOpts(limit, work))
			if err != nil || out == nil {
				t.Fatalf("outer integration failed: out=%v err=%v", out, err)
			}
			calls, inner, _ := probe.snapshot()
			if calls == 0 || inner == nil {
				t.Fatalf("the image was never delegated")
			}
			if inner.deadlineNano == 0 || inner.routeWork != work {
				t.Errorf("the delegated request lost the outer limits: deadlineNano=%d shared work=%v",
					inner.deadlineNano, inner.routeWork == work)
			}
		})
	}
}
