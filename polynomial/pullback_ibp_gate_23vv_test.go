package polynomial

import (
	"strings"
	"testing"
	"time"

	"ferratica/ast"
	"ferratica/parser"
)

// Ferratica-23vv, failure 2: TestLogInverseTrigPullbackFamilies hung for more than an hour
// once the acceptance gate declined the two pre-exact routes that used to answer it
// (primitive-log-algebraic-pullback and inverse-trig-times-rational-by-parts: inconclusive, not on the
// allowlist), because the declined integrand then reached tryIntegrateInverseTrigTimesAlgebraicIBP,
// whose inner generic IntegrateString ground in the subresultant PRS over Q(a,b,c,d) for a v*w' with
// two independent radical generators.

func parse23vv(t *testing.T, s string) ast.Expr {
	t.Helper()
	p, errs := parser.Parse(s)
	if len(errs) > 0 || p == nil {
		t.Fatalf("parse %q: %v", s, errs)
	}
	return p
}

// The two routes are on the pending-review list (CLAUDE.md section 7 override, Ferratica-4wco),
// NOT on the reviewed allowlist, and the reason recorded beside each entry is a fact this test pins:
// the pullback route ships a wrong answer when the image is formed by a branch-inexact normalization.
func TestPullbackAndIBPPendingReview23vv(t *testing.T) {
	for _, m := range []string{"primitive-log-algebraic-pullback", "inverse-trig-times-rational-by-parts"} {
		if pendingReviewPreExactRoutes[m] != pendingReviewBead {
			t.Errorf("%s must be on the pending-review list", m)
		}
		if soundPreExactTheorems[m] {
			t.Errorf("%s must not be on the reviewed allowlist until it is reviewed (see the comment beside its pending entry)", m)
		}
	}

	// The documented defect of primitive-log-algebraic-pullback: BuildNormalized folds sqrt(x^2) to x
	// when it forms the image f/D h, so the answer is off by a relative 2 for Re x < 0. The refuter
	// finds it (the gate then declines), which is why the route may only be pending, not sound.
	for _, in := range []string{
		"1/(sqrt(x^2)*sqrt(a+log(x)^2))",
		"sqrt(x^2)/(x^2*sqrt(a+log(x)^2))",
	} {
		ans, ok := tryIntegrateLogAlgebraicPullback(parse23vv(t, in), "x")
		if !ok {
			t.Logf("%s: the route now declines it (the defect is gone; re-evaluate the pending entry)", in)
			continue
		}
		if refuted, _ := preExactIndependentRefutation(in, ans, "x", nil); !refuted {
			t.Errorf("%s: expected the refuter to reject the route's answer %q (documented defect)", in, ans)
		}
	}

	// Correct families of both routes pass principal-branch complex AD at both parameter signs, so
	// the pending path ships them (the gate has already run the refuter by then).
	for _, in := range []string{
		"1/(x*sqrt(a+log(x)^2))", "1/(x*sqrt(a-log(x)^2))", "log(x)/(x*sqrt(a+log(x)^2))",
		"1/(x*log(x)*sqrt(a+log(x)^2))", "(2*x)/((1+x^2)*sqrt(a+log(1+x^2)^2))",
	} {
		ans, ok := tryIntegrateLogAlgebraicPullback(parse23vv(t, in), "x")
		if !ok {
			t.Errorf("pullback route declined %s", in)
			continue
		}
		if good, why := pin23vvAnswerChecks(in, ans, "x"); !good {
			t.Errorf("pullback answer for %s is wrong: %q: %s", in, ans, why)
		}
	}
	for _, in := range []string{
		"arctan(x)/x^2", "log(x)/(x+1)^2", "arcsin(x)/(1+x)^2",
		"arcsin(sqrt((a+b*x)/(c+d*x)))", "arcsin(sqrt(a/(b+x)))", "arccos(sqrt((a+x)/b))",
		"x^2*arcsin(sqrt((-a+x)/(a+x)))",
	} {
		ans, ok := tryIntegrateInverseTrigTimesRationalIBP(parse23vv(t, in), "x")
		if !ok {
			t.Errorf("by-parts route declined %s", in)
			continue
		}
		if good, why := pin23vvAnswerChecks(in, ans, "x"); !good {
			t.Errorf("by-parts answer for %s is wrong: %q: %s", in, ans, why)
		}
	}
}

// Every integrand of the family is answered by a pre-exact route (not by the exact core) and the answer
// checks out: this is the end-to-end statement of TestLogInverseTrigPullbackFamilies without the cost of
// the whole family. The routes are not allowlisted; their answers, a radical of a log or an inverse
// trigonometric function of a radical, used to ship pending review and are now proved by the
// kernel-substitution certificate (Ferratica-l006o).
func TestLogInverseTrigPullbackRoutesShip23vv(t *testing.T) {
	cases := []struct{ expr, method string }{
		{"b/((a+b*x)*sqrt(c^2-log(a+b*x)^2))", "primitive-log-algebraic-pullback"},
		{"1/(x*sqrt(a+b*log(x)+log(x)^2))", "primitive-log-algebraic-pullback"},
		{"arcsin(sqrt((a+b*x)/(c+d*x)))", "inverse-trig-times-rational-by-parts"},
		{"arcsin(sqrt(a/(b+x)))", "inverse-trig-times-rational-by-parts"},
		{"-x*arccos(sqrt((-a+x)/(a+x)))", "inverse-trig-times-rational-by-parts"},
	}
	for _, c := range cases {
		c := c
		t.Run(c.expr, func(t *testing.T) {
			type res struct {
				o         *IntegrationOutcome
				err       error
				decisions []decision23vv
			}
			ch := make(chan res, 1)
			go func() {
				var r res
				r.decisions = observe23vv(func() { r.o, r.err = integrate23vv(c.expr, nil) })
				ch <- r
			}()
			var r res
			select {
			case r = <-ch:
			case <-time.After(parallelLoadTimeout(90 * time.Second)):
				t.Fatalf("%s: timed out", c.expr)
			}
			if r.err != nil || r.o == nil || r.o.Status != IntegrationStatusSuccess || r.o.Certificate == nil {
				t.Fatalf("%s: err %v outcome %+v", c.expr, r.err, r.o)
			}
			if r.o.Certificate.Method != c.method {
				t.Errorf("%s: shipped by %s, want %s", c.expr, engineOf23vv(r.o), c.method)
			}
			if v := r.o.Certificate.Verification; v == nil || !v.Valid || v.IsSkipped() ||
				strings.Contains(v.Details, "refuted:") || v.PendingReview ||
				!strings.Contains(v.Details, "kernel-substitution certificate") {
				t.Errorf("%s: expected the kernel-substitution certificate, got %+v", c.expr, v)
			}
			if good, why := pin23vvAnswerChecks(c.expr, r.o.Formatted, "x"); !good {
				t.Errorf("%s: shipped %q does not check out: %s", c.expr, r.o.Formatted, why)
			}
		})
	}
}

// The bound on tryIntegrateInverseTrigTimesAlgebraicIBP (CLAUDE.md section 7 override, documented on
// the route). The normalized spelling of arcsin(sqrt((a+b*x)/(c+d*x))) reaches the route with
// v*w' = x*w' carrying sqrt(Q) and the nested sqrt(1-((a+b*x)/sqrt(Q))^2) over Q(a,b,c,d); handing it
// to the generic pipeline ran for more than an hour. The route now declines it (two radical
// generators are outside its declared scope R(x, sqrt(quadratic))) in well under a minute.
func TestInverseTrigIBPDeclinesOutOfScopeSubIntegral23vv(t *testing.T) {
	const hang = "arcsin((a + b*x)/sqrt((a + b*x)*(c + d*x)))"
	type res struct {
		got string
		ok  bool
	}
	ch := make(chan res, 1)
	go func() {
		g, ok := tryIntegrateInverseTrigTimesAlgebraicIBP(parse23vv(t, hang), "x")
		ch <- res{g, ok}
	}()
	select {
	case r := <-ch:
		if r.ok {
			t.Fatalf("expected the route to decline the two-radical sub-integral, got %q", r.got)
		}
	case <-time.After(parallelLoadTimeout(60 * time.Second)):
		t.Fatalf("the route did not return within the bound: the decline became an unbounded exact-core run")
	}

	// The cap is the route's declared scope, one radical generator.
	if inverseTrigIBPMaxSubIntegralRadicals != 1 {
		t.Errorf("the scope cap changed to %d; re-derive the section 7 note", inverseTrigIBPMaxSubIntegralRadicals)
	}
	sub := parse23vv(t, "(x)*(((-d)*a^2 + (-c - 3*x*d)*b*a)/(2*sqrt(1 - ((a + x*b)/sqrt((c + x*d)*a + (x*c + x^2*d)*b))^2)*((c + x*d)*a + (x*c + x^2*d)*b)^(3/2)))")
	if _, radicals := structuralIntegrationShape(sub); radicals <= inverseTrigIBPMaxSubIntegralRadicals {
		t.Errorf("the nested-radical v*w' counts %d radical generators; the scope cap would not decline it", radicals)
	}
}

// An exhausted request-local structural budget is a decline ("not handled"), never a verdict and never
// an unbounded run; with budget the same in-scope integrand is answered (and checks out).
func TestInverseTrigIBPChargesTheStructuralBudget23vv(t *testing.T) {
	const in = "x*arctan(x)/sqrt(1-x^2)"

	fresh := newIntegrationRouteWork()
	got, ok := tryIntegrateInverseTrigTimesAlgebraicIBPWithWork(parse23vv(t, in), "x", fresh)
	if !ok {
		t.Fatalf("control: the in-scope integrand %s must be answered with an unspent budget", in)
	}
	if good, why := pin23vvAnswerChecks(in, got, "x"); !good {
		t.Fatalf("control: answer %q for %s is wrong: %s", got, in, why)
	}
	if fresh.subintegrations == 0 {
		t.Errorf("the route's inner integrations were not charged to the work context: %s", fresh)
	}

	spent := newIntegrationRouteWork()
	spent.subintegrations = integrationWorkMaxSubintegrations
	start := time.Now()
	if g, ok := tryIntegrateInverseTrigTimesAlgebraicIBPWithWork(parse23vv(t, in), "x", spent); ok {
		t.Fatalf("an exhausted budget must decline, got %q", g)
	}
	if d := time.Since(start); d > 5*time.Second {
		t.Errorf("the exhausted-budget decline took %v; it must not run the pipeline", d)
	}
	if spent.subintegrations != integrationWorkMaxSubintegrations {
		t.Errorf("an exhausted budget must not be charged further: %s", spent)
	}

	// Node-count budget exhausted instead of the count.
	nodes := newIntegrationRouteWork()
	nodes.totalNodes = integrationWorkMaxNodes
	if g, ok := tryIntegrateInverseTrigTimesAlgebraicIBPWithWork(parse23vv(t, in), "x", nodes); ok {
		t.Fatalf("an exhausted node budget must decline, got %q", g)
	}
}
