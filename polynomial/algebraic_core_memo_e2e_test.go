package polynomial_test

import (
	"os"
	"strings"
	"sync/atomic"
	"testing"

	_ "ferratica/algebraic" // register the algebraic integrator
	"ferratica/polynomial"
)

// End-to-end tests for the request-local memo of the registered algebraic integrator
// (Ferratica-vas6, polynomial/algebraic_core_memo.go; unit tests in
// algebraic_core_memo_test.go).
//
// THE BUG. When the exact core returns a certified non-elementary algebraic result, or an
// elementary answer whose verification is skipped, IntegrateString goes on to the heuristic
// string cascade, which re-ran the SAME algebraic integrator on the same integrand to reach the
// AppellF1 / special-function route. The pre-fix call count for every integrand below was 2
// (measured by wrapping the registered integrator, as here); the memo makes it 1.
//
// The printed answers are pinned byte-for-byte to what the pipeline printed before the memo
// existed: reusing the first call's result must not change any output.

type algebraicCoreMemoCase struct {
	name   string
	expr   string
	params []string
	// want is the answer printed before the memo (captured on the pre-vas6 tree).
	want string
	// calls is the number of times the algebraic integrator runs in ONE request now. The pre-vas6
	// count was 2 for every case with calls == 1; the compositum-free simple-radical fast path
	// (x/sqrt(1+x^2)) never reaches the integrator at all.
	calls int64
	// slow cases take minutes; they are opt-in (BL_SLOW_TESTS=1) like the other expensive tests.
	slow bool
}

var algebraicCoreMemoCases = []algebraicCoreMemoCase{
	{
		name:  "mixed-lattice certified non-elementary (1+9x^3)^(1/3)/(1+x^3)^2",
		expr:  "(1+9*x^3)^(1/3)/(1+x^3)^2",
		want:  "x*AppellF1(1/3, -1/3, 2, 4/3, (-9)*x^3, -(x^3))",
		calls: 1,
	},
	{
		name:  "elementary 1/((1+2x^3)(1+x^3)^(2/3))",
		expr:  "1/((1+2*x^3)*(1+x^3)^(2/3))",
		want:  "cbrt(1/108)*log(x*cbrt(x^3 + 1) + 3*cbrt(1/108)) + (-1 + sqrt(-3))/2*cbrt(1/108)*log(x*cbrt(x^3 + 1) + (3*(-1 + sqrt(-3)))/2*cbrt(1/108)) + (-1 - sqrt(-3))/2*cbrt(1/108)*log(x*cbrt(x^3 + 1) + (3*(-1 - sqrt(-3)))/2*cbrt(1/108))",
		calls: 1,
	},
	{
		name:  "elementary quadratic radical x/sqrt(1+x^2) (simple-radical fast path, no integrator call)",
		expr:  "x/sqrt(1+x^2)",
		want:  "sqrt(1 + x^2)",
		calls: 0,
	},
	{
		name:  "holomorphic-remainder certified (1+x^3)^(1/3)/(1+2x^3)^2",
		expr:  "(1+x^3)^(1/3)/(1+2*x^3)^2",
		want:  "x*AppellF1(1/3, -1/3, 2, 4/3, -(x^3), (-2)*x^3)",
		calls: 1,
		slow:  true,
	},
	{
		name:  "holomorphic-remainder certified (1+x^3)^(4/3)/(1+2x^3)^2",
		expr:  "(1+x^3)^(4/3)/(1+2*x^3)^2",
		want:  "x*AppellF1(1/3, -4/3, 2, 4/3, -(x^3), (-2)*x^3)",
		calls: 1,
		slow:  true,
	},
	{
		name:   "parametric (a+b x^3)^(1/3)/(c+d x^3)^2",
		expr:   "(a+b*x^3)^(1/3)/(c+d*x^3)^2",
		params: []string{"a", "b", "c", "d"},
		want:   "(x*cbrt(a + b*x^3)*AppellF1(1/3, -1/3, 2, 4/3, (-b)/a*x^3, (-d)/c*x^3))/(cbrt(1 + b/a*x^3)*c^2)",
		calls:  1,
		slow:   true,
	},
}

// countAlgebraicIntegratorCalls wraps the registered integrator with a call counter for the
// duration of the test. The tests using it are serial, so no other request runs meanwhile.
func countAlgebraicIntegratorCalls(t *testing.T) *int64 {
	t.Helper()
	prev := polynomial.AlgebraicIntegratorForTest()
	if prev == nil {
		t.Fatal("no algebraic integrator registered")
	}
	var calls int64
	polynomial.RegisterAlgebraicIntegrator(func(fNum, fDen, minimalPoly *polynomial.PolyOverField, baseVar, extVar string, D *polynomial.DiffOperator, field *polynomial.DifferentialField, tracer polynomial.Tracer) (*polynomial.IntegrationResult, error) {
		atomic.AddInt64(&calls, 1)
		return prev(fNum, fDen, minimalPoly, baseVar, extVar, D, field, tracer)
	})
	t.Cleanup(func() { polynomial.RegisterAlgebraicIntegrator(prev) })
	return &calls
}

func integrateMemoCase(tc algebraicCoreMemoCase, tracers ...polynomial.Tracer) (string, error) {
	if tc.params != nil {
		return polynomial.IntegrateStringWithParams(tc.expr, "x", tc.params, tracers...)
	}
	return polynomial.IntegrateString(tc.expr, "x", tracers...)
}

// TestAlgebraicCoreMemo_EndToEnd: through polynomial.IntegrateString, the algebraic integrator
// runs once per request (the exact core's call; the cascade reuses it) and the printed answer is
// byte-identical to the pre-memo answer.
func TestAlgebraicCoreMemo_EndToEnd(t *testing.T) {
	for _, tc := range algebraicCoreMemoCases {
		tc := tc
		t.Run(tc.name, func(t *testing.T) {
			if tc.slow && os.Getenv("BL_SLOW_TESTS") == "" {
				t.Skip("set BL_SLOW_TESTS=1: this integrand takes minutes")
			}
			calls := countAlgebraicIntegratorCalls(t)
			out, err := integrateMemoCase(tc)
			if err != nil {
				t.Fatalf("IntegrateString: %v", err)
			}
			if out != tc.want {
				t.Errorf("the printed answer changed.\n got: %s\nwant: %s", out, tc.want)
			}
			if got := atomic.LoadInt64(calls); got != tc.calls {
				t.Errorf("the algebraic integrator ran %d times in one request, want %d (before the memo it ran %d times for the cases that reach it)", got, tc.calls, 2*tc.calls)
			}
		})
	}
}

// TestAlgebraicCoreMemo_RequestsDoNotShare: the memo is request-local. Two consecutive requests
// on the same integrand each run the integrator once; a process-global cache would make the second
// request run it zero times.
func TestAlgebraicCoreMemo_RequestsDoNotShare(t *testing.T) {
	tc := algebraicCoreMemoCases[1] // the fast elementary case
	calls := countAlgebraicIntegratorCalls(t)
	for i := 1; i <= 2; i++ {
		out, err := integrateMemoCase(tc)
		if err != nil {
			t.Fatalf("request %d: %v", i, err)
		}
		if out != tc.want {
			t.Errorf("request %d: answer changed:\n%s", i, out)
		}
		if got := atomic.LoadInt64(calls); got != int64(i)*tc.calls {
			t.Fatalf("after request %d the integrator has run %d times, want %d: the second request must recompute, not reuse the first request's memo", i, got, int64(i)*tc.calls)
		}
	}
}

type memoTraceCollector struct {
	steps    []string
	sections []string
	v        string
}

func (c *memoTraceCollector) AddStep(title, description, formula string) {
	c.steps = append(c.steps, title+"|"+description)
}
func (c *memoTraceCollector) PushSection(title string) { c.sections = append(c.sections, title) }
func (c *memoTraceCollector) PopSection()              {}
func (c *memoTraceCollector) SetIntegrationVar(v string) {
	c.v = v
}
func (c *memoTraceCollector) GetIntegrationVar() string {
	if c.v == "" {
		return "x"
	}
	return c.v
}
func (c *memoTraceCollector) Progress(message string) {}

// TestAlgebraicCoreMemo_UserTraceKeepsTheAlgebraicSteps: the user's tracer is attached only to the
// heuristic cascade, so the Trager steps it shows are written by the call that the memo now
// answers. The reuse must leave them in the trace (replayed under a section that says they were
// reused) and must say, truthfully, that the algorithm was not run again.
func TestAlgebraicCoreMemo_UserTraceKeepsTheAlgebraicSteps(t *testing.T) {
	tc := algebraicCoreMemoCases[0]
	calls := countAlgebraicIntegratorCalls(t)
	tr := &memoTraceCollector{}
	out, err := integrateMemoCase(tc, tr)
	if err != nil {
		t.Fatalf("IntegrateString: %v", err)
	}
	if out != tc.want {
		t.Errorf("traced request changed the answer:\n%s", out)
	}
	if got := atomic.LoadInt64(calls); got != 1 {
		t.Errorf("integrator ran %d times, want 1", got)
	}
	has := func(items []string, sub string) bool {
		for _, s := range items {
			if strings.Contains(s, sub) {
				return true
			}
		}
		return false
	}
	if !has(tr.sections, "Algebraic Function Field (Trager)") {
		t.Errorf("the replayed trace lost the Trager section; sections: %v", tr.sections)
	}
	if !has(tr.sections, "Algebraic core (reused)") {
		t.Errorf("the trace does not say the algebraic core was reused; sections: %v", tr.sections)
	}
	if !has(tr.steps, "Algebraic core reused|") || !has(tr.steps, "was NOT run again") {
		t.Errorf("the trace does not state that the algorithm was not run again; steps: %v", tr.steps)
	}
}
