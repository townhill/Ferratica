package polynomial_test

import (
	"runtime"
	"sort"
	"strings"
	"sync"
	"testing"

	"ferratica/polynomial"
)

// Ferratica-s3x40: the radical-compositum routes (integrate_compositum_monomial_base.go,
// integrate_sqrt_compositum_isotypic.go, integrate_radical_compositum_isotypic.go) integrate each
// isotypic term in a descended field they build with NewDifferentialField. That field carried no
// request context, so callAlgebraicIntegrator skipped the request-local memo of the registered
// integrator (Ferratica-vas6, algebraic_core_memo.go) and every later visit of the same
// term ran Trager's algorithm again: the exact core and the string cascade each split the same
// integrand, and inside the monomial-base route the square-root split and the general-index split
// descend to the same term. On RUBI 4.2.4.2 line 1432,
// (a+b*cos(c+d*x))^(5/2)*(A+C*cos(c+d*x)^2)/sqrt(sec(c+d*x)), one request ran the integrator 10
// times on 5 distinct inputs (1m47s).
//
// The descended fields now carry the parent field's request context. The memo's own soundness
// argument applies unchanged: an outcome is a function of its key, and the key renders every input
// of the integrator, the descended field included.

type compositumCoreMemoCase struct {
	name string
	expr string
	// want is the answer printed before the change: sharing the memo must not change any output.
	want string
}

// Every case ran the integrator twice on one input before the change, through
// callAlgebraicIntegrator (the count in the name is runs -> runs through that function).
var compositumCoreMemoCases = []compositumCoreMemoCase{
	{
		name: "square-root split over x (2 -> 1)",
		expr: "sqrt(1+x)*sqrt(2+x)/(sqrt(x)*(x+5))",
		want: "(-1*1*sqrt(2 + x)*sqrt(1 + x)*sqrt(x)*1)/(sqrt((x - (-2))/1)*sqrt(1 - (x - (-2))/1)*sqrt(1 - 1/2*(x - (-2))/1))*1*(2*elliptic_f(arcsin(sqrt((x - (-2))/1)), 1/2) + 2*elliptic_e(arcsin(sqrt((x - (-2))/1)), 1/2) - 4*elliptic_pi((-1)/3, arcsin(sqrt((x - (-2))/1)), 1/2))",
	},
	{
		name: "monomial base u = cos(x) (4 -> 2)",
		expr: "sqrt(cos(x))*sqrt(2+cos(x))",
		want: "((sqrt((3*cos(x) + 3)/(2*cos(x) + 4))*sqrt((-cos(x) + 1)/(2*cos(x) + 4))*sqrt((-cos(x))/(cos(x) + 2))*(cos(x) - (-2))^2)/(sqrt(cos(x))*sqrt(cos(x) + 2)*sin(x))*(-2)*sqrt((-cos(x))/(cos(x) + 2)))/sqrt((-cos(x))/(cos(x) + 2))*((-1)*elliptic_f(arcsin(sqrt((3*cos(x) + 3)/(2*cos(x) + 4))), 4/3) + (-1)*elliptic_e(arcsin(sqrt((3*cos(x) + 3)/(2*cos(x) + 4))), 4/3) + (2/3)*elliptic_pi(2/3, arcsin(sqrt((3*cos(x) + 3)/(2*cos(x) + 4))), 4/3) + (sqrt((3*cos(x) + 3)/(2*cos(x) + 4))*sqrt((-cos(x) + 1)/(2*cos(x) + 4))*sqrt((-cos(x))/(cos(x) + 2))*(-1))/((3*(cos(x) - (-1)))/(2*(cos(x) - (-2))) - 3/2))",
	},
	{
		name: "monomial base u = sin(x) (4 -> 2)",
		expr: "sqrt(sin(x))*sqrt(2+sin(x))",
		want: "((sqrt((3*sin(x) + 3)/(2*sin(x) + 4))*sqrt((-sin(x) + 1)/(2*sin(x) + 4))*sqrt((-sin(x))/(sin(x) + 2))*(sin(x) - (-2))^2)/(sqrt(sin(x))*sqrt(sin(x) + 2)*cos(x))*2*sqrt((-sin(x))/(sin(x) + 2)))/sqrt((-sin(x))/(sin(x) + 2))*((-1)*elliptic_f(arcsin(sqrt((3*sin(x) + 3)/(2*sin(x) + 4))), 4/3) + (-1)*elliptic_e(arcsin(sqrt((3*sin(x) + 3)/(2*sin(x) + 4))), 4/3) + (2/3)*elliptic_pi(2/3, arcsin(sqrt((3*sin(x) + 3)/(2*sin(x) + 4))), 4/3) + (sqrt((3*sin(x) + 3)/(2*sin(x) + 4))*sqrt((-sin(x) + 1)/(2*sin(x) + 4))*sqrt((-sin(x))/(sin(x) + 2))*(-1))/((3*(sin(x) - (-1)))/(2*(sin(x) - (-2))) - 3/2))",
	},
	{
		name: "monomial base, radical in a denominator (4 -> 2)",
		expr: "sqrt(cos(x))/sqrt(2+cos(x))",
		want: "((sqrt((3*cos(x) + 3)/(2*cos(x) + 4))*sqrt((-cos(x) + 1)/(2*cos(x) + 4))*sqrt((-cos(x))/(cos(x) + 2))*(cos(x) - (-2))^2)/(sqrt(cos(x))*sqrt(cos(x) + 2)*sin(x))*(-2)*sqrt((-cos(x))/(cos(x) + 2)))/sqrt((-cos(x))/(cos(x) + 2))*((-4/3)*elliptic_f(arcsin(sqrt((3*cos(x) + 3)/(2*cos(x) + 4))), 4/3) + (2/3)*elliptic_pi(2/3, arcsin(sqrt((3*cos(x) + 3)/(2*cos(x) + 4))), 4/3))",
	},
	{
		name: "general-index split, cube root times square root (2 -> 1)",
		expr: "(1+x)^(1/3)*sqrt(1-x)",
		want: "x*AppellF1(1, -1/3, -1/2, 2, -x, x)",
	},
	{
		name: "general-index split over a quadratic radicand (2 -> 1)",
		expr: "(1+x)^(1/3)/sqrt(1+x^2)",
		want: "(3/sqrt(1 + x^2)*(1 + x)*cbrt(1 + x)*AppellF1(4/3, 1/2, 1/2, 7/3, (2*(1 + x))/(2 + sqrt(-4)), (2*(1 + x))/(2 - sqrt(-4))))/((4/sqrt(1 - (2*(1 + x))/(2 + sqrt(-4))))/sqrt(1 - (2*(1 + x))/(2 - sqrt(-4))))",
	},
}

// The two call sites of the registered algebraic integrator, as they appear in a stack trace.
const (
	coreMemoCallSite       = "polynomial.callAlgebraicIntegrator"
	radicalAdapterCallSite = "polynomial.integrateRadicalViaRegisteredAlgebraicIntegrator"
)

// integratorRuns counts the runs of the registered algebraic integrator in one request, per input.
// memo holds the runs that came through the call site under test; direct counts the others.
type integratorRuns struct {
	mu     sync.Mutex
	memo   map[string]int
	direct int
}

// calledThrough reports whether the named function is on the calling goroutine's stack.
func calledThrough(callSite string) bool {
	pcs := make([]uintptr, 64)
	frames := runtime.CallersFrames(pcs[:runtime.Callers(2, pcs)])
	for {
		frame, more := frames.Next()
		if strings.Contains(frame.Function, callSite) {
			return true
		}
		if !more {
			return false
		}
	}
}

// renderDerivation writes a derivation for integratorInputKey: every variable's derivative, sorted.
func renderDerivation(D *polynomial.DiffOperator) string {
	if D == nil {
		return "nil"
	}
	names := make([]string, 0, len(D.VarDeriv))
	for v := range D.VarDeriv {
		names = append(names, v)
	}
	sort.Strings(names)
	var b strings.Builder
	for _, v := range names {
		b.WriteString(v + "'=")
		if D.VarDeriv[v] != nil {
			b.WriteString(D.VarDeriv[v].String())
		}
		b.WriteString(";")
	}
	return b.String()
}

// integratorInputKey renders what the integrator is handed, for telling a repeat from a new input:
// the polynomials, the variables, the derivation, and the field's base variable, generators and own
// derivation. It is coarser than the memo's key (constants and flags of the field are left out), so
// two calls that differ only there would be reported as a repeat, the conservative direction.
func integratorInputKey(fNum, fDen, minimalPoly *polynomial.PolyOverField, baseVar, extVar string, D *polynomial.DiffOperator, field *polynomial.DifferentialField) string {
	key := "base=" + baseVar + " ext=" + extVar + " F=" + minimalPoly.String() + " num=" + fNum.String() + " den=" + fDen.String() + " D{" + renderDerivation(D) + "}"
	if field == nil {
		return key + " field=nil"
	}
	key += " field{base=" + field.BaseVar
	for _, e := range field.Extensions {
		if e == nil {
			continue
		}
		key += " " + e.Var
		if e.MinimalPoly != nil {
			key += ":" + e.MinimalPoly.String()
		}
	}
	return key + " D{" + renderDerivation(field.DerivOp) + "}}"
}

// recordAlgebraicIntegratorRuns wraps the registered integrator for the duration of the test and
// counts, per input (integratorInputKey), the runs that came through callSite.
func recordAlgebraicIntegratorRuns(t *testing.T, callSite string) *integratorRuns {
	t.Helper()
	prev := polynomial.AlgebraicIntegratorForTest()
	if prev == nil {
		t.Fatal("no algebraic integrator registered")
	}
	rec := &integratorRuns{memo: map[string]int{}}
	polynomial.RegisterAlgebraicIntegrator(func(fNum, fDen, minimalPoly *polynomial.PolyOverField, baseVar, extVar string, D *polynomial.DiffOperator, field *polynomial.DifferentialField, tracer polynomial.Tracer) (*polynomial.IntegrationResult, error) {
		key := integratorInputKey(fNum, fDen, minimalPoly, baseVar, extVar, D, field)
		viaMemo := calledThrough(callSite)
		rec.mu.Lock()
		if viaMemo {
			rec.memo[key]++
		} else {
			rec.direct++
		}
		rec.mu.Unlock()
		return prev(fNum, fDen, minimalPoly, baseVar, extVar, D, field, tracer)
	})
	t.Cleanup(func() { polynomial.RegisterAlgebraicIntegrator(prev) })
	return rec
}

// TestCompositumRoutesShareTheAlgebraicCoreMemoS3x40: in one request no input reaches the registered
// algebraic integrator twice through callAlgebraicIntegrator, and the printed answer is the one
// printed before the memo was shared.
func TestCompositumRoutesShareTheAlgebraicCoreMemoS3x40(t *testing.T) {
	for _, tc := range compositumCoreMemoCases {
		tc := tc
		t.Run(tc.name, func(t *testing.T) {
			rec := recordAlgebraicIntegratorRuns(t, coreMemoCallSite)
			out, err := polynomial.IntegrateString(tc.expr, "x")
			if err != nil {
				t.Fatalf("IntegrateString(%q): %v", tc.expr, err)
			}
			if out != tc.want {
				t.Errorf("the printed answer changed.\n got: %s\nwant: %s", out, tc.want)
			}
			rec.mu.Lock()
			defer rec.mu.Unlock()
			total := 0
			var repeats []string
			for key, n := range rec.memo {
				total += n
				if n > 1 {
					repeats = append(repeats, key)
				}
			}
			sort.Strings(repeats)
			for _, key := range repeats {
				t.Errorf("the algebraic integrator ran %d times on one input in one request:\n%s", rec.memo[key], key)
			}
			if len(rec.memo) == 0 {
				t.Errorf("the request no longer reaches the algebraic integrator through callAlgebraicIntegrator; this case does not test the memo")
			}
			t.Logf("%d runs on %d distinct inputs through the memo, %d direct", total, len(rec.memo), rec.direct)
		})
	}
}
