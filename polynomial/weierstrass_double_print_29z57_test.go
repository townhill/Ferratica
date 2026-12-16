package polynomial

import (
	"strings"
	"testing"
)

// Ferratica-29z57: formatExactCoreForService formatted the exact-core result BEFORE
// applyWeierstrassPostProcess had converted its tan(x/2) rational part to sin/cos form, so the
// rational part was printed twice (tan form inside the formatted string, trig form as
// TrigRational) and the shared core.Result was mutated (rational part zeroed) for every later
// consumer. The fix post-processes a shallow copy first and formats the copy.

// weierstrassCore29z57 builds the exact core for expr and asserts that its rational part is
// written in a non-trivial Weierstrass variable, so the test exercises the bug path.
func weierstrassCore29z57(t *testing.T, expr string) *integrationExactCore {
	t.Helper()
	core, err := integrateExprExactCore(expr, "x", DefaultIntegrateOptions(), NoOpTracer{})
	if err != nil || core == nil || core.Result == nil {
		t.Fatalf("%s: exact core failed: err=%v core=%v", expr, err, core != nil)
	}
	r := core.Result
	if r.RationalPartNum == nil || r.RationalPartNum.IsZero() || r.RationalPartDen == nil ||
		r.RationalPartNum.Var == "" || r.RationalPartNum.Var == "x" {
		t.Fatalf("%s: fixture lost its Weierstrass rational part (num=%v)", expr, r.RationalPartNum)
	}
	return core
}

var weierstrassDoublePrintCases29z57 = []string{
	"x*sin(x)",
	"x*cos(x)",
	"x^2*sin(x)",
	"x*sin(2*x)",
	"x*cos(2*x)",
	"(x+1)*sin(x)",
	"x^3*cos(x)",
	"x*sin(x)^2",
}

func TestWeierstrassDoublePrintFormatExactCoreForService29z57(t *testing.T) {
	for _, expr := range weierstrassDoublePrintCases29z57 {
		expr := expr
		t.Run(expr, func(t *testing.T) {
			core := weierstrassCore29z57(t, expr)
			out := formatExactCoreForService(core, "x", DefaultIntegrateOptions())
			t.Logf("formatted: %s", out)
			if strings.Contains(out, "tan(") {
				t.Errorf("Weierstrass tan form leaked next to the trig form (rational part printed twice): %s", out)
			}
			if !numericVerifyDerivative(t, expr, out, "x") {
				t.Errorf("d/dx of the formatted answer is not the integrand (doubled rational part differentiates to 2x): %s", out)
			}
		})
	}
}

func TestWeierstrassDoublePrintExactStringX_SinX29z57(t *testing.T) {
	core := weierstrassCore29z57(t, "x*sin(x)")
	got := formatExactCoreForService(core, "x", DefaultIntegrateOptions())
	if want := "(-x)*cos(x) + sin(x)"; got != want {
		t.Fatalf("formatted answer = %q, want %q", got, want)
	}
}

// The service formatter must not consume the shared core: a second consumer (the heuristic
// comparison, the structured fallbacks) still needs the rational part.
func TestWeierstrassDoublePrintDoesNotMutateCore29z57(t *testing.T) {
	for _, expr := range weierstrassDoublePrintCases29z57 {
		expr := expr
		t.Run(expr, func(t *testing.T) {
			core := weierstrassCore29z57(t, expr)
			numBefore, denBefore := core.Result.RationalPartNum.String(), core.Result.RationalPartDen.String()
			numPtr, denPtr := core.Result.RationalPartNum, core.Result.RationalPartDen
			first := formatExactCoreForService(core, "x", DefaultIntegrateOptions())
			if got := core.Result.RationalPartNum.String(); got != numBefore {
				t.Errorf("RationalPartNum mutated: %q -> %q", numBefore, got)
			}
			if got := core.Result.RationalPartDen.String(); got != denBefore {
				t.Errorf("RationalPartDen mutated: %q -> %q", denBefore, got)
			}
			if core.Result.RationalPartNum != numPtr || core.Result.RationalPartDen != denPtr {
				t.Errorf("core.Result rational-part pointers were replaced")
			}
			// Idempotence: a mutated core would format differently the second time.
			if second := formatExactCoreForService(core, "x", DefaultIntegrateOptions()); second != first {
				t.Errorf("second call differs from first:\n first: %s\nsecond: %s", first, second)
			}
		})
	}
}

// No Weierstrass part: the output is exactly what it was before the change.
func TestWeierstrassDoublePrintNoWeierstrassPartUnchanged29z57(t *testing.T) {
	cases := []struct{ expr, want string }{
		{"x*exp(x)", "((x^2 - x)*exp(x))/x"},
		{"1/(x^2+1)", "arctan(x)"},
		{"1/(2+cos(x))", "2/sqrt(3)*arctan(tan((1/2)*x)/sqrt(3))"},
		{"1/sin(x)", "log(tan((1/2)*x))"},
	}
	for _, c := range cases {
		c := c
		t.Run(c.expr, func(t *testing.T) {
			core, err := integrateExprExactCore(c.expr, "x", DefaultIntegrateOptions(), NoOpTracer{})
			if err != nil || core == nil || core.Result == nil {
				t.Fatalf("exact core failed: %v", err)
			}
			if got := formatExactCoreForService(core, "x", DefaultIntegrateOptions()); got != c.want {
				t.Errorf("formatted = %q, want %q", got, c.want)
			}
		})
	}
}

// The structured special-function fallbacks post-process the Weierstrass part too; a route that
// declines must leave the shared core intact for the consumers that run after it.
func TestWeierstrassDoublePrintStructuredFallbackDoesNotMutateCore29z57(t *testing.T) {
	for _, expr := range weierstrassDoublePrintCases29z57 {
		expr := expr
		t.Run(expr, func(t *testing.T) {
			core := weierstrassCore29z57(t, expr)
			numBefore, denBefore := core.Result.RationalPartNum.String(), core.Result.RationalPartDen.String()
			outcome, ok := tryStructuredSpecialFunctionOutcome(expr, "x", core, DefaultIntegrateOptions(), nil)
			if ok {
				t.Logf("structured route accepted %s: %s", expr, outcome.Formatted)
			}
			if got := core.Result.RationalPartNum.String(); got != numBefore {
				t.Errorf("RationalPartNum mutated by the structured fallbacks: %q -> %q", numBefore, got)
			}
			if got := core.Result.RationalPartDen.String(); got != denBefore {
				t.Errorf("RationalPartDen mutated by the structured fallbacks: %q -> %q", denBefore, got)
			}
		})
	}
}
