package polynomial

import (
	"strings"
	"testing"

	"ferratica/parser"
)

// builtForHyperbolicTest builds expr over Q(x) and returns the integrand over the top generator
// with the builder's field.
func builtForHyperbolicTest(t *testing.T, expr string, params ...string) (*PolyOverField, *PolyOverField, *DifferentialField) {
	t.Helper()
	parsed, errs := parser.Parse(expr)
	if len(errs) > 0 {
		t.Fatalf("parse %s: %v", expr, errs)
	}
	fb := NewFieldBuilderWithParams("x", params)
	rf, err := fb.Build(parsed)
	if err != nil {
		t.Fatalf("build %s: %v", expr, err)
	}
	top := fb.Field.GetTopVariable()
	return convertPolyMVToPolyOverField(rf.Num, top), convertPolyMVToPolyOverField(rf.Den, top), fb.Field
}

// The field the integrator works in after its hyperbolic phase, as Integrate computes it: the
// rewrite runs only when the integrand has a hyperbolic symbol.
func afterHyperbolicPhase(t *testing.T, num, den *PolyOverField, field *DifferentialField) (*PolyOverField, *PolyOverField, *DifferentialField) {
	t.Helper()
	if !hasHyperbolicFunctions(num, den) {
		return num, den, field
	}
	n, d, f, err := RewriteHyperbolicToExponential(num, den, cloneDifferentialField(field))
	if err != nil {
		t.Fatalf("rewrite: %v", err)
	}
	return n, d, f
}

func TestSurvivingHyperbolicPlaceholder(t *testing.T) {
	for _, tc := range []struct {
		expr string
		want string
	}{
		// Rewritten in full: every hyperbolic call of x is in the integrand.
		{"(x*sinh(x)/cosh(x)-2)/sqrt(x^2+cosh(x))", ""},
		{"x*sinh(x)", ""},
		{"sinh(x)^(3/2)/x^3", ""},
		// No hyperbolic call at all, and one whose argument is a constant.
		{"x*exp(x)/sqrt(x^2+exp(x))", ""},
		{"x/sqrt(x^2+cosh(2))", ""},
		// cosh(x) only under the radical: not rewritten, or rewritten around it.
		{"1/sqrt(x^2+cosh(x))", "cosh(x)"},
		{"1/(x*sqrt(cosh(x)))", "cosh(x)"},
		{"x*cosh(x)^(1/3)", "cosh(x)"},
		{"sinh(x)/sqrt(x^2+cosh(x))", "cosh(x)"},
		{"sinh(x)/sqrt(x^2+cosh(2*x))", "cosh(2*x)"},
		// 2*sqrt(cosh(x)) is 2*y: the integrand (x*sinh(x) + 2*y^2)/y has no cosh(x) outside y.
		{"x*sinh(x)/sqrt(cosh(x))+2*sqrt(cosh(x))", "cosh(x)"},
	} {
		t.Run(tc.expr, func(t *testing.T) {
			num, den, field := builtForHyperbolicTest(t, tc.expr)
			num, den, field = afterHyperbolicPhase(t, num, den, field)
			if got := survivingHyperbolicPlaceholder(num, den, field); got != tc.want {
				t.Fatalf("placeholder left in the working field: got %q, want %q", got, tc.want)
			}
		})
	}
}

func TestSurvivingHyperbolicPlaceholderOfAConstantArgument(t *testing.T) {
	num, den, field := builtForHyperbolicTest(t, "x*cosh(a)/sqrt(x^2+cosh(a))", "a")
	if got := survivingHyperbolicPlaceholder(num, den, field); got != "" {
		t.Fatalf("cosh(a) is a constant, got %q", got)
	}
	if got := survivingHyperbolicPlaceholder(nil, nil, nil); got != "" {
		t.Fatalf("no field: got %q", got)
	}
}

// The table of simple hyperbolic integrands answers before the rewrite, in the placeholders. Its
// exact check in that field never passed (it read D(result) = 0): the record must stay
// inconclusive and name the symbol, and the answer must keep the verdict it gets afterwards from
// its rendered form.
func TestHyperbolicTableAnswerIsCheckedFromItsRenderedForm(t *testing.T) {
	for _, tc := range []struct{ expr, symbol string }{
		{"sinh(x)", "sinh(x)"},
		{"tanh(x)", "tanh(x)"},
		{"coth(x)", "coth(x)"},
	} {
		t.Run(tc.expr, func(t *testing.T) {
			opts := DefaultIntegrateOptions()
			opts.Verify = true
			core, err := integrateExprExactCore(tc.expr, "x", opts, NoOpTracer{})
			if err != nil || core == nil || core.Result == nil || core.Verification == nil {
				t.Fatalf("exact core: %v, %+v", err, core)
			}
			if core.Result.WorkingNum != nil {
				t.Fatalf("the rewrite ran; this is not a table answer and the test proves nothing")
			}
			ver := core.Verification
			if ver.Kind() != VerdictInconclusive || !strings.HasPrefix(ver.Details, placeholderFieldNotCheckedDetail) ||
				!strings.Contains(ver.Details, tc.symbol) {
				t.Fatalf("exact core record = %v %q, want inconclusive naming %s", ver.Kind(), ver.Details, tc.symbol)
			}
			o, err := IntegrateExpr(tc.expr, "x", nil)
			if err != nil || o == nil {
				t.Fatalf("IntegrateExpr: %v, %v", o, err)
			}
			if o.Status != IntegrationStatusSuccess || o.Semantics != IntegrationSemanticProvedElementary ||
				o.Certificate == nil || !o.Certificate.Verified {
				t.Fatalf("outcome = %v/%v, certificate %+v; want a verified elementary answer", o.Status, o.Semantics, o.Certificate)
			}
		})
	}
}
