package polynomial

import (
	"math/cmplx"
	"strings"
	"testing"
	"time"

	"ferratica/ast"
	"ferratica/internal/loadbudget"
	"ferratica/parser"
)

// Ferratica-k4jxt: ∫ dx/sqrt(x^2 + exp(sqrt(2)*x)) was Undecided while its constant-free
// twin ∫ dx/sqrt(x^2/2 + exp(x)) is proved non-elementary.

type k4jxtCase struct {
	expr   string
	params []string
}

// k4jxtRescalable: a rescaling of x, of the exponential and of the radicand removes every constant.
var k4jxtRescalable = []k4jxtCase{
	{"1/sqrt(x^2+exp(sqrt(2)*x))", nil}, // the requested integral
	{"1/sqrt(x^2+exp(sqrt(3)*x))", nil},
	{"1/sqrt(x^2+exp(-sqrt(2)*x))", nil},
	{"x/sqrt(x^2+exp(sqrt(2)*x))", nil},
	{"1/sqrt(x^2+exp((sqrt(2)+sqrt(3))*x))", nil},
	{"x/(x^2+exp(2^(1/3)*x))^(1/3)", nil}, // a cube root, and a constant of degree 3
	{"1/sqrt(x^2+exp(a*x))", []string{"a"}},
	{"1/sqrt(x^2+exp(pi*x))", nil},
	{"1/sqrt(x^2+exp(e*x))", nil},
	{"1/sqrt(x^2+exp(log(2)*x))", nil},
	{"1/sqrt(x+exp(sqrt(2)*x))", nil},               // the exponential is divided by a constant too
	{"1/sqrt(x^2+a*exp(x))", []string{"a"}},         // only the exponential is rescaled
	{"1/sqrt(x^2+exp(sqrt(2)*x+a))", []string{"a"}}, // eta(0) is not 0
	{"1/sqrt(x^2+exp(sqrt(2)*x+2*x^2))", nil},       // lambda from the ratio of two coefficients of eta
	{"x^3/sqrt(1+exp(a*x+b))", []string{"a", "b"}},
	// The exponential spelled as a power: lambda = log(2), or sqrt(2)*log(2).
	{"1/sqrt(x^2+2^x)", nil},
	{"1/sqrt(x^2+2^(sqrt(2)*x))", nil},
}

// k4jxtPlanOnly has a rescaling, but its request never reaches the route: the radical of a
// parameter is renamed by an earlier route, which runs the integrator as an inner request.
var k4jxtPlanOnly = []k4jxtCase{
	{"1/sqrt(x^2+exp(sqrt(a)*x))", []string{"a"}},
}

// k4jxtBindings are the parameter values of the numeric checks.
var k4jxtBindings = map[string]complex128{"a": 1.3, "b": 0.7}

func k4jxtParse(t *testing.T, text string) ast.Expr {
	t.Helper()
	e, errs := parser.Parse(text)
	if len(errs) > 0 || e == nil {
		t.Fatalf("parse %q: %v", text, errs)
	}
	return e
}

func k4jxtValue(t *testing.T, e ast.Expr, x complex128, extra map[string]complex128) complex128 {
	t.Helper()
	env := map[string]complex128{"x": x}
	for name, v := range k4jxtBindings {
		env[name] = v
	}
	for name, v := range extra {
		env[name] = v
	}
	out, err := cdEval(e, "x", env)
	if err != nil {
		t.Fatalf("evaluating %s at x=%v: %v", formatExpr(e), x, err)
	}
	return out.v
}

func k4jxtPlan(t *testing.T, tc k4jxtCase) (*expRadicalRescalePlan, bool) {
	t.Helper()
	return planExpRadicalRescale(k4jxtParse(t, tc.expr), "x", tc.params)
}

// The request is decided, by this route, as proved non-elementary.
func TestExpRadicalRescaleVerdictK4jxt(t *testing.T) {
	for _, tc := range k4jxtRescalable {
		t.Run(tc.expr, func(t *testing.T) {
			o, err := IntegrateExpr(tc.expr, "x", &IntegrateOptions{Params: tc.params})
			if err != nil || o == nil {
				t.Fatalf("IntegrateExpr: outcome %v, error %v", o, err)
			}
			if o.Status != IntegrationStatusNonElementary || o.Semantics != IntegrationSemanticProvedNonElementary {
				t.Fatalf("want a proved non-elementary verdict, got %s/%s: %s", o.Status, o.Semantics, o.Formatted)
			}
			if o.Certificate == nil || o.Certificate.Method != expRadicalRescaleMethod {
				t.Fatalf("the verdict did not come from the rescaling route: %#v", o.Certificate)
			}
			if !strings.Contains(o.Certificate.Reason, "Theorem 5.5.3") {
				t.Fatalf("the certificate does not cite its theorem: %s", o.Certificate.Reason)
			}
		})
	}
}

// The plan's identities, numerically and on the printed forms. With t = lambda*x and
// T = exp(eta(x))/kappa = (exp(e0)/kappa)*exp(eta~(t)), the integrand is a constant times the image
// integrand written with T. So integrand(x) / image(t, exp(eta~) -> K0*exp(eta~)) does not depend on x.
func TestExpRadicalRescalePlanIdentityK4jxt(t *testing.T) {
	samples := []complex128{0.4, 1.1, 1.9, 2.6}
	for _, tc := range append(append([]k4jxtCase{}, k4jxtRescalable...), k4jxtPlanOnly...) {
		t.Run(tc.expr, func(t *testing.T) {
			plan, ok := k4jxtPlan(t, tc)
			if !ok {
				t.Fatalf("no rescaling found")
			}
			if plan.legend != "" {
				t.Fatalf("a constant was left under its builder name: %s", plan.legend)
			}
			// The image has rational coefficients only: no parameter, no pi, no e, no radical of a number.
			image := k4jxtParse(t, plan.image)
			if names := extractSymbolicParams(image, "x"); len(names) != 0 {
				t.Fatalf("the image %s still has the symbols %v", plan.image, names)
			}
			if _, again := planExpRadicalRescale(image, "x", nil); again {
				t.Fatalf("the image %s is rescaled again: the route would re-enter itself", plan.image)
			}
			constant := func(text string) complex128 { return k4jxtValue(t, k4jxtParse(t, text), 0.5, nil) }
			lambda, kappa, shift := constant(plan.lambda), constant(plan.kappa), constant(plan.shift)
			if lambda == 0 || kappa == 0 || constant(plan.c) == 0 || constant(plan.scale) == 0 {
				t.Fatalf("a rescaling constant prints as zero: %+v", plan)
			}
			imageInT := mapExprAST(image, func(n ast.Expr) ast.Expr {
				if call, isCall := n.(*ast.CallExpr); isCall && call.Callee != nil && call.Callee.Name == "exp" {
					return ast.NewMul(ast.NewVar("kzero"), call)
				}
				return n
			})
			integrand := k4jxtParse(t, tc.expr)
			extra := map[string]complex128{"kzero": cmplx.Exp(shift) / kappa}
			var first complex128
			for i, x := range samples {
				ratio := k4jxtValue(t, integrand, x, nil) / k4jxtValue(t, imageInT, lambda*x, extra)
				if cmplx.IsNaN(ratio) || cmplx.IsInf(ratio) || ratio == 0 {
					t.Fatalf("unusable sample x=%v: ratio %v", x, ratio)
				}
				if i == 0 {
					first = ratio
					continue
				}
				if d := cmplx.Abs(ratio - first); d > 1e-10*cmplx.Abs(first) {
					t.Fatalf("integrand/image is not constant: %v at x=%v against %v at x=%v (image %s, lambda %s, kappa %s, shift %s)",
						ratio, x, first, samples[0], plan.image, plan.lambda, plan.kappa, plan.shift)
				}
			}
		})
	}
}

// Shapes the claim does not cover are declined, whatever the image would be.
func TestExpRadicalRescaleDeclinesK4jxt(t *testing.T) {
	for _, tc := range []struct {
		why string
		k4jxtCase
	}{
		{"no constant to remove", k4jxtCase{"1/sqrt(x^2+exp(x))", nil}},
		{"a constant no rescaling removes", k4jxtCase{"1/sqrt(x^2+a*x+exp(x))", []string{"a"}}},
		{"two independent constants in eta", k4jxtCase{"1/sqrt(x^2+exp(sqrt(2)*x+sqrt(3)*x^2))", nil}},
		{"lambda = 2^(1/4) is not in the constant field", k4jxtCase{"1/sqrt(x^2+exp(sqrt(2)*x^2))", nil}},
		{"two powers of the radical", k4jxtCase{"x+1/sqrt(x^2+exp(sqrt(2)*x))", nil}},
		{"no radical in the integrand", k4jxtCase{"x*exp(sqrt(2)*x)", nil}},
		{"a logarithm in the tower", k4jxtCase{"log(x)/sqrt(x^2+exp(sqrt(2)*x))", nil}},
		{"two exponentials", k4jxtCase{"1/sqrt(exp(x^2)+exp(sqrt(2)*x))", nil}},
		// exp(1) = e: two constants of the builder, which it carries as independent symbols.
		{"two related builder constants", k4jxtCase{"1/sqrt((exp(1)-e+1)*x^2+exp(e*x))", nil}},
		{"two builder constants", k4jxtCase{"1/sqrt(pi*x^2+exp(e*x))", nil}},
		// log(x^2) - 2*log(x) is a constant of the builder that is 0 for Re x > 0.
		{"a locally constant builder constant", k4jxtCase{"(log(x^2)-2*log(x)+1)/sqrt(x^2+exp(sqrt(2)*x))", nil}},
	} {
		t.Run(tc.why, func(t *testing.T) {
			if plan, ok := k4jxtPlan(t, tc.k4jxtCase); ok {
				t.Fatalf("%s was rescaled to %s", tc.expr, plan.image)
			}
		})
	}
}

// The route runs last, on the outermost undecided request, within its deadline, and passes on
// nothing but a proof.
func TestExpRadicalRescaleRunsOnlyAfterFailureK4jxt(t *testing.T) {
	const expr = "1/sqrt(x^2+exp(sqrt(2)*x))"
	undecided := func() *IntegrationOutcome {
		return &IntegrationOutcome{Formatted: "Non-elementary integral", Status: IntegrationStatusUnsupported}
	}
	out, ok := expRadicalRescaleVerdictOutcome(expr, "x", &IntegrateOptions{}, undecided())
	if !ok || out.Status != IntegrationStatusNonElementary || out.Semantics != IntegrationSemanticProvedNonElementary {
		t.Fatalf("an Undecided outcome was not upgraded: %#v, %v", out, ok)
	}
	if out.Certificate == nil || out.Certificate.Verified {
		t.Fatalf("a verdict carries no verified antiderivative: %#v", out.Certificate)
	}
	answered := &IntegrationOutcome{Formatted: "log(x)", Status: IntegrationStatusSuccess, Semantics: IntegrationSemanticProvedElementary}
	if _, ok := expRadicalRescaleVerdictOutcome(expr, "x", &IntegrateOptions{}, answered); ok {
		t.Fatalf("the route replaced an answer")
	}
	if _, ok := expRadicalRescaleVerdictOutcome(expr, "x", nil, undecided()); ok {
		t.Fatalf("the route ran without options")
	}
	if _, ok := expRadicalRescaleVerdictOutcome(expr, "x", &IntegrateOptions{nestedWork: true}, undecided()); ok {
		t.Fatalf("the route ran inside another request")
	}
	expired := &IntegrateOptions{deadlineNano: time.Now().Add(-time.Second).UnixNano()}
	if _, ok := expRadicalRescaleVerdictOutcome(expr, "x", expired, undecided()); ok {
		t.Fatalf("the route ran past the request's deadline")
	}
	// The image of this integrand is elementary (it is the reported integral of k4jxt, up to a
	// constant). An elementary image proves nothing here, so the route must stay silent.
	if out, ok := expRadicalRescaleVerdictOutcome("(sqrt(2)*x-2)/sqrt(x^2+exp(sqrt(2)*x))", "x", &IntegrateOptions{}, undecided()); ok {
		t.Fatalf("an elementary image became a verdict: %s", out.Certificate.Reason)
	}
}

// The proof is found before the parallel-Risch searches and switches them off. On this integrand
// their Darboux search used the whole 20 s time limit of the command line, so the request ended
// Undecided although the image x/sqrt(1+exp(x)) is proved non-elementary in a fraction of a second.
func TestExpRadicalRescaleSkipsElementarySearchK4jxt(t *testing.T) {
	const expr = "x/sqrt(1+exp(sqrt(2)*x))"
	plan, ok := planExpRadicalRescale(k4jxtParse(t, expr), "x", nil)
	if !ok {
		t.Fatalf("no rescaling planned for %s", expr)
	}
	imageRequests := 0
	previous := innerIntegrateExprFn
	innerIntegrateExprFn = func(inner, variable string, opts *IntegrateOptions, tracers ...Tracer) (*IntegrationOutcome, error) {
		if inner == plan.image {
			imageRequests++
		}
		return previous(inner, variable, opts, tracers...)
	}
	defer func() { innerIntegrateExprFn = previous }()

	t.Run("proof, once per request", func(t *testing.T) {
		imageRequests = 0
		opts := &IntegrateOptions{}
		if !expRadicalRescaleExcludesElementary(expr, "x", opts) {
			t.Fatalf("no proof for %s", expr)
		}
		undecided := &IntegrationOutcome{Formatted: "Non-elementary integral", Status: IntegrationStatusUnsupported}
		if _, ok := expRadicalRescaleVerdictOutcome(expr, "x", opts, undecided); !ok {
			t.Fatalf("the closing hook did not return the verdict of the proof")
		}
		if imageRequests != 1 {
			t.Fatalf("the image went to the exact core %d times, want 1", imageRequests)
		}
	})
	t.Run("no proof, no skip", func(t *testing.T) {
		expired := &IntegrateOptions{deadlineNano: time.Now().Add(-time.Second).UnixNano()}
		for name, got := range map[string]bool{
			"no options":         expRadicalRescaleExcludesElementary(expr, "x", nil),
			"nested request":     expRadicalRescaleExcludesElementary(expr, "x", &IntegrateOptions{nestedWork: true}),
			"expired deadline":   expRadicalRescaleExcludesElementary(expr, "x", expired),
			"elementary image":   expRadicalRescaleExcludesElementary("(sqrt(2)*x-2)/sqrt(x^2+exp(sqrt(2)*x))", "x", &IntegrateOptions{}),
			"no constant":        expRadicalRescaleExcludesElementary("x/sqrt(1+exp(x))", "x", &IntegrateOptions{}),
			"no radical":         expRadicalRescaleExcludesElementary("x*exp(sqrt(2)*x)", "x", &IntegrateOptions{}),
			"second exponential": expRadicalRescaleExcludesElementary("x/sqrt(1+exp(sqrt(2)*x)+exp(sqrt(3)*x))", "x", &IntegrateOptions{}),
		} {
			if got {
				t.Errorf("%s: the elementary searches were switched off without a proof", name)
			}
		}
	})
	t.Run("end to end within the time limit", func(t *testing.T) {
		imageRequests = 0
		limit := loadbudget.Scale(60 * time.Second)
		start := time.Now()
		o, err := IntegrateExpr(expr, "x", &IntegrateOptions{TimeLimit: limit})
		if err != nil || o == nil {
			t.Fatalf("IntegrateExpr: outcome %v, error %v (after %s of %s)", o, err, time.Since(start).Round(time.Millisecond), limit)
		}
		if !outcomeProvesNonElementary(o) || o.Certificate == nil || o.Certificate.Method != expRadicalRescaleMethod {
			t.Fatalf("want the rescaling verdict, got %s/%s: %s", o.Status, o.Semantics, o.Formatted)
		}
		if imageRequests != 1 {
			t.Fatalf("the image went to the exact core %d times, want 1", imageRequests)
		}
	})
}

// The elementary sibling keeps its answer, and its image is not sent to the exact core: the core
// has answered, so no proof can exist (17 times the cost on a cube-root request before the gate).
func TestExpRadicalRescaleKeepsElementaryAnswerK4jxt(t *testing.T) {
	for _, expr := range []string{
		"(sqrt(2)*x-2)/sqrt(x^2+exp(sqrt(2)*x))",
		"(a*x-2)/sqrt(x^2+exp(a*x))",
		"(sqrt(2)*x-3)/(x^3+exp(sqrt(2)*x))^(1/3)",
		"(2*x+sqrt(2)*exp(sqrt(2)*x))/(2*sqrt(x^2+exp(sqrt(2)*x)))", // d/dx sqrt(x^2+exp(sqrt(2)*x))
	} {
		t.Run(expr, func(t *testing.T) {
			plan, ok := planExpRadicalRescale(k4jxtParse(t, expr), "x", extractSymbolicParams(k4jxtParse(t, expr), "x"))
			if !ok {
				t.Fatalf("the test needs an integrand the route can rescale")
			}
			imageRequests := 0
			previous := innerIntegrateExprFn
			innerIntegrateExprFn = func(inner, variable string, opts *IntegrateOptions, tracers ...Tracer) (*IntegrationOutcome, error) {
				if inner == plan.image {
					imageRequests++
				}
				return previous(inner, variable, opts, tracers...)
			}
			defer func() { innerIntegrateExprFn = previous }()

			o, err := IntegrateExpr(expr, "x", nil)
			if err != nil || o == nil {
				t.Fatalf("IntegrateExpr: outcome %v, error %v", o, err)
			}
			if o.Status != IntegrationStatusSuccess || outcomeProvesNonElementary(o) {
				t.Fatalf("want an answer, got %s/%s: %s", o.Status, o.Semantics, o.Formatted)
			}
			if imageRequests != 0 {
				t.Fatalf("the image %s went to the exact core %d times on an answered request", plan.image, imageRequests)
			}
		})
	}
}

// log(x^2) - 2*log(x) is a constant of the builder that is 0 on Re x > 0, so on that half plane each
// integrand below is its first term alone, an exact derivative. A proof that treated the constant as
// an indeterminate would call them non-elementary (polynomial/residue_criterion_verdict.go, point 2).
func TestExpRadicalRescaleLocallyConstantTermK4jxt(t *testing.T) {
	const kernel = "(log(x^2)-2*log(x))/sqrt(x^2+exp(sqrt(2)*x))"
	for _, expr := range []string{
		"(2*x+sqrt(2)*exp(sqrt(2)*x))/(2*sqrt(x^2+exp(sqrt(2)*x))) + " + kernel, // d/dx sqrt(x^2+exp(sqrt(2)*x))
		"(sqrt(2)*x-2)/sqrt(x^2+exp(sqrt(2)*x)) + " + kernel,
		kernel,
	} {
		t.Run(expr, func(t *testing.T) {
			o, err := IntegrateExpr(expr, "x", &IntegrateOptions{TimeLimit: loadbudget.Scale(60 * time.Second)})
			if err != nil && o == nil {
				return // undecided at the time limit claims nothing
			}
			if outcomeProvesNonElementary(o) {
				t.Fatalf("a locally constant term was treated as an indeterminate: %s", o.Certificate.Reason)
			}
		})
	}
}

// A verdict whose rescaling constants carry a parameter says where it holds: at a = 0 the
// integrand 1/sqrt(x^2+exp(a*x)) is 1/sqrt(x^2+1), which is elementary.
func TestExpRadicalRescaleParametricAssumptionK4jxt(t *testing.T) {
	nonzero := func(o *IntegrationOutcome) string {
		for _, a := range o.Assumptions {
			if a.Kind == "parameters" && strings.Contains(a.Text, "nonzero") {
				return a.Text
			}
		}
		return ""
	}
	for _, tc := range []struct {
		expr   string
		params []string
		names  []string // what the assumption must name; nil for no assumption
	}{
		{"1/sqrt(x^2+exp(a*x))", []string{"a"}, []string{"a"}},
		{"1/sqrt(x^2+a*exp(x))", []string{"a"}, []string{"a"}},
		{"x^3/sqrt(1+exp(a*x+b))", []string{"a", "b"}, []string{"a"}},
		{"1/sqrt(x^2+exp(sqrt(2)*x))", nil, nil},
		{"1/sqrt(x^2+exp(pi*x))", nil, nil},
	} {
		t.Run(tc.expr, func(t *testing.T) {
			o, err := IntegrateExpr(tc.expr, "x", &IntegrateOptions{Params: tc.params})
			if err != nil || o == nil || !outcomeProvesNonElementary(o) {
				t.Fatalf("want a proved verdict, got %v, error %v", o, err)
			}
			text := nonzero(o)
			if tc.names == nil {
				if text != "" {
					t.Fatalf("an assumption on a verdict without parameters: %s", text)
				}
				return
			}
			for _, name := range tc.names {
				if !strings.Contains(text, name) {
					t.Fatalf("the assumption %q does not name %s", text, name)
				}
			}
			if !strings.Contains(o.Certificate.Reason, text) {
				t.Fatalf("the certificate does not state the assumption %q: %s", text, o.Certificate.Reason)
			}
		})
	}
}

// The shape test that decides whether a field is built at all.
func TestContainsExponentialOfVariableK4jxt(t *testing.T) {
	for expr, want := range map[string]bool{
		"exp(sqrt(2)*x)":          true,
		"1/sqrt(x^2+2^(x/3))":     true,
		"sqrt(e^(a+b*x))/x":       true,
		"-log(1+exp(-x))":         true,
		"exp(a)*sqrt(x)":          false,
		"x^2+2^a":                 false,
		"sqrt(x^2+1)*log(exp(a))": false,
	} {
		if got := containsExponentialOfVariable(k4jxtParse(t, expr), "x"); got != want {
			t.Errorf("containsExponentialOfVariable(%s) = %v, want %v", expr, got, want)
		}
	}
}

// Ferratica-k4jxt: which constant symbols behave as indeterminates at their values.
func TestIndeterminatesAtTheirValuesK4jxt(t *testing.T) {
	build := func(expr string, params ...string) *FieldBuilder {
		t.Helper()
		fb := NewFieldBuilderWithParams("x", params)
		if _, err := fb.Build(k4jxtParse(t, expr)); err != nil {
			t.Fatalf("build %s: %v", expr, err)
		}
		return fb
	}
	builderConstants := func(fb *FieldBuilder) []string {
		var out []string
		for name, isConst := range fb.Field.DerivOp.ConstantVars {
			if isConst && !fb.Field.FreeParameters.IsDeclared(name) {
				out = append(out, name)
			}
		}
		return out
	}
	for _, tc := range []struct {
		expr   string
		params []string
		count  int // builder constants expected
		want   bool
	}{
		{"a*x+b", []string{"a", "b"}, 0, true},
		{"pi*x", nil, 1, true},
		{"e*x+a", []string{"a"}, 1, true},
		{"log(2)*x", nil, 1, true},
		{"log(2/3)*x", nil, 1, true},
		{"pi*x+e", nil, 2, false},       // nothing is known about pi and e together
		{"exp(1)*x-e*x", nil, 2, false}, // equal numbers under two names
		{"exp(1)*x", nil, 1, true},      // exp(r) is transcendental for rational r != 0 (Lindemann)
		{"exp(-2/3)*x", nil, 1, true},
	} {
		t.Run(tc.expr, func(t *testing.T) {
			fb := build(tc.expr, tc.params...)
			constants := builderConstants(fb)
			if len(constants) != tc.count {
				t.Fatalf("the builder made the constants %v, want %d of them", constants, tc.count)
			}
			names := append(append([]string{}, tc.params...), constants...)
			if got := fb.Field.FreeParameters.IndeterminatesAtTheirValues(names); got != tc.want {
				t.Fatalf("IndeterminatesAtTheirValues(%v) = %v, want %v", names, got, tc.want)
			}
		})
	}
	var none *ParameterRegistry
	if !none.IndeterminatesAtTheirValues(nil) || none.IndeterminatesAtTheirValues([]string{"a"}) {
		t.Fatalf("a nil registry must accept the empty list and nothing else")
	}
	if NewParameterRegistry("a").IndeterminatesAtTheirValues([]string{"a", "q"}) {
		t.Fatalf("a symbol the registry never saw was accepted")
	}
}
