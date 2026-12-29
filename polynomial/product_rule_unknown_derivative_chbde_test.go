package polynomial

// Ferratica-chbde: the hyperexponential product-rule pre-exact route
// (tryIntegrateHyperexponentialProductRuleDerivative) treated an UNKNOWN derivative D[q] as 0
// and so shipped q*exp(g) as the antiderivative of q*Dg*exp(g) for any q it cannot
// differentiate (f(x), LambertW(x), sgn(x)*x^2, round(x), ...). Two printing defects in
// computeDerivative additionally made D[g] wrong for g = x-(x^2+x) and g = -(-x+x^2).
//
// computeDerivative returns "" when it has no rule, and that must never be read as 0.

import (
	"math"
	"os"
	"strings"
	"testing"

	"ferratica/ast"
	"ferratica/parser"
)

func chbdeParse(t *testing.T, s string) ast.Expr {
	t.Helper()
	e, errs := parser.Parse(s)
	if len(errs) != 0 || e == nil {
		t.Fatalf("parse %q: %v", s, errs)
	}
	return e
}

// chbdeValueAt evaluates the expression text at the real point x.
func chbdeValueAt(t *testing.T, s string, x float64) float64 {
	t.Helper()
	d, err := cdEval(chbdeParse(t, s), "x", map[string]complex128{"x": complex(x, 0)})
	if err != nil {
		t.Fatalf("evaluate %q at x=%v: %v", s, x, err)
	}
	return real(d.v)
}

// A derivative string must equal the intended expression as a FUNCTION; the exact text is not
// pinned, because the repair is about the grouping of the printed text, not its spelling.
func TestChbdeComputeDerivativeGroupsSumsAndNegations(t *testing.T) {
	cases := []struct {
		expr string
		want string // mathematically equal derivative
	}{
		// derivativeOfSum: ld - (a + b) used to print as "ld - a + b".
		{"x-(x^2+x)", "-2*x"},
		{"x-(x^2-x)", "2-2*x"},
		{"x-(x^2+x-1)", "-2*x"},
		{"x^3-(2*x-(x^2-x))", "3*x^2+2*x-3"},
		{"x-(x^2+x-(x^3-x))", "3*x^2-2*x-1"},
		{"sin(x)-(x^2+x)", "cos(x)-2*x-1"},
		{"x-(2*x+x^2)", "-1-2*x"},
		// the ld == 0 branch already grouped; keep it right.
		{"1-(x-x^2)", "2*x-1"},
		// derivativeOfUnary: -(-1 + 2x) used to lose the sign of the whole sum.
		{"-(-x+x^2)", "1-2*x"},
		{"-(x-x^2)", "2*x-1"},
		{"-(x^2-x^3)", "3*x^2-2*x"},
		{"-(1-x+x^2)", "1-2*x"},
		{"-(-x^3+x^2-x)", "3*x^2-2*x+1"},
		// single signed terms are still negated by stripping the sign.
		{"-(x)", "-1"},
		{"-(x^2)", "-2*x"},
		{"-(-(x^2))", "2*x"},
		{"-(-(x^2+x))", "2*x+1"},
		{"-(2*x)", "-2"},
	}
	for _, tc := range cases {
		tc := tc
		t.Run(tc.expr, func(t *testing.T) {
			got := computeDerivative(chbdeParse(t, tc.expr), "x")
			if got == "" {
				t.Fatalf("computeDerivative(%q) is unknown, want a derivative", tc.expr)
			}
			for _, x := range []float64{-1.7, -0.4, 0.3, 0.9, 2.2} {
				g := chbdeValueAt(t, got, x)
				w := chbdeValueAt(t, tc.want, x)
				if math.Abs(g-w) > 1e-9*(1+math.Abs(w)) {
					t.Fatalf("computeDerivative(%q) = %q; at x=%v that is %v, want %v (%s)",
						tc.expr, got, x, g, w, tc.want)
				}
			}
		})
	}
}

// Single-term derivatives keep their historical text (other pins depend on it).
func TestChbdeComputeDerivativeKeepsSingleTermText(t *testing.T) {
	cases := []struct{ expr, want string }{
		{"-(x)", "-1"},
		{"-(x^2)", "-(2*x)"},
		{"-(-x)", "1"},
		{"x-y", "1"},
		{"x+y", "1"},
		{"1-(-x)", "-(-1)"},
	}
	for _, tc := range cases {
		if got := computeDerivative(chbdeParse(t, tc.expr), "x"); got != tc.want {
			t.Errorf("computeDerivative(%q) = %q, want %q", tc.expr, got, tc.want)
		}
	}
}

func TestChbdeHasTopLevelBinaryAddSub(t *testing.T) {
	yes := []string{
		"1 - 2*x", "1 + 2*x", "-1 + 2*x", "-x - y", "2*x - 1", "a - -b", "x*e - 1", "x^2+x",
		"(x+1)*y + 2", "-(x) + 1", "1e-5",
	}
	no := []string{
		"", "x", "-x", "-1", "+x", "-2*x", "-(2*x + 1)", "(1 - x)", "2*(x - 1)", "sin(x - 1)",
		"x^-2", "x^(-2)", "2*-x", "-x/(1 + x)", "f(x, -1)", "-(-x + x^2)*y",
	}
	for _, s := range yes {
		if !hasTopLevelBinaryAddSub(s) {
			t.Errorf("hasTopLevelBinaryAddSub(%q) = false, want true", s)
		}
	}
	for _, s := range no {
		if hasTopLevelBinaryAddSub(s) {
			t.Errorf("hasTopLevelBinaryAddSub(%q) = true, want false", s)
		}
	}
}

// hyperexpProductRuleBody must decline, not guess D[q] = 0, whenever D[q] is unknown.
func TestChbdeProductRuleBodyDeclinesOnUnknownDerivative(t *testing.T) {
	argDeriv := chbdeParse(t, "1")
	unknown := []string{
		"f(x)", "g(x)^2", "x*h(x)", "x^2*h(x)",
		// a locally constant factor does not make an unknown factor known.
		"sgn(x)*f(x)", "round(x)*f(x)", "floor(x)*h(x)^2", "heaviside(x)*x*g(x)",
	}
	for _, q := range unknown {
		q := q
		t.Run(q, func(t *testing.T) {
			qa := chbdeParse(t, q)
			if d := computeDerivative(qa, "x"); d != "" {
				t.Fatalf("precondition: computeDerivative(%q) = %q, expected unknown (\"\")", q, d)
			}
			if body := hyperexpProductRuleBody(qa, argDeriv, "x"); body != nil {
				t.Fatalf("hyperexpProductRuleBody(%q) = %s, want nil (unknown derivative)", q, formatExpr(body))
			}
		})
	}

	// The derivative of LambertW is known (derivative_table.go).
	if body := hyperexpProductRuleBody(chbdeParse(t, "LambertW(x)"), argDeriv, "x"); body == nil {
		t.Errorf("hyperexpProductRuleBody(LambertW(x), 1) = nil, want Dq + q*Dg")
	}

	// A derivative that is really zero (constant q) still builds q*Dg, and a known derivative
	// is included in the body.
	if body := hyperexpProductRuleBody(chbdeParse(t, "3"), argDeriv, "x"); body == nil {
		t.Errorf("hyperexpProductRuleBody(3, 1) = nil, want the body q*Dg for a constant q")
	}
	body := hyperexpProductRuleBody(chbdeParse(t, "x^2"), argDeriv, "x")
	if body == nil {
		t.Fatalf("hyperexpProductRuleBody(x^2, 1) = nil, want Dq + q*Dg")
	}
	for _, x := range []float64{-1.3, 0.6, 2.1} {
		got := chbdeValueAt(t, formatExpr(body), x)
		if want := 2*x + x*x; math.Abs(got-want) > 1e-9 {
			t.Fatalf("hyperexpProductRuleBody(x^2, 1) = %s; at x=%v that is %v, want %v", formatExpr(body), x, got, want)
		}
	}
}

// Step functions are constant on every interval where they are defined, so their derivative is
// 0 wherever it exists and the route may use that (floor(x)*exp(x) has always been integrated
// this way). The body must still carry D[q] for the REST of q: D[x*round(x)] = round(x), not 0.
func TestChbdeProductRuleBodyTreatsStepFunctionsAsLocalConstants(t *testing.T) {
	cases := []struct {
		q, argDeriv string
		want        string // hand-derived body Dq + q*Dg, a function of x, step calls treated as constants
	}{
		{"sgn(x)", "1", "sgn(x)"},
		{"sgn(x)*x^2", "1", "sgn(x)*2*x + sgn(x)*x^2"},
		{"round(x)", "1", "round(x)"},
		{"x*round(x)", "1", "round(x) + x*round(x)"},
		{"heaviside(x)*x", "1", "heaviside(x) + heaviside(x)*x"},
		{"csgn(x)*x", "1", "csgn(x) + csgn(x)*x"},
		{"sgn(x)*sin(x)", "1", "sgn(x)*cos(x) + sgn(x)*sin(x)"},
		{"floor(x)*x^3", "2*x", "floor(x)*3*x^2 + floor(x)*x^3*2*x"},
		{"sgn(x)*round(x)*x", "1", "sgn(x)*round(x) + sgn(x)*round(x)*x"},
	}
	for _, tc := range cases {
		tc := tc
		t.Run(tc.q, func(t *testing.T) {
			body := hyperexpProductRuleBody(chbdeParse(t, tc.q), chbdeParse(t, tc.argDeriv), "x")
			if body == nil {
				t.Fatalf("hyperexpProductRuleBody(%q) = nil, want a body (step calls are locally constant)", tc.q)
			}
			got, want := chbdeStepSubst(formatExpr(body)), chbdeStepSubst(tc.want)
			params := map[string]complex128{"ka": 1.5, "kb": -2.5, "kc": 0.5, "kd": 3, "ke": -1}
			for _, x := range []float64{-1.3, 0.6, 2.1} {
				g := chbdeValueWith(t, got, x, params)
				w := chbdeValueWith(t, want, x, params)
				if math.Abs(g-w) > 1e-9*(1+math.Abs(w)) {
					t.Fatalf("body of %q = %s; at x=%v that is %v, want %v (%s)", tc.q, formatExpr(body), x, g, w, tc.want)
				}
			}
		})
	}
}

// chbdeStepSubst renames each step-function call to a constant symbol: kA for csgn, kB for
// sgn, ... in the order of chbdeLocallyConstant. csgn must go first ("sgn(x)" is a substring
// of "csgn(x)").
func chbdeStepSubst(s string) string {
	for i, c := range chbdeLocallyConstant {
		s = strings.ReplaceAll(s, c, []string{"kA", "kB", "kC", "kD", "kE"}[i])
	}
	return s
}

// chbdeValueWith evaluates the expression text at the real point x with extra named constants.
func chbdeValueWith(t *testing.T, s string, x float64, params map[string]complex128) float64 {
	t.Helper()
	env := map[string]complex128{"x": complex(x, 0)}
	for k, v := range params {
		env[k] = v
	}
	d, err := cdEval(chbdeParse(t, s), "x", env)
	if err != nil {
		t.Fatalf("evaluate %q at x=%v: %v", s, x, err)
	}
	return real(d.v)
}

// chbdeLocallyConstant is every call whose derivative is 0 wherever it is defined. Replacing it
// by a constant symbol is therefore exact for the differentiation check below.
// csgn is listed before sgn: "sgn(x)" is a substring of "csgn(x)".
var chbdeLocallyConstant = []string{"csgn(x)", "sgn(x)", "round(x)", "floor(x)", "heaviside(x)"}

// chbdeConfirmedByDifferentiation checks D[answer] = integrand at real sample points, with every
// locally constant call replaced by each of the constants +-1.5 (the function is constant on each
// piece, so any value is an admissible piece). ok is false when no sample could be evaluated.
func chbdeConfirmedByDifferentiation(t *testing.T, integrand, answer string) (confirmed, ok bool) {
	t.Helper()
	in, ans := chbdeStepSubst(integrand), chbdeStepSubst(answer)
	for _, k := range []float64{1.5, -1.5} {
		params := map[string]complex128{
			"ka": complex(k, 0), "kb": complex(k, 0), "kc": complex(k, 0),
			"kd": complex(k, 0), "ke": complex(k, 0),
		}
		verdict, err := verifyByComplexAD(ans, in, "x", params, []float64{0.31, 0.77, 1.4, -0.52, -1.1})
		if err != nil || verdict.checked == 0 {
			return false, false
		}
		if verdict.worst > 1e-7 {
			return false, true
		}
		ok = true
	}
	return true, ok
}

func chbdeIntegrate(t *testing.T, expr string) *IntegrationOutcome {
	t.Helper()
	out, err := IntegrateExpr(expr, "x", DefaultIntegrateOptions())
	if err != nil {
		return nil
	}
	return out
}

// Integrands whose q has a factor with NO known derivative (an undefined function, LambertW).
// The route used to ship q*exp(g) as the antiderivative of q*Dg*exp(g) for all of them.
var chbdeUnknownDerivativeIntegrands = []string{
	"f(x)*exp(x)", "LambertW(x)*exp(x)", "g(x)*exp(2*x)", "x^2*h(x)*exp(x)",
	"LambertW(x)*exp(x^2)*2*x", "f(x)*sgn(x)*exp(-x)", "round(x)*LambertW(x)*exp(x)",
}

// Integrands whose only non-elementary-derivative factors are step functions. They are constant
// on each interval where they are defined, so D[answer] = integrand there; the route may answer,
// and the answer must differentiate back to the integrand. The two printed strings are the wrong
// answers that used to ship (the body was q*Dg: D[q] = 0 for ALL of q, rather than for the step
// factor alone).
var chbdeStepFunctionIntegrands = []struct{ expr, shipped string }{
	{"sgn(x)*x^2*exp(x)", "x^2*sgn(x)*exp(x)"},
	{"x*round(x)*exp(x)", "(x*round(x))*exp(x)"},
	{"heaviside(x)*x*exp(x)", "(x*heaviside(x))*exp(x)"},
	{"csgn(x)*x*exp(x)", "(x*csgn(x))*exp(x)"},
	{"sgn(x)*exp(x)*sin(x)", "(sgn(x)*sin(x))*exp(x)"},
	{"sgn(x)*(2-2*x)*exp(x-(x^2+x))", "sgn(x)*exp(x - (x^2 + x))"},
	{"sgn(x)*(1+2*x)*exp(-(-x+x^2))", "sgn(x)*exp(-((-x + x^2)))"},
	// variations: other step functions, other exponents.
	{"sgn(x)*x*exp(-x)", ""},
	{"round(x)*exp(x^2)*2*x", ""},
	{"floor(x)*x^2*exp(x)", ""},
	{"heaviside(x)*(3+2*x)*exp(x^2+3*x)", ""},
	{"csgn(x)*x^3*exp(2*x)", ""},
}

// The route itself must never answer an unknown-derivative integrand. This is the check that
// does not depend on the independent refuter, which cannot evaluate LambertW (nor sgn, round,
// heaviside, csgn) and so waved the wrong answers through.
func TestChbdeProductRuleRouteDeclinesUnknownDerivative(t *testing.T) {
	for _, expr := range chbdeUnknownDerivativeIntegrands {
		expr := expr
		t.Run(expr, func(t *testing.T) {
			if got, ok := tryIntegrateHyperexponentialProductRuleDerivative(chbdeParse(t, expr), "x"); ok {
				t.Fatalf("tryIntegrateHyperexponentialProductRuleDerivative(%q) = %q, want a decline (D[q] is unknown)", expr, got)
			}
		})
	}
}

// The route may answer a step-function integrand, but only with an actual antiderivative.
func TestChbdeProductRuleRouteStepFunctionAnswersDifferentiateBack(t *testing.T) {
	for _, tc := range chbdeStepFunctionIntegrands {
		tc := tc
		t.Run(tc.expr, func(t *testing.T) {
			got, ok := tryIntegrateHyperexponentialProductRuleDerivative(chbdeParse(t, tc.expr), "x")
			if !ok {
				return // declined: acceptable
			}
			if tc.shipped != "" && strings.ReplaceAll(got, " ", "") == strings.ReplaceAll(tc.shipped, " ", "") {
				t.Fatalf("route shipped the known wrong answer %q for %q", got, tc.expr)
			}
			confirmed, evaluable := chbdeConfirmedByDifferentiation(t, tc.expr, got)
			if !evaluable {
				t.Fatalf("could not evaluate %q -> %q to check it by differentiation", tc.expr, got)
			}
			if !confirmed {
				t.Fatalf("route answered %q with %q, which does not differentiate back to the integrand", tc.expr, got)
			}
		})
	}
}

// End to end, through IntegrateExpr: nothing in either list may come back as a wrong success. A
// decline is acceptable. LambertW(x)*exp(x) is not run here: once the route declines, the
// pipeline carries it into the parallel Risch heuristic (Groebner Darboux specials), which takes
// minutes, and that cost belongs to that stage, not to this route. The route-level test above
// covers it; BL_SLOW_TESTS=1 runs the full pipeline as well.
func TestChbdeUnknownDerivativeIsNotShippedAsAnAntiderivative(t *testing.T) {
	var exprs []string
	for _, expr := range chbdeUnknownDerivativeIntegrands {
		if strings.Contains(expr, "LambertW") && os.Getenv("BL_SLOW_TESTS") != "1" {
			continue
		}
		exprs = append(exprs, expr)
	}
	for _, expr := range exprs {
		expr := expr
		t.Run(expr, func(t *testing.T) {
			out := chbdeIntegrate(t, expr)
			if out == nil || out.Status != IntegrationStatusSuccess {
				return // declined: acceptable
			}
			// There is no derivative to check a success against, so any success must come from a
			// stage other than the product-rule route, and an undefined function cannot be
			// integrated by any of them.
			t.Fatalf("IntegrateExpr(%q) succeeded with %q via %v; an integrand with an unknown factor has no antiderivative here",
				expr, out.Formatted, chbdeMethod(out))
		})
	}
}

func chbdeMethod(out *IntegrationOutcome) string {
	if out == nil || out.Certificate == nil {
		return ""
	}
	return out.Certificate.Method
}

func TestChbdeStepFunctionIntegrandsAreNotShippedWrong(t *testing.T) {
	for _, tc := range chbdeStepFunctionIntegrands {
		tc := tc
		t.Run(tc.expr, func(t *testing.T) {
			out := chbdeIntegrate(t, tc.expr)
			if out == nil || out.Status != IntegrationStatusSuccess {
				return // declined: acceptable
			}
			if tc.shipped != "" && strings.ReplaceAll(out.Formatted, " ", "") == strings.ReplaceAll(tc.shipped, " ", "") {
				t.Fatalf("IntegrateExpr(%q) shipped the known wrong answer %q", tc.expr, out.Formatted)
			}
			confirmed, ok := chbdeConfirmedByDifferentiation(t, tc.expr, out.Formatted)
			if !ok {
				t.Fatalf("IntegrateExpr(%q) = %q (%s) could not be checked by differentiation", tc.expr, out.Formatted, chbdeMethod(out))
			}
			if !confirmed {
				t.Fatalf("IntegrateExpr(%q) = %q (%s) does not differentiate back to the integrand", tc.expr, out.Formatted, chbdeMethod(out))
			}
		})
	}
}

// The routes that were right stay right.
func TestChbdeKnownDerivativeControlsStillIntegrate(t *testing.T) {
	controls := []struct {
		expr string
		want string // expected Formatted, spaces ignored; "" = only differentiate-and-check
	}{
		{"x*exp(x)", "(x-1)*exp(x)"},
		{"(2-2*x)*exp(x-(x^2+x))", ""},
		{"(1+2*x)*exp(-(-x+x^2))", ""},
		{"sgn(x)*(1-2*x)*exp(x-x^2)", "sgn(x)*exp(x-x^2)"},
		{"floor(x)*exp(x)", "(floor(x))*exp(x)"},
	}
	for _, tc := range controls {
		tc := tc
		t.Run(tc.expr, func(t *testing.T) {
			out := chbdeIntegrate(t, tc.expr)
			if out == nil || out.Status != IntegrationStatusSuccess {
				t.Fatalf("IntegrateExpr(%q) did not succeed: %+v", tc.expr, out)
			}
			if tc.want != "" && strings.ReplaceAll(out.Formatted, " ", "") != strings.ReplaceAll(tc.want, " ", "") {
				t.Fatalf("IntegrateExpr(%q) = %q, want %q", tc.expr, out.Formatted, tc.want)
			}
			confirmed, ok := chbdeConfirmedByDifferentiation(t, tc.expr, out.Formatted)
			if !ok {
				t.Fatalf("could not evaluate %q -> %q to check it by differentiation", tc.expr, out.Formatted)
			}
			if !confirmed {
				t.Fatalf("IntegrateExpr(%q) = %q does not differentiate back to the integrand", tc.expr, out.Formatted)
			}
		})
	}
}
