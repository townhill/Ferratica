package polynomial

import (
	"math/cmplx"
	"strings"
	"testing"
	"time"

	"ferratica/parser"
)

// Ferratica-unfbp: integrands whose radicals are roots of a Mobius quotient P/Q of linear
// radicands (sinh(sqrt(1-a*x)/sqrt(1+a*x))^3/(1-a^2*x^2), RUBI 6.x hyperbolic/exponential rows)
// returned Undecided because the mixed tower has a radical below the transcendental generator.
// integrate_mobius_radical_reparametrization.go pulls them back to K(y), y^n = P/Q.

const mobiusRouteMethod = "genus-zero-mobius-radical-reparametrization"

type mobiusCase struct {
	expr    string
	params  []string
	special bool // the antiderivative is an Ei answer; otherwise it is elementary
}

// mobiusRubiRows are the eleven RUBI rows of the bead: Shi/Chi-type hyperbolic rows and exponential
// rows F^(sqrt(1-a*x)/sqrt(1+a*x))/(1-a^2*x^2). Each image integrates in Ei form.
var mobiusRubiRows = []mobiusCase{
	{"sinh(sqrt(1-a*x)/sqrt(1+a*x))^3/(1-a^2*x^2)", []string{"a"}, true},
	{"sinh(sqrt(1-a*x)/sqrt(1+a*x))^2/(1-a^2*x^2)", []string{"a"}, true},
	{"sinh(sqrt(1-a*x)/sqrt(1+a*x))/(1-a^2*x^2)", []string{"a"}, true},
	{"cosh(sqrt(1-a*x)/sqrt(1+a*x))^3/(1-a^2*x^2)", []string{"a"}, true},
	{"cosh(sqrt(1-a*x)/sqrt(1+a*x))^2/(1-a^2*x^2)", []string{"a"}, true},
	{"cosh(sqrt(1-a*x)/sqrt(1+a*x))/(1-a^2*x^2)", []string{"a"}, true},
	{"F^(sqrt(1-a*x)/sqrt(1+a*x))/(1-a^2*x^2)", []string{"F", "a"}, true},
	{"F^(2*sqrt(1-a*x)/sqrt(1+a*x))/(1-a^2*x^2)", []string{"F", "a"}, true},
	{"F^(3*sqrt(1-a*x)/sqrt(1+a*x))/(1-a^2*x^2)", []string{"F", "a"}, true},
	{"1/(F^(sqrt(1-a*x)/sqrt(1+a*x))*(1-a^2*x^2))", []string{"F", "a"}, true},
	{"1/(F^(2*sqrt(1-a*x)/sqrt(1+a*x))*(1-a^2*x^2))", []string{"F", "a"}, true},
}

// mobiusVariationRows cover the family around the reported rows: a single Mobius radicand (form 1),
// the pair with a determinant other than 2, a cube root, the opposite orientation, a numerator free
// of the variable, a parametric offset, a power spelling, and an ELEMENTARY antiderivative whose
// product group has exponents eP = -1/2, eQ = -3/2 (so the group is u^(-1) Q^(-1)).
var mobiusVariationRows = []mobiusCase{
	{"sinh(sqrt((1-x)/(1+x)))/(1-x^2)", nil, true},
	{"cosh(sqrt((2*x+1)/(x+3)))/((2*x+1)*(x+3))", nil, true},
	{"sinh(sqrt(2*x+1)/sqrt(x+3))/((2*x+1)*(x+3))", nil, true},
	{"exp(cbrt(1-x)/cbrt(1+x))/(1-x^2)", nil, true},
	{"exp(sqrt(1+x)/sqrt(1-x))/(1-x^2)", nil, true},
	{"exp(sqrt(1/(x+1)))/(x+1)", nil, true},
	{"exp(sqrt(a+x)/sqrt(a-x))/(a^2-x^2)", []string{"a"}, true},
	{"exp((1-x)^(1/2)/(1+x)^(1/2))/(1-x^2)", nil, true},
	{"exp(sqrt(1-x)/sqrt(1+x))/((1+x)^(3/2)*sqrt(1-x))", nil, false},
	// The image is exp(u^3)*R(u) with R = -1/u only after the rational cofactor is reduced
	// (normalizeImageRationalCofactor); unreduced, the image engine left it partial.
	{"exp((1-x)^(3/2)/(1+x)^(3/2))/(1-x^2)", nil, true},
}

func mobiusRouteOpts(params []string) *IntegrateOptions {
	return &IntegrateOptions{Params: params, AllowSplit: true, AllowHeuristics: true, Verify: true, DisplayMode: AlgebraicLogDisplayExplicit}
}

// requireMobiusRouteAccepts runs the route entry point (integrateMobiusRadicalAfterCoreDecline, which
// the service calls once the exact core has declined) and checks the outcome and the answer: the Ei answers
// are certified by branch-aware complex AD with the (11/10) tamper control, because exact
// differentiation answers "inconclusive" on them.
func requireMobiusRouteAccepts(t *testing.T, tc mobiusCase) *IntegrationOutcome {
	t.Helper()
	out, ok := integrateMobiusRadicalAfterCoreDecline(tc.expr, "x", mobiusRouteOpts(tc.params), nil)
	if !ok || out == nil {
		t.Fatalf("%s: route declined", tc.expr)
	}
	if out.Certificate == nil || out.Certificate.Engine != "linear-radical-reparametrization" || out.Certificate.Method != mobiusRouteMethod {
		t.Fatalf("%s: unexpected certificate %+v", tc.expr, out.Certificate)
	}
	if !out.Certificate.Verified {
		t.Fatalf("%s: the pullback of a verified image is not labelled verified: %+v", tc.expr, out.Certificate)
	}
	for _, want := range []string{"Ferratica-unfbp", "Cor 3.7.4 p.123", "p.134", "p.181"} {
		if !strings.Contains(out.Certificate.Reason, want) {
			t.Fatalf("%s: certificate reason lacks %q: %s", tc.expr, want, out.Certificate.Reason)
		}
	}
	if out.Status != IntegrationStatusSuccess || isNonElementaryOutputString(out.Formatted) {
		t.Fatalf("%s: expected an answer, got status %q %q", tc.expr, out.Status, out.Formatted)
	}
	if containsExposedInternalVar(out.Formatted, "x") {
		t.Fatalf("%s: exposed internal variable in %q", tc.expr, out.Formatted)
	}
	if tc.special && !strings.Contains(out.Formatted, "Ei(") {
		t.Fatalf("%s: expected an Ei answer, got %q", tc.expr, out.Formatted)
	}
	if !tc.special && containsNamedSpecialFunction(out.Formatted) {
		t.Fatalf("%s: elementary integrand got a special-function answer %q", tc.expr, out.Formatted)
	}
	requireEiAnswerCertified(t, tc.expr, out.Formatted)
	return out
}

func TestMobiusRadicalRouteAcceptsRubiRows(t *testing.T) {
	for _, tc := range mobiusRubiRows {
		tc := tc
		t.Run(tc.expr, func(t *testing.T) { requireMobiusRouteAccepts(t, tc) })
	}
}

func TestMobiusRadicalRouteAcceptsVariations(t *testing.T) {
	for _, tc := range mobiusVariationRows {
		tc := tc
		t.Run(tc.expr, func(t *testing.T) {
			out := requireMobiusRouteAccepts(t, tc)
			if !tc.special {
				if out.Semantics != IntegrationSemanticProvedElementary {
					t.Fatalf("%s: semantics %q, want proved elementary", tc.expr, out.Semantics)
				}
				if ver := VerifyByDifferentiation(tc.expr, out.Formatted, "x"); ver == nil || !ver.Valid || ver.IsSkipped() {
					if !verifyAntiderivativeNumeric(tc.expr, out.Formatted, "x", tc.params) {
						t.Fatalf("%s: answer %q does not differentiate back", tc.expr, out.Formatted)
					}
				}
			}
		})
	}
}

// TestMobiusRadicalRouteDeclines: the gate and the decline paths. A decline is never a verdict, so
// each of these is only required to leave the integrand to the caller's other routes.
func TestMobiusRadicalRouteDeclines(t *testing.T) {
	cases := []struct {
		expr   string
		params []string
		why    string
	}{
		{"1/((1-a^2*x^2)*sinh(sqrt(1-a*x)/sqrt(1+a*x)))", []string{"a"}, "the image (csch) is not integrated, so there is nothing to push forward"},
		// The pair is in K(y) but no radical is below a transcendental generator: the radicals only
		// multiply asinh/arcsin of x. These rows are Undecided on main in 2-5 s; the image
		// asinh(c*x(y))*R(y) ran past 120 s when the route was tried on them.
		{"(a+b*asinh(c*x))*sqrt(f-i*c*f*x)/sqrt(d+i*c*d*x)", []string{"a", "b", "c", "d", "f"}, "no radical below a transcendental generator"},
		{"(a+b*asinh(c*x))*sqrt(d+i*c*d*x)*sqrt(f-i*c*f*x)", []string{"a", "b", "c", "d", "f"}, "no radical below a transcendental generator"},
		{"(d+c*d*x)^(5/2)*(a+b*arcsin(c*x))*sqrt(f-c*f*x)", []string{"a", "b", "c", "d", "f"}, "no radical below a transcendental generator"},
		{"sqrt(1-x)/(sqrt(1+x)*(1-x^2))", nil, "purely algebraic: keeps its existing routes"},
		{"exp(sqrt(1-x))*sqrt(1+x)", nil, "sqrt(1+x) alone is not in K(x, y): n does not divide i+j"},
		{"sqrt(x)*exp(sqrt(x+1))", nil, "sqrt(x) alone is not in K(x, y)"},
		{"exp(sqrt(2-2*x)/sqrt(1-x))", nil, "det = 0: P/Q is the constant 2"},
		{"exp(sqrt(a-a*x)/sqrt(1-x))", []string{"a"}, "det = 0 symbolically"},
		{"exp(sqrt(1-x)/sqrt(1+x))*sqrt(2+x)", nil, "three radicands"},
		{"exp(sqrt((1-x^2)/(1+x)))", nil, "the numerator of the quotient is not affine"},
		{"exp(sqrt(1-x)*sqrt(1+x)^2)", nil, "n = 2 does not divide i+j = 1+2"},
		{"exp(x)*sqrt(x^2+1)", nil, "a nonlinear radicand"},
	}
	for _, tc := range cases {
		tc := tc
		t.Run(tc.expr, func(t *testing.T) {
			if out, ok := integrateMobiusRadicalAfterCoreDecline(tc.expr, "x", mobiusRouteOpts(tc.params), nil); ok {
				t.Fatalf("%s: route must decline (%s), got %+v", tc.expr, tc.why, out)
			}
		})
	}
}

// mobiusPullbackAgreementCases: integrands the pullback accepts, with parameter values for the check.
var mobiusPullbackAgreementCases = []struct {
	expr   string
	params map[string]complex128
}{
	// pair form: opposite, equal and unequal exponents, higher powers, signs, other factors
	{"sqrt(1-x)/sqrt(1+x)", nil},
	{"sqrt(1-x)*sqrt(1+x)", nil},
	{"(1-x)^(3/2)/(1+x)^(1/2)", nil},
	{"sqrt(1-x)^3*sqrt(1+x)", nil},
	{"1/(sqrt(1-x)*sqrt(1+x))", nil},
	{"x^2*sqrt(1-x)*sqrt(1+x)/(2+x)", nil},
	{"-sqrt(1-x)/sqrt(1+x)", nil},
	{"(x+3)*(-sqrt(1-x))/sqrt(1+x)", nil},
	{"(sqrt(1-x)*sqrt(1+x))^3", nil},
	{"cbrt(1-x)^2/cbrt(1+x)^2", nil},
	{"cbrt(1-x)*cbrt(1+x)^2", nil},
	{"sqrt(1-x)/sqrt(1+x)+cbrt(1-x)/cbrt(1+x)", nil},
	{"exp(sqrt(1-x)/sqrt(1+x))/(1-x^2)", nil},
	{"sinh(sqrt(2*x+1)/sqrt(x+3))/((2*x+1)*(x+3))", nil},
	{"sqrt(1-a*x)/sqrt(1+a*x)*x", map[string]complex128{"a": 0.7}},
	{"sqrt(1-a*x)/sqrt(1+a*x)*x", map[string]complex128{"a": -1.3}},
	{"cosh(sqrt(a+x)/sqrt(b-x))/(a+x)", map[string]complex128{"a": 1.5, "b": 2.5}},
	// single Mobius radicand
	{"sqrt((1-x)/(1+x))", nil},
	{"((1-x)/(1+x))^(3/2)*x", nil},
	{"sqrt(1/(x+1))*x", nil},
	{"cbrt((2*x+1)/(x+3))^2/(x+5)", nil},
	{"sqrt(x/(x+1))", nil},
	{"sqrt((a-x)/(a+x))/(x+4)", map[string]complex128{"a": 1.7}},
}

// TestMobiusPullbackAgreesWithIntegrand checks the pullback itself, independently of any
// integration: at complex points off the real axis (so every principal branch is exercised), the
// pulled-back integrand evaluated at y(x) equals the original integrand at x, and x(y(x)) = x.
// This is the exactness claim of the header comment (Corless-Jeffrey Thm 5(c)).
func TestMobiusPullbackAgreesWithIntegrand(t *testing.T) {
	points := []complex128{complex(0.3, 0.1), complex(-0.4, 0.2), complex(0.5, -0.2), complex(0.2, 0.35), complex(-0.6, -0.15)}
	for _, tc := range mobiusPullbackAgreementCases {
		tc := tc
		t.Run(tc.expr, func(t *testing.T) {
			parsed, errs := parser.Parse(tc.expr)
			if len(errs) > 0 {
				t.Fatalf("parse: %v", errs)
			}
			img, ok := buildMobiusImage(parsed, "x")
			if !ok {
				t.Fatalf("pullback declined")
			}
			checked := 0
			for _, x0 := range points {
				env := map[string]complex128{"x": x0}
				for k, v := range tc.params {
					env[k] = v
				}
				want, err := cdEval(parsed, "x", env)
				if err != nil {
					continue
				}
				y0, err := cdEval(img.m.display, "x", env)
				if err != nil {
					continue
				}
				envY := map[string]complex128{"x": y0.v}
				for k, v := range tc.params {
					envY[k] = v
				}
				got, err := cdEval(img.pulled, "x", envY)
				if err != nil {
					t.Fatalf("pulled-back integrand undefined at y=%v: %v", y0.v, err)
				}
				back, err := cdEval(img.xOfY, "x", envY)
				if err != nil {
					t.Fatalf("x(y) undefined at y=%v: %v", y0.v, err)
				}
				if cmplx.Abs(back.v-x0) > 1e-9*(1+cmplx.Abs(x0)) {
					t.Fatalf("x(y(x)) = %v at x = %v", back.v, x0)
				}
				if cmplx.Abs(got.v-want.v) > 1e-9*(1+cmplx.Abs(want.v)) {
					t.Fatalf("pulled(y(x)) = %v, integrand(x) = %v at x = %v", got.v, want.v, x0)
				}
				checked++
			}
			if checked < 3 {
				t.Fatalf("only %d sample points were evaluable", checked)
			}
		})
	}
}

// TestMobiusPullbackDeclinesNonMembers: products that are not in K(x, y) (n does not divide i+j),
// a lone radical, and shapes the collectors refuse.
func TestMobiusPullbackDeclinesNonMembers(t *testing.T) {
	for _, expr := range []string{
		"sqrt(1-x)",
		"sqrt(1-x)*sqrt(1+x)^2",
		"sqrt(1-x)/sqrt(1+x)+sqrt(1-x)",
		"sqrt(1-x)*(1+sqrt(1+x))",
		"sqrt(1-x)^3/sqrt(1+x)^2",
		"cbrt(1-x)/sqrt(1+x)",
		"sqrt(1-x)+sqrt(1+x)+sqrt(2+x)",
		"sqrt(2-2*x)/sqrt(1-x)",
		"sqrt(1-x)/sqrt(x^2+1)",
		"sqrt((1-x)/(1+x))+sqrt(1-x)",
		"sqrt(x^2/(1+x))",
		"(1-x)^(1/13)/(1+x)^(1/13)",
	} {
		expr := expr
		t.Run(expr, func(t *testing.T) {
			parsed, errs := parser.Parse(expr)
			if len(errs) > 0 {
				t.Fatalf("parse: %v", errs)
			}
			if img, ok := buildMobiusImage(parsed, "x"); ok {
				t.Fatalf("pullback must decline, got image %s", formatExpr(img.full))
			}
		})
	}
}

// TestMobiusPairOrientation: the radicand with the positive exponent in the first opposed product
// group is the numerator P; with no opposed group the radicand met first is.
func TestMobiusPairOrientation(t *testing.T) {
	cases := []struct{ expr, wantDisplay string }{
		{"exp(sqrt(1-x)/sqrt(1+x))", "sqrt(1-x)/sqrt(1+x)"},
		{"exp(sqrt(1+x)/sqrt(1-x))", "sqrt(1+x)/sqrt(1-x)"},
		{"exp(sqrt(1-x)*sqrt(1+x))", "sqrt(1-x)/sqrt(1+x)"},
		{"exp(sqrt(1+x)*sqrt(1-x))", "sqrt(1+x)/sqrt(1-x)"},
		// the first radicand met is 1-x, but the first OPPOSED group has 1+x in the numerator
		{"exp(sqrt(1+x)/sqrt(1-x))/sqrt(1-x)^2", "sqrt(1+x)/sqrt(1-x)"},
		{"x*sqrt(1-x)^2*exp(sqrt(1+x)/sqrt(1-x))", "sqrt(1+x)/sqrt(1-x)"},
		{"exp(cbrt(1-x)/cbrt(1+x))", "cbrt(1-x)/cbrt(1+x)"},
		{"exp((1-x)^(1/2)/(1+x)^(1/2))", "(1-x)^(1/2)/(1+x)^(1/2)"},
	}
	for _, tc := range cases {
		tc := tc
		t.Run(tc.expr, func(t *testing.T) {
			parsed, errs := parser.Parse(tc.expr)
			if len(errs) > 0 {
				t.Fatalf("parse: %v", errs)
			}
			img, ok := buildMobiusImage(parsed, "x")
			if !ok {
				t.Fatalf("pullback declined")
			}
			want, errs := parser.Parse(tc.wantDisplay)
			if len(errs) > 0 {
				t.Fatalf("parse want: %v", errs)
			}
			if got := formatExpr(img.m.display); got != formatExpr(want) {
				t.Fatalf("display %s, want %s", got, formatExpr(want))
			}
		})
	}
}

// TestMobiusPushForwardPowers: y^m is (P/Q)^(m/n) when n | m (no root left in it) and the displayed
// root to the power m otherwise; both agree numerically with y(x)^m.
func TestMobiusPushForwardPowers(t *testing.T) {
	parsed, errs := parser.Parse("exp(sqrt(1-x)/sqrt(1+x))/(1-x^2)")
	if len(errs) > 0 {
		t.Fatalf("parse: %v", errs)
	}
	img, ok := buildMobiusImage(parsed, "x")
	if !ok {
		t.Fatalf("pullback declined")
	}
	x0 := complex(0.3, 0.2)
	env := map[string]complex128{"x": x0}
	y0, err := cdEval(img.m.display, "x", env)
	if err != nil {
		t.Fatal(err)
	}
	for _, src := range []string{"x", "x^2", "x^3", "x^4", "x^(-2)", "x^(-1)", "x^0"} {
		ans, errs := parser.Parse(src)
		if len(errs) > 0 {
			t.Fatalf("parse %s: %v", src, errs)
		}
		pushed := pushForwardMobiusVariable(ans, "x", img.m)
		got, err := cdEval(pushed, "x", env)
		if err != nil {
			t.Fatalf("%s: %v", src, err)
		}
		want, err := cdEval(ans, "x", map[string]complex128{"x": y0.v})
		if err != nil {
			t.Fatalf("%s: %v", src, err)
		}
		if cmplx.Abs(got.v-want.v) > 1e-9*(1+cmplx.Abs(want.v)) {
			t.Fatalf("%s: pushed forward value %v, want y(x)^m = %v (%s)", src, got.v, want.v, formatExpr(pushed))
		}
		if src == "x^2" || src == "x^4" || src == "x^(-2)" {
			if strings.Contains(formatExpr(pushed), "sqrt") {
				t.Fatalf("%s: an even power must be the quotient (1-x)/(1+x), got %s", src, formatExpr(pushed))
			}
		}
	}
}

// Pipeline: the eleven rows through the public string API under a hang bound. Each must answer with an
// Ei antiderivative certified by complex AD (with the tamper control), and the answer must come from
// this route, not from another one that answers first. The public text prints the Ei(u), Ei(-u) pairs
// of the sinh/cosh rows as Shi/Chi (Ferratica-3i86i); the F^ rows keep Ei.
func init() {
	for _, tc := range mobiusRubiRows {
		tc := tc
		BLRegisterSubprocCase(blPolySubprocKey("unfbp-mobius-radical-row", tc.expr), func(t *testing.T) {
			res, err := IntegrateStringWithParams(tc.expr, "x", tc.params)
			if err != nil {
				t.Fatalf("%s: %v", tc.expr, err)
			}
			res = strings.TrimSpace(res)
			if res == "" || isNonElementaryOutputString(res) || strings.Contains(res, "Undecided") {
				t.Fatalf("%s: expected an antiderivative, got %q", tc.expr, res)
			}
			if !strings.Contains(res, "Ei(") && !rubiShiChiCall.MatchString(res) {
				t.Fatalf("%s: expected an Ei, Shi or Chi answer, got %q", tc.expr, res)
			}
			if containsExposedInternalVar(res, "x") {
				t.Fatalf("%s: result exposes an internal variable: %q", tc.expr, res)
			}
			requireEiAnswerCertified(t, tc.expr, res)
			outcome, err := integrateStringOutcome(tc.expr, "x", tc.params, AlgebraicLogDisplayExplicit)
			if err != nil || outcome == nil || outcome.Certificate == nil {
				t.Fatalf("%s: no outcome certificate (err %v)", tc.expr, err)
			}
			if outcome.Certificate.Method != mobiusRouteMethod {
				t.Fatalf("%s: answered by %s/%s, not by the Mobius reparametrization", tc.expr, outcome.Certificate.Engine, outcome.Certificate.Method)
			}
		})
	}
}

func TestMobiusRadicalPipelineRubiRows(t *testing.T) {
	for _, tc := range mobiusRubiRows {
		tc := tc
		t.Run(tc.expr, func(t *testing.T) {
			BLRunBounded(t, blPolySubprocKey("unfbp-mobius-radical-row", tc.expr), parallelLoadTimeout(150*time.Second))
		})
	}
}

// TestMobiusShapesSkipThePreCoreLinearRoute: the Mobius shapes are NOT taken in the pre-core slot of
// the linear route; they reach the pullback only after the exact core declined.
func TestMobiusShapesSkipThePreCoreLinearRoute(t *testing.T) {
	for _, tc := range append(append([]mobiusCase{}, mobiusRubiRows...), mobiusVariationRows...) {
		if out, ok := integrateByLinearRadicalReparametrization(tc.expr, "x", mobiusRouteOpts(tc.params)); ok {
			t.Fatalf("%s: the pre-core linear route must decline a Mobius shape, got %+v", tc.expr, out.Certificate)
		}
	}
}

// mobiusCoreAnsweredRows match a Mobius shape but are answered before the post-core slot: by the
// exact core (log(1+sqrt((1+x)/x)), whose answer the pullback would replace by a longer form when it
// ran first) or by a pre-exact route (the Si carrier for sin). The pullback must leave them alone.
var mobiusCoreAnsweredRows = []mobiusCase{
	{"log(1+sqrt((1+x)/x))", nil, false},
	{"sin(sqrt(1-a*x)/sqrt(1+a*x))/(1-a^2*x^2)", []string{"a"}, true},
}

func init() {
	for _, tc := range mobiusCoreAnsweredRows {
		tc := tc
		BLRegisterSubprocCase(blPolySubprocKey("unfbp-mobius-core-answered", tc.expr), func(t *testing.T) {
			outcome, err := integrateStringOutcome(tc.expr, "x", tc.params, AlgebraicLogDisplayExplicit)
			if err != nil || outcome == nil {
				t.Fatalf("%s: no outcome (err %v)", tc.expr, err)
			}
			if res := strings.TrimSpace(outcome.Formatted); res == "" || isNonElementaryOutputString(res) {
				t.Fatalf("%s: expected an antiderivative, got %q", tc.expr, res)
			}
			if outcome.Certificate != nil && outcome.Certificate.Method == mobiusRouteMethod {
				t.Fatalf("%s: the post-core Mobius pullback pre-empted an earlier answer: %q", tc.expr, outcome.Formatted)
			}
		})
	}
}

func TestMobiusPullbackLeavesEarlierAnswers(t *testing.T) {
	for _, tc := range mobiusCoreAnsweredRows {
		tc := tc
		t.Run(tc.expr, func(t *testing.T) {
			BLRunBounded(t, blPolySubprocKey("unfbp-mobius-core-answered", tc.expr), parallelLoadTimeout(150*time.Second))
		})
	}
}

// mobiusUntouchedUndecidedRows are Undecided on main and must stay out of the pullback (no radical
// below a transcendental generator), so they keep their main-branch running time: the hang bound of
// the pipeline test is what fails if the route is tried on them again.
var mobiusUntouchedUndecidedRows = []string{
	"(a+b*asinh(c*x))*sqrt(f-i*c*f*x)/sqrt(d+i*c*d*x)",
	"(a+b*asinh(c*x))*sqrt(f-i*c*f*x)/(d+i*c*d*x)^(3/2)",
}

func init() {
	for _, expr := range mobiusUntouchedUndecidedRows {
		expr := expr
		BLRegisterSubprocCase(blPolySubprocKey("unfbp-mobius-untouched", expr), func(t *testing.T) {
			outcome, err := integrateStringOutcome(expr, "x", nil, AlgebraicLogDisplayExplicit)
			if err != nil || outcome == nil {
				return // a decline or an error is the main-branch behaviour; only the route is excluded
			}
			if outcome.Certificate != nil && outcome.Certificate.Method == mobiusRouteMethod {
				t.Fatalf("%s: the Mobius pullback ran on a radical that is not below a transcendental generator: %q", expr, outcome.Formatted)
			}
		})
	}
}

func TestMobiusPullbackSkipsRadicalsOutsideTranscendentals(t *testing.T) {
	for _, expr := range mobiusUntouchedUndecidedRows {
		expr := expr
		t.Run(expr, func(t *testing.T) {
			BLRunBounded(t, blPolySubprocKey("unfbp-mobius-untouched", expr), parallelLoadTimeout(60*time.Second))
		})
	}
}
