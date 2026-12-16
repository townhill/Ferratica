package polynomial

import (
	"math/cmplx"
	"strings"
	"testing"

	"ferratica/ast"
	"ferratica/parser"
)

// RUBI batch 16 (6.6.2): odd powers of a + b*csch(theta) with b = +-i*a, integrated by the substitution
// v = coth(theta)/sqrt(a + b*csch(theta)) (integrate_hyperbolic_csch_perfect_square.go, whose header
// comment states the theorem). The radicand is a*(t + eps*i)^2/(t^2 - 1) with t = e^theta: a square over
// a conic, NOT a Mobius square in t, which TestHyperbolicCschPerfectSquareMobiusImageIsWrong pins.

// cschPerfectSquareRubiRow is one failing RUBI row with its expected antiderivative and parameters.
type cschPerfectSquareRubiRow struct {
	integrand, expected string
	params              []string
}

func cschPerfectSquareRubiRows() []cschPerfectSquareRubiRow {
	abc := []string{"a", "c", "d"}
	return []cschPerfectSquareRubiRow{
		{`sqrt(3+3*i*csch(x))`, `2*atanh(coth(x)/sqrt(1+i*csch(x)))*sqrt(3)`, nil},
		{`sqrt(3-3*i*csch(x))`, `2*atanh(coth(x)/sqrt(1-i*csch(x)))*sqrt(3)`, nil},
		{`sqrt(-3+3*i*csch(x))`, `-2*arctan(coth(x)/sqrt(-1+i*csch(x)))*sqrt(3)`, nil},
		{`sqrt(-3-3*i*csch(x))`, `-2*arctan(coth(x)/sqrt(-1-i*csch(x)))*sqrt(3)`, nil},
		{`sqrt(a-i*a*csch(c+d*x))`, `2*atanh(coth(c+d*x)*sqrt(a)/sqrt(a-i*a*csch(c+d*x)))*sqrt(a)/d`, abc},
		{`1/sqrt(a-i*a*csch(c+d*x))`, `2*atanh(coth(c+d*x)*sqrt(a)/sqrt(a-i*a*csch(c+d*x)))/(d*sqrt(a))-atanh(coth(c+d*x)*sqrt(a)/(sqrt(2)*sqrt(a-i*a*csch(c+d*x))))*sqrt(2)/(d*sqrt(a))`, abc},
		{`(a+i*a*csch(c+d*x))^(1/2)`, `2*atanh(coth(c+d*x)*sqrt(a)/sqrt(a+i*a*csch(c+d*x)))*sqrt(a)/d`, abc},
		{`(a+i*a*csch(c+d*x))^(3/2)`, `2*a^(3/2)*atanh(coth(c+d*x)*sqrt(a)/sqrt(a+i*a*csch(c+d*x)))/d+2*a^2*coth(c+d*x)/(d*sqrt(a+i*a*csch(c+d*x)))`, abc},
		{`(a+i*a*csch(c+d*x))^(5/2)`, `2*a^(5/2)*atanh(coth(c+d*x)*sqrt(a)/sqrt(a+i*a*csch(c+d*x)))/d+14/3*a^3*coth(c+d*x)/(d*sqrt(a+i*a*csch(c+d*x)))+2/3*a^2*coth(c+d*x)*sqrt(a+i*a*csch(c+d*x))/d`, abc},
		{`1/(a+i*a*csch(c+d*x))^(1/2)`, `2*atanh(coth(c+d*x)*sqrt(a)/sqrt(a+i*a*csch(c+d*x)))/(d*sqrt(a))-atanh(coth(c+d*x)*sqrt(a)/(sqrt(2)*sqrt(a+i*a*csch(c+d*x))))*sqrt(2)/(d*sqrt(a))`, abc},
		{`1/(a+i*a*csch(c+d*x))^(3/2)`, `2*atanh(coth(c+d*x)*sqrt(a)/sqrt(a+i*a*csch(c+d*x)))/(a^(3/2)*d)-1/2*coth(c+d*x)/(d*(a+i*a*csch(c+d*x))^(3/2))-5/2*atanh(coth(c+d*x)*sqrt(a)/(sqrt(2)*sqrt(a+i*a*csch(c+d*x))))/(a^(3/2)*d*sqrt(2))`, abc},
	}
}

// cschPerfectSquareVariations are further members of the family: both signs of eps, a constant factor
// and sign, a negative or numeric a, larger odd powers of either sign, a nonzero shift and a negative or
// numeric slope.
var cschPerfectSquareVariations = []string{
	"sqrt(2+2*i*csch(3*x+1))",
	"-5*sqrt(a-i*a*csch(c+d*x))/g",
	"(2+3*a)*(a+i*a*csch(c-d*x))^(7/2)",
	"(a-i*a*csch(c+d*x))^(9/2)",
	"1/(3-3*i*csch(2*x+1))^(5/2)",
	"7/(a+i*a*csch(d*x))^(7/2)",
	"1/(a-i*a*csch(c+d*x))^(3/2)",
	"sqrt(-2+2*i*csch(3*x))",
	"sqrt(a+i*a*csch(x))*(a+i*a*csch(x))^(3/2)*sqrt(a+i*a*csch(x))",
	"1/(sqrt(a-i*a*csch(c+d*x))*(a-i*a*csch(c+d*x))^(1/2)*sqrt(a-i*a*csch(c+d*x)))",
}

var cschPerfectSquareBindings = []map[string]complex128{
	{"a": 2.5, "c": 0.7, "d": 1.1, "g": 1.3, "i": 1i},
	{"a": -1.7, "c": -0.9, "d": -0.7, "g": -0.8, "i": 1i},
	{"a": 1.9 - 0.8i, "c": 0.3, "d": 2.4, "g": 2.1, "i": 1i},
}

var cschPerfectSquarePoints = []complex128{
	complex(0.31, 0.17), complex(-0.52, 0.23), complex(0.9, -0.41), complex(-1.3, -0.29),
}

func parseCschTestExpr(t *testing.T, s string) ast.Expr {
	t.Helper()
	parsed, errs := parser.Parse(s)
	if len(errs) > 0 || parsed == nil {
		t.Fatalf("parse %q: %v", s, errs)
	}
	return parsed
}

func cschEnv(binding map[string]complex128, x complex128) map[string]complex128 {
	env := map[string]complex128{"x": x}
	for k, v := range binding {
		env[k] = v
	}
	return env
}

// checkAnswerDerivative asserts d/dx answer = integrand at complex points of every binding (complex AD:
// no branch is assumed, the answer is evaluated with principal branches as written) and returns how many
// points were checked.
func checkAnswerDerivative(t *testing.T, integrand, answer string) int {
	t.Helper()
	f := parseCschTestExpr(t, integrand)
	g := parseCschTestExpr(t, answer)
	checked := 0
	for _, binding := range cschPerfectSquareBindings {
		for _, x := range cschPerfectSquarePoints {
			env := cschEnv(binding, x)
			want, err := cdEval(f, "x", env)
			if err != nil {
				continue
			}
			got, err := cdEval(g, "x", env)
			if err != nil {
				continue
			}
			if cmplx.Abs(got.d-want.v) > 1e-7*(1+cmplx.Abs(want.v)) {
				t.Fatalf("d/dx(answer) != integrand at x=%v, binding %v\nintegrand: %s\nanswer:    %s\nd/dx answer = %v, integrand = %v",
					x, binding, integrand, answer, got.d, want.v)
			}
			checked++
		}
	}
	return checked
}

// TestHyperbolicCschPerfectSquareRubiRows: the 11 failing RUBI rows (all "Undecided" before the route)
// integrate through the public string API to an answer RUBI's own antiderivative is equivalent to.
func TestHyperbolicCschPerfectSquareRubiRows(t *testing.T) {
	for _, row := range cschPerfectSquareRubiRows() {
		row := row
		t.Run(row.integrand, func(t *testing.T) {
			answer, err := IntegrateStringWithParams(row.integrand, "x", row.params)
			if err != nil {
				t.Fatalf("error: %v", err)
			}
			if IsNoElementaryAnswerOutput(answer) || strings.Contains(answer, "Undecided") {
				t.Fatalf("no answer for %q: %s", row.integrand, answer)
			}
			t.Logf("answer: %s", answer)
			if !RubiResultEquivalent(row.integrand, "x", answer, row.expected) {
				t.Fatalf("answer for %q is not equivalent to RUBI's\nanswer:   %s\nexpected: %s", row.integrand, answer, row.expected)
			}
		})
	}
}

// TestHyperbolicCschPerfectSquareRowsReachRoute: reachability. The rows must be answered by the route
// itself with a verified outcome, so the plan cannot pass while the pipeline never calls the route.
func TestHyperbolicCschPerfectSquareRowsReachRoute(t *testing.T) {
	for _, row := range cschPerfectSquareRubiRows() {
		row := row
		t.Run(row.integrand, func(t *testing.T) {
			outcome, err := integrateStringOutcome(row.integrand, "x", row.params, AlgebraicLogDisplayExplicit)
			if err != nil || outcome == nil || outcome.Certificate == nil {
				t.Fatalf("no outcome for %q: %v", row.integrand, err)
			}
			if got := outcome.Certificate.Method; got != hyperbolicCschMethod {
				t.Fatalf("%q answered by %q, want %s", row.integrand, got, hyperbolicCschMethod)
			}
			if !outcome.Certificate.Verified {
				t.Fatalf("%q: the route's outcome is not verified: %+v", row.integrand, outcome.Certificate)
			}
		})
	}
}

// TestHyperbolicCschPerfectSquareAnswersDifferentiate: the route's FINAL answer for the RUBI rows and
// the variations differentiates back to the integrand at complex points off the cuts, for parameters of
// both signs and a complex one (negative control below: a copy scaled by 11/10 fails).
func TestHyperbolicCschPerfectSquareAnswersDifferentiate(t *testing.T) {
	var rows []cschPerfectSquareRubiRow
	rows = append(rows, cschPerfectSquareRubiRows()...)
	for _, v := range cschPerfectSquareVariations {
		rows = append(rows, cschPerfectSquareRubiRow{integrand: v})
	}
	for _, row := range rows {
		row := row
		t.Run(row.integrand, func(t *testing.T) {
			parsed := parseCschTestExpr(t, row.integrand)
			var proof bool
			answer, ok := tryIntegrateHyperbolicCschPerfectSquare(parsed, "x", &proof)
			if !ok {
				t.Fatalf("route declined %q", row.integrand)
			}
			if n := checkAnswerDerivative(t, row.integrand, answer); n < 6 {
				t.Fatalf("%q: only %d complex points could be evaluated", row.integrand, n)
			}
			// Negative control: the same check must refute 11/10 of the answer.
			scaled := "(11/10)*(" + answer + ")"
			if cschDerivativeAgrees(parseCschTestExpr(t, row.integrand), parseCschTestExpr(t, scaled)) {
				t.Fatalf("negative control: 11/10 of the answer to %q was not refuted", row.integrand)
			}
		})
	}
}

// cschDerivativeAgrees is the boolean form of checkAnswerDerivative (no t.Fatalf), for negative controls.
func cschDerivativeAgrees(f, g ast.Expr) bool {
	for _, binding := range cschPerfectSquareBindings {
		for _, x := range cschPerfectSquarePoints {
			env := cschEnv(binding, x)
			want, err := cdEval(f, "x", env)
			if err != nil {
				continue
			}
			got, err := cdEval(g, "x", env)
			if err != nil {
				continue
			}
			if cmplx.Abs(got.d-want.v) > 1e-7*(1+cmplx.Abs(want.v)) {
				return false
			}
		}
	}
	return true
}

// cschImageAt evaluates the plan's image at the value u of its fresh variable.
func cschImageAt(t *testing.T, plan hyperbolicCschPlan, u complex128, binding map[string]complex128) complex128 {
	t.Helper()
	env := map[string]complex128{plan.UName: u}
	for k, v := range binding {
		env[k] = v
	}
	h, err := cdEval(plan.Image, "\x00none", env)
	if err != nil {
		t.Fatalf("image evaluation: %v", err)
	}
	return h.v
}

// TestHyperbolicCschPerfectSquareImageIdentity checks the theorem's identity F = h(v) * D(v) with
// v = coth(theta)/sqrt(R), by complex AD, for the RUBI rows and the variations at parameters of both
// signs: the integrand is the image evaluated at v times v's derivative, as an identity of values.
func TestHyperbolicCschPerfectSquareImageIdentity(t *testing.T) {
	var rows []string
	for _, row := range cschPerfectSquareRubiRows() {
		rows = append(rows, row.integrand)
	}
	rows = append(rows, cschPerfectSquareVariations...)
	for _, integrand := range rows {
		integrand := integrand
		t.Run(integrand, func(t *testing.T) {
			parsed := parseCschTestExpr(t, integrand)
			plan, ok := planHyperbolicCschPerfectSquare(parsed, "x")
			if !ok {
				t.Fatalf("plan declined %q", integrand)
			}
			v := ast.NewDiv(ast.NewCall("coth", cloneExprAST(plan.Theta)), ast.NewCall("sqrt", cloneExprAST(plan.Radicand)))
			checked := 0
			for _, binding := range cschPerfectSquareBindings {
				for _, x := range cschPerfectSquarePoints {
					env := cschEnv(binding, x)
					lhs, err := cdEval(parsed, "x", env)
					if err != nil {
						continue
					}
					vv, err := cdEval(v, "x", env)
					if err != nil {
						continue
					}
					h := cschImageAt(t, plan, vv.v, binding)
					if cmplx.Abs(lhs.v-h*vv.d) > 1e-8*(1+cmplx.Abs(lhs.v)) {
						t.Fatalf("F != h(v)*D(v) at x=%v, binding %v: F=%v, h(v)*D(v)=%v", x, binding, lhs.v, h*vv.d)
					}
					// Negative control: an 11/10 copy of the image is refuted.
					if cmplx.Abs(lhs.v-1.1*h*vv.d) < 1e-6*(1+cmplx.Abs(lhs.v)) {
						t.Fatalf("negative control failed: 11/10 copy of the image agrees at x=%v", x)
					}
					checked++
				}
			}
			if checked < 6 {
				t.Fatalf("%q: only %d points evaluated", integrand, checked)
			}
		})
	}
}

// TestHyperbolicCschPerfectSquareImageShape pins the image of the worked examples: sqrt(3+3*i*csch(x))
// has the image 6/(1-3*u^2) (up to normalisation), the imaginary unit has cancelled, and the other
// members follow (2*a*K/d)*(a*(2-a*u^2))^n/(1-a*u^2).
func TestHyperbolicCschPerfectSquareImageShape(t *testing.T) {
	plan, ok := planHyperbolicCschPerfectSquare(parseCschTestExpr(t, "sqrt(3+3*i*csch(x))"), "x")
	if !ok {
		t.Fatal("plan declined sqrt(3+3*i*csch(x))")
	}
	text := strings.ReplaceAll(formatExpr(plan.Image), " ", "")
	if strings.Contains(strings.ReplaceAll(text, plan.UName, ""), "i") {
		t.Fatalf("the imaginary unit did not cancel in the image: %s", text)
	}
	if strings.Contains(text, "csch") || strings.Contains(text, "coth") {
		t.Fatalf("the image still contains a hyperbolic call: %s", text)
	}
	for _, u := range []complex128{0.3 + 0.1i, -0.7 + 0.4i, 1.2 - 0.5i} {
		want := 6 / (1 - 3*u*u)
		if got := cschImageAt(t, plan, u, nil); cmplx.Abs(got-want) > 1e-12*(1+cmplx.Abs(want)) {
			t.Fatalf("image(%v) = %v, want 6/(1-3u^2) = %v (image text %s)", u, got, want, text)
		}
	}
	t.Logf("image of sqrt(3+3*i*csch(x)): %s", text)

	// n = -2 (k = -3), slope d and a symbolic a: (2*a/d)*(a*(2-a*u^2))^(-2)/(1-a*u^2).
	plan, ok = planHyperbolicCschPerfectSquare(parseCschTestExpr(t, "1/(a+i*a*csch(c+d*x))^(3/2)"), "x")
	if !ok {
		t.Fatal("plan declined 1/(a+i*a*csch(c+d*x))^(3/2)")
	}
	binding := map[string]complex128{"a": 1.7 + 0.2i, "d": 0.9}
	for _, u := range []complex128{0.3 + 0.1i, -0.7 + 0.4i} {
		a, d := binding["a"], binding["d"]
		want := (2 * a / d) / ((a * (2 - a*u*u)) * (a * (2 - a*u*u)) * (1 - a*u*u))
		if got := cschImageAt(t, plan, u, binding); cmplx.Abs(got-want) > 1e-12*(1+cmplx.Abs(want)) {
			t.Fatalf("image(%v) = %v, want %v", u, got, want)
		}
	}
	// A constant factor and a sign are carried verbatim: -5*sqrt(...)/g gives -5/g times the k = 1 image.
	plan, ok = planHyperbolicCschPerfectSquare(parseCschTestExpr(t, "-5*sqrt(a-i*a*csch(c+d*x))/g"), "x")
	if !ok {
		t.Fatal("plan declined -5*sqrt(a-i*a*csch(c+d*x))/g")
	}
	binding = map[string]complex128{"a": 2.3, "d": 1.4, "g": 0.6}
	u := complex(0.4, -0.2)
	want := (2 * binding["a"] / binding["d"]) * (-5 / binding["g"]) / (1 - binding["a"]*u*u)
	if got := cschImageAt(t, plan, u, binding); cmplx.Abs(got-want) > 1e-12*(1+cmplx.Abs(want)) {
		t.Fatalf("image(%v) = %v, want %v", u, got, want)
	}
}

// TestHyperbolicCschPerfectSquareMobiusImageIsWrong: a + eps*i*a*csch(theta) is a*(t + eps*i)^2/(t^2 - 1)
// with t = e^theta. It is NOT the Mobius function a*(t + eps*i)/(t - eps*i) (t^2 - 1 is not
// (t - eps*i)(t + eps*i) = t^2 + 1), and the image (-4a/d)*y^(k+1)/(y^4 - a^2) built from that claim does
// not integrate the integrand: a negative control that fixes why v needs coth(theta).
func TestHyperbolicCschPerfectSquareMobiusImageIsWrong(t *testing.T) {
	for _, eps := range []float64{1, -1} {
		for _, a := range []complex128{3, -2.2, 1.3 + 0.6i} {
			for _, th := range []complex128{1, 0.7 + 0.3i, -0.4 + 1.1i} {
				e := complex(eps, 0)
				tt := cmplx.Exp(th)
				csch := 1 / cmplx.Sinh(th)
				r := a + e*1i*a*csch
				square := a * (tt + e*1i) * (tt + e*1i) / (tt*tt - 1)
				mobius := a * (tt + e*1i) / (tt - e*1i)
				if cmplx.Abs(r-square) > 1e-12*(1+cmplx.Abs(r)) {
					t.Fatalf("a(t+eps*i)^2/(t^2-1) != a + eps*i*a*csch at eps=%v a=%v theta=%v", eps, a, th)
				}
				if cmplx.Abs(r-mobius) < 1e-3*(1+cmplx.Abs(r)) {
					t.Fatalf("the Mobius form unexpectedly equals the radicand at eps=%v a=%v theta=%v", eps, a, th)
				}
			}
		}
	}
	// The briefed image (-4a/d) y^2/(y^4 - a^2) for k = 1 does not reproduce sqrt(3+3*i*csch(x)):
	// F = h(y) * D(y) fails at complex points.
	f := parseCschTestExpr(t, "sqrt(3+3*i*csch(x))")
	mobiusImage := parseCschTestExpr(t, "(-4*3)*y^2/(y^4-3^2)")
	for _, x := range cschPerfectSquarePoints {
		env := cschEnv(map[string]complex128{"i": 1i}, x)
		lhs, err := cdEval(f, "x", env)
		if err != nil {
			continue
		}
		env2 := map[string]complex128{"y": lhs.v}
		h, err := cdEval(mobiusImage, "\x00none", env2)
		if err != nil {
			continue
		}
		if cmplx.Abs(lhs.v-h.v*lhs.d) < 1e-3*(1+cmplx.Abs(lhs.v)) {
			t.Fatalf("the Mobius image agrees with the integrand at x=%v: it must not", x)
		}
	}
}

// TestHyperbolicCschPerfectSquareDeclines: shapes outside the route are declined ("not handled", never
// a verdict): a generic b (elliptic), the sech spelling, a non-affine theta, 1/sinh, an even power
// (rational in csch), a secondary radical, a cofactor, two different arguments and b = 2*i*a.
func TestHyperbolicCschPerfectSquareDeclines(t *testing.T) {
	for _, integrand := range []string{
		"sqrt(a+b*csch(x))",
		"sqrt(a+a*csch(x))",
		"sqrt(a+i*b*csch(x))",
		"sqrt(a+2*i*a*csch(x))",
		"sqrt(a+a*sech(x))",
		"sqrt(a+i*a*sech(x))",
		"sqrt(a+i*a*csch(x^2))",
		"sqrt(a+i*a/sinh(x))",
		"(a+i*a*csch(x))^(3/2)*coth(x)",
		"csch(x)*sqrt(a+i*a*csch(x))",
		"(a+i*a*csch(x))^(1/3)",
		"(a+i*a*csch(x))^2",
		"sqrt(a+i*a*csch(x))*(a+i*a*csch(x))", // an integer power of the radicand is a cofactor here
		"sqrt(a+i*a*csch(x))*sqrt(a-i*a*csch(x))",
		"sqrt(a+i*a*csch(x))*sqrt(b+csch(x))",
		"sqrt(a+i*a*csch(x))*sqrt(a+i*a*csch(2*x))",
		"sqrt(i*0+i*0*csch(x))",
		"sqrt(x+i*x*csch(x))",
		"sqrt(a+i*a*csch(x)+x)",
	} {
		integrand := integrand
		t.Run(integrand, func(t *testing.T) {
			parsed, errs := parser.Parse(integrand)
			if len(errs) > 0 || parsed == nil {
				t.Fatalf("parse: %v", errs)
			}
			if _, ok := planHyperbolicCschPerfectSquare(parsed, "x"); ok {
				t.Fatalf("plan accepted %q", integrand)
			}
			var proof bool
			if out, ok := tryIntegrateHyperbolicCschPerfectSquare(parsed, "x", &proof); ok || out != "" || proof {
				t.Fatalf("route answered %q: %q (proof %v)", integrand, out, proof)
			}
		})
	}
}
