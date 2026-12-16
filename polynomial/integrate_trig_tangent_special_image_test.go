package polynomial

import (
	"math"
	"math/cmplx"
	"strings"
	"testing"

	"ferratica/ast"
)

// Ferratica-r5iaw: RUBI batch 23 tangent rows (integrate_trig_tangent_special_image.go). Every row
// below was Undecided on main 7e9c52386; each must now be answered by the new route, certified by
// branch-aware complex AD against the integrand, and the 11/10 tamper of the answer must be refuted.

func ttsiCertifyAndTamper(t *testing.T, integrand, answer string) {
	t.Helper()
	if ver := verifyHypergeometricAnswerByComplexAD(integrand, answer, "x"); !ver.Certifies() {
		t.Fatalf("answer for %q is not certified by complex AD: %s (%s)", integrand, answer, ver.Details)
	}
	tampered := "(11/10)*(" + answer + ")"
	if ver := verifyHypergeometricAnswerByComplexAD(integrand, tampered, "x"); !ver.Refuted() {
		t.Fatalf("complex AD did not refute the tampered answer for %q: %s (%s)", integrand, tampered, ver.Details)
	}
}

func ttsiRouteAnswer(t *testing.T, integrand string, params []string) string {
	t.Helper()
	out, err := integrateStringOutcome(integrand, "x", params, AlgebraicLogDisplayExplicit)
	if err != nil {
		t.Fatalf("integrateStringOutcome(%q): %v", integrand, err)
	}
	if out.Status != IntegrationStatusSuccess || out.Certificate == nil {
		t.Fatalf("%q: status %q, answer %q", integrand, out.Status, out.Formatted)
	}
	if out.Certificate.Method != "trig-tangent-special-image" {
		t.Fatalf("%q: answered by %q, want trig-tangent-special-image: %s", integrand, out.Certificate.Method, out.Formatted)
	}
	if !strings.Contains(out.Formatted, "Hypergeometric2F1") && !strings.Contains(out.Formatted, "AppellF1") {
		t.Fatalf("%q: answer has no special function: %s", integrand, out.Formatted)
	}
	return out.Formatted
}

// TestTrigTangentSpecialImageRubiB23Rows: one RUBI row per family (the parameter e spelled g, which the
// verifier would otherwise read as Euler's number).
func TestTrigTangentSpecialImageRubiB23Rows(t *testing.T) {
	rows := []struct {
		integrand string
		params    []string
	}{
		// symbolic power of sec beside (a+i*a*tan)^n: kappa (symbolic) and the Q(i) split
		{"(g*sec(c+d*x))^m*(a+i*a*tan(c+d*x))^n", []string{"a", "c", "d", "g", "m", "n"}},
		{"(g*sec(c+d*x))^m/(a+i*a*tan(c+d*x))^2", []string{"a", "c", "d", "g", "m"}},
		{"(g*sec(c+d*x))^m*(a+i*a*tan(c+d*x))^(3/2)", []string{"a", "c", "d", "g", "m"}},
		{"(a+i*a*tan(c+d*x))^n/(g*sec(c+d*x))^(2*n)", []string{"a", "c", "d", "g", "n"}},
		{"(g*sec(c+d*x))^(1-n)*(a+i*a*tan(c+d*x))^n", []string{"a", "c", "d", "g", "n"}},
		// rational power of sec (the chart's existing kappa) beside a square root: the Q(i) split
		{"(g*sec(c+d*x))^(7/3)/sqrt(a+i*a*tan(c+d*x))", []string{"a", "c", "d", "g"}},
		// odd total parity: kappa_w
		{"sec(c+d*x)*(a+i*a*tan(c+d*x))^n", []string{"a", "c", "d", "n"}},
		{"cos(c+d*x)^3*(a+i*a*tan(c+d*x))^n", []string{"a", "c", "d", "n"}},
		{"(g*sec(c+d*x))^(3/2)*(a+i*a*tan(c+d*x))^n", []string{"a", "c", "d", "g", "n"}},
		// symbolic power of cos
		{"(g*cos(c+d*x))^m/(a+i*a*tan(c+d*x))", []string{"a", "c", "d", "g", "m"}},
		// even parity: the chart image reached no special route before
		{"cos(c+d*x)^2*(a+b*tan(c+d*x))^n", []string{"a", "b", "c", "d", "n"}},
		{"cot(c+d*x)*(a+b*tan(c+d*x))^n", []string{"a", "b", "c", "d", "n"}},
		{"(a+b*tan(c+d*x))^m/(f+g*tan(c+d*x))", []string{"a", "b", "c", "d", "f", "g", "m"}},
		{"tan(c+d*x)^m*(A+B*tan(c+d*x))/(a+b*tan(c+d*x))", []string{"A", "B", "a", "b", "c", "d", "m"}},
		{"(a+i*a*tan(c+d*x))^m*(f-i*f*tan(c+d*x))^n", []string{"a", "c", "d", "f", "m", "n"}},
		{"(d*sec(c+f*x))^m/(a+b*tan(c+f*x))", []string{"a", "b", "c", "d", "f", "m"}},
	}
	for _, row := range rows {
		row := row
		t.Run(row.integrand, func(t *testing.T) {
			answer := ttsiRouteAnswer(t, row.integrand, row.params)
			ttsiCertifyAndTamper(t, row.integrand, answer)
		})
	}
}

// TestTrigTangentSpecialImageVariations: the same families with the cot chart, the conjugate sign
// a-i*a*tan, a numeric slope and other powers, so the route is not keyed to the RUBI spellings. A
// variation an older route already answers keeps that route (tan^m/(a+i*a*tan): the imaginary-unit
// conjugate split), so only a certified answer is required here, not this route's method.
func TestTrigTangentSpecialImageVariations(t *testing.T) {
	rows := []struct {
		integrand string
		params    []string
	}{
		{"(g*sec(c+d*x))^m*(a-i*a*tan(c+d*x))^n", []string{"a", "c", "d", "g", "m", "n"}},
		{"(g*csc(c+d*x))^m*(a+i*a*cot(c+d*x))^n", []string{"a", "c", "d", "g", "m", "n"}},
		{"csc(c+d*x)*(a-i*a*cot(c+d*x))^n", []string{"a", "c", "d", "n"}},
		{"(g*sec(2*x))^m*(1+i*tan(2*x))^n", []string{"g", "m", "n"}},
		{"sec(x)^3*(a+i*a*tan(x))^n", []string{"a", "n"}},
		{"sin(c+d*x)^2*(a+b*tan(c+d*x))^n", []string{"a", "b", "c", "d", "n"}},
		{"cot(c+d*x)^2*(a+b*tan(c+d*x))^n", []string{"a", "b", "c", "d", "n"}},
		{"tan(c+d*x)^m/(a+i*a*tan(c+d*x))", []string{"a", "c", "d", "m"}},
	}
	for _, row := range rows {
		row := row
		t.Run(row.integrand, func(t *testing.T) {
			out, err := integrateStringOutcome(row.integrand, "x", row.params, AlgebraicLogDisplayExplicit)
			if err != nil || out.Status != IntegrationStatusSuccess {
				t.Fatalf("%q: err %v, outcome %+v", row.integrand, err, out)
			}
			ttsiCertifyAndTamper(t, row.integrand, out.Formatted)
		})
	}
}

// TestTrigTangentSpecialImageDefiniteIntegral checks two answers independently of the complex-AD
// machinery: answer(x1) - answer(x0) against Simpson's rule on the real integrand, on an interval where
// every base is positive and no branch is crossed.
func TestTrigTangentSpecialImageDefiniteIntegral(t *testing.T) {
	cases := []struct {
		integrand string
		params    []string
		bind      map[string]float64
		f         func(x float64) float64
	}{
		{
			"cos(c+d*x)^2*(a+b*tan(c+d*x))^n", []string{"a", "b", "c", "d", "n"},
			map[string]float64{"a": 2, "b": 1, "c": 0.1, "d": 1.3, "n": 0.35},
			func(x float64) float64 {
				th := 0.1 + 1.3*x
				return math.Pow(math.Cos(th), 2) * math.Pow(2+math.Tan(th), 0.35)
			},
		},
		{
			"(g*sec(c+d*x))^m*(a+b*tan(c+d*x))^n", []string{"a", "b", "c", "d", "g", "m", "n"},
			map[string]float64{"a": 1.5, "b": 0.8, "c": 0.2, "d": 0.9, "g": 1.7, "m": 0.6, "n": -0.4},
			func(x float64) float64 {
				th := 0.2 + 0.9*x
				return math.Pow(1.7/math.Cos(th), 0.6) * math.Pow(1.5+0.8*math.Tan(th), -0.4)
			},
		},
	}
	for _, tc := range cases {
		tc := tc
		t.Run(tc.integrand, func(t *testing.T) {
			out, err := integrateStringOutcome(tc.integrand, "x", tc.params, AlgebraicLogDisplayExplicit)
			if err != nil || out.Status != IntegrationStatusSuccess {
				t.Fatalf("%q: err %v, outcome %+v", tc.integrand, err, out)
			}
			parsed := mustParseExpr(t, out.Formatted)
			at := func(x float64) complex128 {
				env := map[string]complex128{"x": complex(x, 0), "i": complex(0, 1)}
				for k, v := range tc.bind {
					env[k] = complex(v, 0)
				}
				v, err := cdEval(parsed, "x", env)
				if err != nil {
					t.Fatalf("answer undefined at x=%v: %v (%s)", x, err, out.Formatted)
				}
				return v.v
			}
			const x0, x1, n = 0.05, 0.6, 4000
			delta := at(x1) - at(x0)
			h := (x1 - x0) / n
			sum := tc.f(x0) + tc.f(x1)
			for k := 1; k < n; k++ {
				w := 2.0
				if k%2 == 1 {
					w = 4.0
				}
				sum += w * tc.f(x0+float64(k)*h)
			}
			want := sum * h / 3
			if cmplx.Abs(delta-complex(want, 0)) > 1e-7*(1+math.Abs(want)) {
				t.Fatalf("answer(x1)-answer(x0) = %v, Simpson = %.12g (%s)", delta, want, out.Formatted)
			}
		})
	}
}

// TestTrigTangentConjugateSplitHelpers pins the Q(i) split: rho times the split reproduces the image, and
// the proportionality tests accept exactly the bases they name.
func TestTrigTangentConjugateSplitHelpers(t *testing.T) {
	if s, ok := ttsiImaginaryRatio(mustParseExpr(t, "a"), mustParseExpr(t, "i*a"), "u"); !ok || s != 1 {
		t.Fatalf("a + i*a*u: got (%d, %v), want (1, true)", s, ok)
	}
	if s, ok := ttsiImaginaryRatio(mustParseExpr(t, "2*c"), mustParseExpr(t, "-2*i*c"), "u"); !ok || s != -1 {
		t.Fatalf("2c - 2i*c*u: got (%d, %v), want (-1, true)", s, ok)
	}
	if _, ok := ttsiImaginaryRatio(mustParseExpr(t, "a"), mustParseExpr(t, "b"), "u"); ok {
		t.Fatalf("a + b*u accepted as proportional to 1+-i*u")
	}
	// Exact, not within a tolerance: beta = (1+10^-12)*i*alpha is not proportional to i*alpha.
	if _, ok := ttsiImaginaryRatio(mustParseExpr(t, "a"), mustParseExpr(t, "(1+10^(-12))*i*a"), "u"); ok {
		t.Fatalf("a + (1+10^-12)*i*a*u accepted as proportional to 1+i*u")
	}
	if s, ok := ttsiImaginaryRatio(mustParseExpr(t, "a/i"), mustParseExpr(t, "a"), "u"); !ok || s != 1 {
		t.Fatalf("a/i + a*u = (a/i)*(1+i*u): got (%d, %v), want (1, true)", s, ok)
	}
	for _, tc := range []struct {
		base string
		ok   bool
	}{{"1+u^2", true}, {"3*g+3*g*u^2", true}, {"u^2+1", true}, {"1+u", false}, {"1+u+u^2", false}, {"u^2", false},
		// Codex review of PR #378: a numeric tolerance accepted this as 1+u^2 and the split dropped u^4/10^12.
		{"1+u^2+u^4/10^12", false}, {"(1+10^(-12))+u^2", false}, {"a+a*u^2", true}, {"a+(a+10^(-15))*u^2", false}} {
		if _, ok := ttsiConjugateQuadratic(mustParseExpr(t, tc.base), "u"); ok != tc.ok {
			t.Errorf("ttsiConjugateQuadratic(%q) = %v, want %v", tc.base, ok, tc.ok)
		}
	}
	image := mustParseExpr(t, "(g^2)^(m/2)*(1+u^2)^(m/2)*(a+i*a*u)^n/(d*(1+u^2))")
	split, rho, ok := ttsiConjugateSplit(image, "u", []string{"a", "d", "g", "m", "n"})
	if !ok || split == nil || rho == nil {
		t.Fatalf("no split of %s", formatExpr(image))
	}
	text := formatExpr(split)
	if strings.Contains(text, "u^2") {
		t.Fatalf("split %s still has a power of 1+u^2", text)
	}
	product := mustParseExpr(t, "("+formatExpr(rho)+")*("+text+")")
	for _, pt := range []complex128{complex(0.3, 0.1), complex(-0.7, 0.2), complex(1.1, -0.05)} {
		env := map[string]complex128{"i": complex(0, 1), "a": 1.3, "d": 0.7, "g": 1.9, "m": 0.4, "n": -0.6, "u": pt}
		want, errW := cdEval(image, "u", env)
		got, errG := cdEval(product, "u", env)
		if errW != nil || errG != nil {
			t.Fatalf("evaluation failed: %v %v", errW, errG)
		}
		if cmplx.Abs(want.v-got.v) > 1e-9*(1+cmplx.Abs(want.v)) {
			t.Fatalf("rho*split = %v, image = %v at u = %v (split %s, rho %s)", got.v, want.v, pt, text, formatExpr(rho))
		}
	}
}

// TestTrigTangentSpecialImageDeclines: no trig call, no symbolic or radical power, and a nested request
// are "not handled".
func TestTrigTangentSpecialImageDeclines(t *testing.T) {
	for _, expr := range []string{"x^m*(a+b*x)^n", "cos(x)^2*(1+tan(x))^3"} {
		if out, ok := trigTangentSpecialImageFallbackOutcome(expr, "x", nil, nil, nil); ok {
			t.Errorf("%q answered: %+v", expr, out)
		}
	}
	nested := &IntegrateOptions{nestedWork: true}
	if out, ok := trigTangentSpecialImageFallbackOutcome("cos(x)^2*(a+b*tan(x))^n", "x", nil, nested, nil); ok {
		t.Errorf("nested request answered: %+v", out)
	}
}

// TestTrigTangentSpecialImageNearConjugateQuadratic is the counterexample of the Codex review of PR #378:
// 1+tan^2+tan^4/10^12 is NOT a multiple of 1+tan^2, so the Q(i) split must not apply to it. With the
// tolerance-based test the route returned an answer whose derivative had relative error ~1e-4 at
// tan(x) = 10^4, invisible at the certificate's sample points. The route may decline; if it answers, the
// answer must differentiate back to the integrand there.
func TestTrigTangentSpecialImageNearConjugateQuadratic(t *testing.T) {
	const integrand = "(1+i*tan(x))^n*(1+tan(x)^2+tan(x)^4/10^12)"
	// The Jacobian factor 1/(1+u^2) is split (it IS a multiple of 1+u^2); the quartic base must stay as it is.
	image := mustParseExpr(t, "(1+i*u)^n*(1+u^2+u^4/10^12)/(1+u^2)")
	if split, rho, ok := ttsiConjugateSplit(image, "u", []string{"n"}); ok {
		text := formatExpr(split)
		if !strings.Contains(text, "u^4") {
			t.Fatalf("the split dropped the quartic base: %s", text)
		}
		product := ast.Expr(split)
		if rho != nil {
			product = ast.NewMul(rho, split)
		}
		for _, pt := range []complex128{complex(0.3, 0.1), complex(40, 0.5), complex(-3, 2)} {
			env := map[string]complex128{"i": complex(0, 1), "n": 0.35, "u": pt}
			want, errW := cdEval(image, "u", env)
			got, errG := cdEval(product, "u", env)
			if errW != nil || errG != nil || cmplx.Abs(want.v-got.v) > 1e-9*(1+cmplx.Abs(want.v)) {
				t.Fatalf("rho*split %v differs from the image %v at u = %v (%v %v; split %s)", got.v, want.v, pt, errW, errG, text)
			}
		}
	}
	out, ok := trigTangentSpecialImageFallbackOutcome(integrand, "x", nil, &IntegrateOptions{Params: []string{"n"}}, nil)
	if !ok {
		return
	}
	answer := mustParseExpr(t, out.Formatted)
	f := mustParseExpr(t, integrand)
	for _, tanX := range []float64{0.7, 30, 1e4} {
		env := map[string]complex128{"x": complex(math.Atan(tanX), 0), "i": complex(0, 1), "n": 0.35}
		d, errA := cdEval(answer, "x", env)
		v, errF := cdEval(f, "x", env)
		if errA != nil || errF != nil {
			t.Fatalf("evaluation at tan(x) = %g failed: %v %v (%s)", tanX, errA, errF, out.Formatted)
		}
		if cmplx.Abs(d.d-v.v) > 1e-7*cmplx.Abs(v.v) {
			t.Fatalf("at tan(x) = %g the answer's derivative %v differs from the integrand %v (%s)", tanX, d.d, v.v, out.Formatted)
		}
	}
}
