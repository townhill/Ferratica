package polynomial

import (
	"math/cmplx"
	"os"
	"strings"
	"testing"

	"ferratica/ast"
)

var quadradParams = []string{"a", "b", "c", "d", "e", "f"}

// quadradEvalReal evaluates a real-line expression at x with the parameter values env (real-axis conventions).
func quadradEvalReal(t *testing.T, e ast.Expr, x float64, env map[string]float64) complex128 {
	t.Helper()
	v, err := quadradTryEval(e, x, env)
	if err != nil {
		t.Fatalf("evaluate at x=%v: %v", x, err)
	}
	return v
}

func quadradTryEval(e ast.Expr, x float64, env map[string]float64) (complex128, error) {
	cenv := map[string]complex128{"x": complex(x, 0), cdTinyConstantsKey: 0, cdRealAxisKey: 0}
	for k, v := range env {
		cenv[k] = complex(v, 0)
	}
	out, err := cdEval(e, "x", cenv)
	return out.v, err
}

// gauss-Legendre nodes (10 points) on [-1, 1].
var quadradGLNodes = []float64{-0.9739065285171717, -0.8650633666889845, -0.6794095682990244, -0.4333953941292472, -0.1488743389816312,
	0.1488743389816312, 0.4333953941292472, 0.6794095682990244, 0.8650633666889845, 0.9739065285171717}
var quadradGLWeights = []float64{0.0666713443086881, 0.1494513491505806, 0.2190863625159820, 0.2692667193099963, 0.2955242247147529,
	0.2955242247147529, 0.2692667193099963, 0.2190863625159820, 0.1494513491505806, 0.0666713443086881}

func quadradQuad(t *testing.T, f ast.Expr, lo, hi float64, env map[string]float64) complex128 {
	t.Helper()
	const panels = 8
	var sum complex128
	h := (hi - lo) / panels
	for p := 0; p < panels; p++ {
		mid := lo + (float64(p)+0.5)*h
		for i, nd := range quadradGLNodes {
			sum += complex(quadradGLWeights[i]*h/2, 0) * quadradEvalReal(t, f, mid+nd*h/2, env)
		}
	}
	return sum
}

// quadradCheckValues compares F(hi) - F(lo) with the quadrature of the integrand.
func quadradCheckValues(t *testing.T, expr, answer string, lo, hi float64, env map[string]float64) {
	t.Helper()
	fa, ok := sfbpParse(answer)
	if !ok {
		t.Fatalf("answer does not parse: %s", answer)
	}
	fe, _ := sfbpParse(expr)
	want := quadradQuad(t, fe, lo, hi, env)
	vh, errH := quadradTryEval(fa, hi, env)
	vl, errL := quadradTryEval(fa, lo, env)
	if errH != nil || errL != nil {
		t.Fatalf("%s: answer not evaluable on the real axis (%v, %v): %s", expr, errH, errL, answer)
	}
	got := vh - vl
	if cmplx.Abs(got-want) > 1e-8*(1+cmplx.Abs(want)) {
		t.Errorf("%s on [%v, %v] with %v: F(hi)-F(lo) = %v, quadrature = %v\nanswer: %s", expr, lo, hi, env, got, want, answer)
	}
}

func quadradIntegrate(t *testing.T, expr string, params []string) string {
	t.Helper()
	res, err := IntegrateStringWithParams(expr, "x", params)
	if err != nil {
		t.Fatalf("%s: %v", expr, err)
	}
	if !specialAnswerCertifies(expr, res) {
		t.Fatalf("%s: no certified special-function answer: %s", expr, res)
	}
	return res
}

func quadradSlow(t *testing.T) {
	t.Helper()
	if os.Getenv("BL_SLOW_TESTS") == "" {
		t.Skip("set BL_SLOW_TESTS=1 for the parametric quadrature sweeps")
	}
}

// Numeric coefficients: the certified answer also has the right VALUES (quadrature of the integrand, across
// x = 0 where the chart folds), two and three radicals, poles of both orders and a pole base that is a radical
// base. Every sampled function is real on the whole real line, so the quadrature really runs.
func TestQuadradEllipticValuesNumeric(t *testing.T) {
	for _, tc := range []struct {
		expr   string
		lo, hi float64
	}{
		{"sqrt(1+2*x^2)*sqrt(3+5*x^2)/(2+3*x^2)", -1.1, 1.3},
		{"1/((2+3*x^2)^2*sqrt(1+2*x^2)*sqrt(3+5*x^2))", -0.8, 1.2},
		{"1/(sqrt(2+3*x^2)*sqrt(1+2*x^2)*sqrt(3+5*x^2))", -1.5, 0.9},
		{"sqrt(1+2*x^2)*sqrt(3+5*x^2)/sqrt(2+3*x^2)", -1.2, 1.1},
		{"sqrt(1+2*x^2)/((2+3*x^2)^(3/2)*sqrt(3+5*x^2))", -1.0, 1.3},
	} {
		res := quadradIntegrate(t, tc.expr, nil)
		quadradCheckValues(t, tc.expr, res, tc.lo, tc.hi, nil)
	}
}

// The parametric sweep (six parameters, both signs), behind BL_SLOW_TESTS.
func TestQuadradEllipticValuesParametric(t *testing.T) {
	quadradSlow(t)
	positive := map[string]float64{"a": 2, "b": 3, "c": 1, "d": 2, "e": 3, "f": 5}
	mixed := map[string]float64{"a": 1.7, "b": 0.6, "c": 4, "d": -0.9, "e": 2.5, "f": 0.8}
	cases := []struct {
		expr string
		env  map[string]float64
		lo   float64
		hi   float64
	}{
		{"sqrt(c+d*x^2)*sqrt(e+f*x^2)/(a+b*x^2)", positive, -1.1, 1.3},
		{"sqrt(c+d*x^2)*sqrt(e+f*x^2)/(a+b*x^2)", mixed, -1.4, 1.5},
		{"(e+f*x^2)^(1/2)/((a+b*x^2)*(c+d*x^2)^(1/2))", positive, 0.2, 1.7},
		{"1/((a+b*x^2)^2*sqrt(c+d*x^2)*sqrt(e+f*x^2))", positive, -0.8, 1.2},
		{"1/((a+b*x^2)^2*sqrt(c-d*x^2)*sqrt(e+f*x^2))", mixed, -1.2, 1.3},
		{"1/(sqrt(a+b*x^2)*sqrt(c+d*x^2)*sqrt(e+f*x^2))", positive, -1.5, 0.9},
		{"sqrt(c+d*x^2)/((a+b*x^2)^(3/2)*sqrt(e+f*x^2))", positive, -1.0, 1.3},
	}
	for _, tc := range cases {
		res := quadradIntegrate(t, tc.expr, quadradParams)
		// The real-axis form of a three-radical answer depends on the ORDER of the roots -a/b, -c/d, -e/f (the
		// Moebius amplitude is real only for one ordering): at an ordering other than the one the route chose
		// the amplitude leaves the evaluator's range, and only the derivative certificate remains. The numeric
		// test above fixes the ordering and always compares values.
		if fa, ok := sfbpParse(res); ok {
			if _, err := quadradTryEval(fa, tc.hi, tc.env); err != nil {
				t.Logf("%s at %v: values not evaluable (%v), derivative certificate only", tc.expr, tc.env, err)
				continue
			}
		}
		quadradCheckValues(t, tc.expr, res, tc.lo, tc.hi, tc.env)
	}
}

// Representatives of every sub-family with parameter names outside a-f, and a few that are not in the RUBI
// corpus (the six-parameter ones are in TestQuadradEllipticEndToEndParametric).
func TestQuadradEllipticEndToEnd(t *testing.T) {
	cases := []struct {
		expr   string
		params []string
	}{
		{"(1+x^2)^(1/2)*sqrt(2+x^2)/(a+b*x^2)", []string{"a", "b"}},
		{"sqrt(2+d*x^2)/((a+b*x^2)*sqrt(3+f*x^2))", []string{"a", "b", "d", "f"}},
		{"(1+x^2)^(3/2)/((2+x^2)^(1/2)*(3+4*x^2))", nil},
		{"1/(sqrt(1+x^2)*sqrt(2+x^2)*sqrt(3+x^2))", nil},
	}
	for _, tc := range cases {
		quadradIntegrate(t, tc.expr, tc.params)
	}
}

func TestQuadradEllipticEndToEndParametric(t *testing.T) {
	quadradSlow(t)
	for _, tc := range []struct {
		expr   string
		params []string
	}{
		{"1/(sqrt(1+x^2)*sqrt(2+x^2)*sqrt(a+b*x^2))", []string{"a", "b"}},
		{"1/((a+b*x^2)*sqrt(2+d*x^2)*sqrt(3+f*x^2))", []string{"a", "b", "d", "f"}},
		{"(c+d*x^2)^(3/2)/((a+b*x^2)*(e+f*x^2)^(1/2))", quadradParams},
		{"sqrt(p+q*x^2)*sqrt(r+s*x^2)/(g+h*x^2)", []string{"g", "h", "p", "q", "r", "s"}},
		{"sqrt(c+d*x^2)/((a+b*x^2)^(3/2)*sqrt(e+f*x^2))", quadradParams},
	} {
		quadradIntegrate(t, tc.expr, tc.params)
	}
}

func TestQuadradEllipticRefutesTamperedAnswer(t *testing.T) {
	expr := "sqrt(1+x^2)*sqrt(2+x^2)/(a+b*x^2)"
	res := quadradIntegrate(t, expr, []string{"a", "b"})
	tampered := "(11/10)*(" + res + ")"
	if verifyHypergeometricAnswerByComplexAD(expr, tampered, "x").Certifies() {
		t.Fatalf("a tampered answer was certified")
	}
}

func TestQuadradEllipticDeclinesOutsideTheClass(t *testing.T) {
	for _, expr := range []string{
		"sqrt(1+x^2)/(a+b*x^2)",                           // one radical: genus 0
		"x*sqrt(c+d*x^2)*sqrt(e+f*x^2)",                   // odd in x
		"sqrt(1+x^2)*sqrt(2+x^3)/(a+b*x^2)",               // a cubic radicand
		"sqrt(1+x^2)*sqrt(2+x^2)*sqrt(3+x^2)*sqrt(5+x^2)", // four radicals: genus 2
		"sin(x)*sqrt(1+x^2)*sqrt(2+x^2)",
	} {
		parsed, _ := sfbpParse(expr)
		if data, ok := quadradRead(parsed, "x", []string{"a", "b"}); ok {
			t.Errorf("%s was read as a quadratic-radical integrand: %d atoms", expr, len(data.atoms))
		}
	}
}

// RUBI's integrand 1/((a+b x^2) sqrt(c+d x^2)): radicals in a denominator carry the sign of the denominator.
func TestQuadradRadicalInDenominatorSign(t *testing.T) {
	parsed, _ := sfbpParse("1/(sqrt(c+d*x^2)*sqrt(e+f*x^2))")
	data, ok := quadradRead(parsed, "x", quadradParams)
	if !ok || len(data.atoms) != 2 {
		t.Fatalf("not read")
	}
	if strings.Contains(sfbpKey(data.f1), "sqrt") {
		t.Fatalf("radical left in the rational part: %s", sfbpKey(data.f1))
	}
}

// Class B/A of integrate_quadrad_elliptic_binomial.go: certified answers whose VALUES also match quadrature.
func TestQuadradBinomialValuesAgainstQuadrature(t *testing.T) {
	cases := []struct {
		expr   string
		params []string
		env    map[string]float64
		lo, hi float64
	}{
		{"1/sqrt(a+b*(c+d*x)^4)", []string{"a", "b", "c", "d"}, map[string]float64{"a": 1.5, "b": 0.7, "c": 0.1, "d": 0.6}, -1, 1.3},
		{"1/sqrt(a+b*(c+d*x)^4)", []string{"a", "b", "c", "d"}, map[string]float64{"a": 2.5, "b": -0.4, "c": -0.2, "d": 0.5}, -1, 1.5},
		{"x/sqrt(a+b*(c+d*x)^4)", []string{"a", "b", "c", "d"}, map[string]float64{"a": 1.5, "b": 0.7, "c": 0.1, "d": 0.6}, -1, 1.3},
		{"sqrt(a+b*(c*x^2)^(3/2))", []string{"a", "b", "c"}, map[string]float64{"a": 2, "b": 0.5, "c": 1.3}, 0.3, 1.3},
		{"sqrt(a+b*(c*x^2)^(3/2))", []string{"a", "b", "c"}, map[string]float64{"a": 2, "b": -0.5, "c": 1.3}, 0.3, 1.3},
		{"x*sqrt(a+b*sqrt(c*x^3))", []string{"a", "b", "c"}, map[string]float64{"a": 2, "b": 0.5, "c": 1.3}, 0.4, 2},
		{"sqrt(a+b*sqrt(c*x^3))/x^2", []string{"a", "b", "c"}, map[string]float64{"a": 2, "b": 0.5, "c": 1.3}, 0.4, 2},
	}
	for _, tc := range cases {
		res := quadradIntegrate(t, tc.expr, tc.params)
		quadradCheckValues(t, tc.expr, res, tc.lo, tc.hi, tc.env)
	}
}

func TestQuadradBinomialVariationsCertify(t *testing.T) {
	for _, expr := range []string{
		"(c+d*x)^2/sqrt(a+b*(c+d*x)^4)",
		"x^2*sqrt(a+b*(c*x^2)^(3/2))",
		"x^2*sqrt(a+b*sqrt(c*x^3))",
		"1/sqrt(a+b*(p+q*x)^4)",
	} {
		params := []string{"a", "b", "c", "d", "p", "q"}
		res, err := IntegrateStringWithParams(expr, "x", params)
		if err != nil || !verifyHypergeometricAnswerByComplexAD(expr, res, "x").Certifies() {
			t.Errorf("%s: not certified: %v %s", expr, err, res)
		}
	}
}

func TestQuadradBinomialRefutesTamperAndDeclines(t *testing.T) {
	expr := "sqrt(a+b*(c*x^2)^(3/2))"
	res := quadradIntegrate(t, expr, []string{"a", "b", "c"})
	if verifyHypergeometricAnswerByComplexAD(expr, "(11/10)*("+res+")", "x").Certifies() {
		t.Fatal("tampered answer certified")
	}
	plain, _ := sfbpParse("sqrt(a+b*x^3)")
	if _, ok := quadradMonomialImage(plain, "x", nil); ok {
		t.Error("a plain binomial has no monomial radical")
	}
	pure, _ := sfbpParse("1/sqrt(a+b*x^4)")
	if _, ok := quadradAffineImage(pure, "x", nil); ok {
		t.Error("x^4 is not an affine shift")
	}
}
