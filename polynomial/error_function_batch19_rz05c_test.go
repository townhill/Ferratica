package polynomial

import (
	"math"
	"math/cmplx"
	"strings"
	"testing"

	"ferratica/ast"
)

// erfRz05cSolve integrates and certifies independently; "0" as expected text so that the equal-string shortcut
// cannot certify anything.
func erfRz05cSolve(t *testing.T, expr string, params []string) string {
	t.Helper()
	got, err := IntegrateStringWithParams(expr, "x", params)
	if err != nil || strings.Contains(got, "Undecided") || strings.Contains(got, "Non-elementary") {
		t.Fatalf("%s: err=%v result=%q", expr, err, got)
	}
	if strings.Contains(got, "Whittaker") {
		t.Fatalf("%s: answer in an unverifiable Whittaker form: %s", expr, got)
	}
	if !RubiResultEquivalent(expr, "x", got, "0") {
		t.Fatalf("%s: answer not certified: %s", expr, got)
	}
	return got
}

// RUBI 8.1 rows that were Undecided in batch 19 (Ferratica-rz05c), with variations of each family.
func TestErrorFunctionSquareOverOddPowerRz05c(t *testing.T) {
	b := []string{"b"}
	for _, expr := range []string{
		"erf(b*x)^2/x^3", "erf(b*x)^2/x^5", "erf(b*x)^2/x^7",
		"erfc(b*x)^2/x^3", "erfc(b*x)^2/x^5", "erfc(b*x)^2/x^7",
		"erfi(b*x)^2/x^3", "erfi(b*x)^2/x^5", "erfi(b*x)^2/x^7",
		// variations not in the corpus
		"erf(x)^2/x^3", "erfi(2*x)^2/x^3", "erf(b*x)*erfc(b*x)/x^3",
	} {
		t.Run(expr, func(t *testing.T) { erfRz05cSolve(t, expr, b) })
	}
}

func TestErrorFunctionTimesOwnGaussianOverEvenPowerRz05c(t *testing.T) {
	b := []string{"b"}
	for _, expr := range []string{
		"erf(b*x)/(exp(b^2*x^2)*x^2)", "erf(b*x)/(exp(b^2*x^2)*x^4)",
		"erfc(b*x)/(exp(b^2*x^2)*x^2)", "erfc(b*x)/(exp(b^2*x^2)*x^4)",
		// variations not in the corpus
		"erf(b*x)*exp(-b^2*x^2)/x^6", "erfi(b*x)*exp(b^2*x^2)/x^2", "erf(3*x)*exp(-9*x^2)/x^2",
	} {
		t.Run(expr, func(t *testing.T) { erfRz05cSolve(t, expr, b) })
	}
}

func TestErrorFunctionSquareOfAffineArgumentRz05c(t *testing.T) {
	for _, tc := range []struct {
		expr   string
		params []string
	}{
		{"erf(a+b*x)^2", []string{"a", "b"}}, {"(c+d*x)*erf(a+b*x)^2", []string{"a", "b", "c", "d"}},
		{"erfc(a+b*x)^2", []string{"a", "b"}}, {"(c+d*x)*erfc(a+b*x)^2", []string{"a", "b", "c", "d"}},
		// variations not in the corpus
		{"erf(1+2*x)^2", nil}, {"x*erf(a+b*x)^2", []string{"a", "b"}}, {"erf(a+b*x)*erfc(a+b*x)", []string{"a", "b"}},
	} {
		t.Run(tc.expr, func(t *testing.T) { erfRz05cSolve(t, tc.expr, tc.params) })
	}
}

func TestErrorFunctionOfLogPowerChartRz05c(t *testing.T) {
	p := []string{"a", "b", "c", "d", "n"}
	pm := []string{"a", "b", "c", "d", "e", "m", "n"}
	for _, tc := range []struct {
		expr   string
		params []string
	}{
		{"x^2*erf(d*(a+b*log(c*x^n)))", p}, {"x*erf(d*(a+b*log(c*x^n)))", p}, {"erf(d*(a+b*log(c*x^n)))", p},
		{"erf(d*(a+b*log(c*x^n)))/x^2", p}, {"erf(d*(a+b*log(c*x^n)))/x^3", p}, {"(e*x)^m*erf(d*(a+b*log(c*x^n)))", pm},
		{"x^2*erfc(d*(a+b*log(c*x^n)))", p}, {"x*erfc(d*(a+b*log(c*x^n)))", p}, {"erfc(d*(a+b*log(c*x^n)))", p},
		{"erfc(d*(a+b*log(c*x^n)))/x^2", p}, {"erfc(d*(a+b*log(c*x^n)))/x^3", p}, {"(e*x)^m*erfc(d*(a+b*log(c*x^n)))", pm},
		{"x^2*erfi(d*(a+b*log(c*x^n)))", p}, {"x*erfi(d*(a+b*log(c*x^n)))", p}, {"erfi(d*(a+b*log(c*x^n)))", p},
		{"erfi(d*(a+b*log(c*x^n)))/x^2", p}, {"erfi(d*(a+b*log(c*x^n)))/x^3", p}, {"(e*x)^m*erfi(d*(a+b*log(c*x^n)))", pm},
		// variations not in the corpus
		{"erf(a+b*log(x))", []string{"a", "b"}}, {"x^3*erf(log(x))", nil}, {"erf(a+b*log(c*x^3))/x^4", []string{"a", "b", "c"}},
	} {
		t.Run(tc.expr, func(t *testing.T) { erfRz05cSolve(t, tc.expr, tc.params) })
	}
}

// A Gaussian with an integer coefficient has a verified erf primitive: the Whittaker M spelling, which no
// check certifies, must not answer first.
func TestNegativeGaussianIsAnsweredInErfRz05c(t *testing.T) {
	for _, expr := range []string{"exp(-2*x^2)", "exp(-3*x^2)", "3*exp(-4*x^2)"} {
		t.Run(expr, func(t *testing.T) {
			got := erfRz05cSolve(t, expr, nil)
			if !strings.Contains(got, "erf(") {
				t.Fatalf("%s: want an erf answer, got %s", expr, got)
			}
		})
	}
	// The pure exponential-power family of higher degree stays with the Whittaker route.
	parsed, _ := parseStandaloneExpr("exp(x^3)")
	if _, ok := tryIntegrateMonomialExpPowerWhittakerM(parsed, "x"); !ok {
		t.Fatal("exp(x^3): the Whittaker route declined")
	}
}

// erfi(sqrt(S)*L) = (sqrt(S)/sqrt(-S))*erf(sqrt(-S)*L) for either value of the roots (erfi(i*z) = i*erf(z),
// DLMF 7.2.1, and both functions are odd): the rewrite must be an identity of values, checked numerically.
func TestErrorAtomSignNormalFormIsAnIdentityRz05c(t *testing.T) {
	for _, tc := range []struct{ in, wantAtom string }{
		{"erfi(sqrt(-(b^2))*x)/sqrt(-(b^2))", "erf(b*x)"},
		{"erfi(sqrt((-2)*b^2)*x)/sqrt((-2)*b^2)", "erf("},
		{"erf(sqrt(-(b^2))*(x+1))/sqrt(-(b^2))", "erfi(b*(x+1))"},
		{"erfi(sqrt(b^2)*x)/sqrt(b^2)", "erfi(b*x)"},
		{"erf(sqrt(4*b^2)*x)*sqrt(4*b^2)", "erf(2*b*x)"},
	} {
		parsed, ok := sfbpParse(tc.in)
		if !ok {
			t.Fatalf("parse %s", tc.in)
		}
		out := sfbpErrorAtomNormalForm(parsed)
		text := sfbpKey(out)
		if !strings.Contains(strings.ReplaceAll(text, " ", ""), tc.wantAtom) {
			t.Errorf("%s: want atom %s, got %s", tc.in, tc.wantAtom, text)
		}
		if strings.Contains(text, "erfi(sqrt(-") || strings.Contains(text, "erf(sqrt(-") {
			t.Errorf("%s: negative radicand left under an error function: %s", tc.in, text)
		}
		for _, bind := range []map[string]complex128{
			{"b": 1.3, "x": 0.7 + 0.2i}, {"b": -0.6, "x": -1.1 + 0.4i}, {"b": 0.4 + 0.9i, "x": 0.3 - 0.5i},
		} {
			want, okW := erfRz05cEval(parsed, bind)
			got, okG := erfRz05cEval(out, bind)
			if !okW || !okG {
				t.Fatalf("%s: evaluation failed at %v", tc.in, bind)
			}
			if d := want - got; real(d)*real(d)+imag(d)*imag(d) > 1e-20*(1+real(want)*real(want)+imag(want)*imag(want)) {
				t.Errorf("%s at %v: %v became %v (%s)", tc.in, bind, want, got, text)
			}
		}
	}
	// Nothing to do: the expression comes back unchanged.
	for _, in := range []string{"erf(b*x)", "erfi(sqrt(c)*x)", "erf(sqrt(x))", "sqrt(-(b^2))*x"} {
		parsed, _ := sfbpParse(in)
		if got := sfbpKey(sfbpErrorAtomNormalForm(parsed)); got != sfbpKey(parsed) {
			t.Errorf("%s: changed to %s", in, got)
		}
	}
}

func erfRz05cEval(e ast.Expr, bind map[string]complex128) (complex128, bool) {
	out, err := cdEval(e, "x", bind)
	return out.v, err == nil
}

// erfc(z) must keep its relative accuracy where erf(z) rounds to 1. Reference values: math.Erfc, which
// computes erfc on the real line directly (not as 1 - erf).
func TestComplexErfcKeepsRelativeAccuracyRz05c(t *testing.T) {
	for _, x := range []float64{3, 6, 9, 12} {
		want := math.Erfc(x)
		got, ok := cmplxErfc(complex(x, 0))
		if !ok {
			t.Fatalf("erfc(%v): not evaluated", x)
		}
		if rel := math.Abs(real(got)-want) / want; rel > 1e-12 || math.Abs(imag(got)) > want*1e-12 {
			t.Errorf("erfc(%v) = %v, want %g (relative error %g)", x, got, want, rel)
		}
	}
	// Off the real axis: erf(z) + erfc(z) = 1 where erf is moderate.
	for _, z := range []complex128{0.3 + 0.4i, -1.2 + 0.7i, 2 - 1i} {
		e, _ := cmplxErf(z)
		c, _ := cmplxErfc(z)
		if d := cmplx.Abs(e + c - 1); d > 1e-14 {
			t.Errorf("erf + erfc at %v differs from 1 by %g", z, d)
		}
	}
}

// The 256-bit recheck now evaluates erf, erfc and erfi. The chart answer of x^2*erfc(d*(a+b*log(c*x^n)))
// carries K*erf(v) with K ~ 3e4 and erf(v) ~ 1 on parameter set 2: float64 AD leaves a residue of 2.85e-5 at
// x = -0.4+0.1i from the locally constant ratio's derivative, and at 256 bits the sample agrees. The controls
// must still be refused: the answer scaled by 11/10, and the K*erf(v) term with the wrong sign.
func TestErrorFunctionHighPrecisionRecheckRz05c(t *testing.T) {
	integrand := "x^2*erfc(d*(a+b*log(c*x^n)))"
	ratio := "(x^2*x)/exp(3/n*log(c*x^n))"
	first := "erfc(d*(a+b*log(c*x^n)))*exp(3*a/(n*b)+3/n*log(c*x^n))*exp(-3*a/(b*n))"
	second := "exp(9/(4*n^2*d^2*b^2))*exp(-3*a/(b*n))*erf(((2*n*b*a+2*log(c*x^n)*n*b^2)*d^2-3)/(2*n*b*d))"
	answer := ratio + "*(" + first + "+" + second + ")/3"
	if ver := verifyHypergeometricAnswerByComplexAD(integrand, answer, "x"); !ver.Certifies() {
		t.Fatalf("correct answer not certified: %s", ver.Details)
	}
	for name, wrong := range map[string]string{
		"scaled 11/10":     "11/10*" + answer,
		"wrong sign of K":  ratio + "*(" + first + "-" + second + ")/3",
		"wrong exponent 3": ratio + "*(" + first + "+" + strings.Replace(second, "9/(4", "4/(4", 1) + ")/3",
	} {
		if ver := verifyHypergeometricAnswerByComplexAD(integrand, wrong, "x"); ver.Certifies() {
			t.Errorf("%s: certified %s", name, wrong)
		}
	}
}

// The chart reads only x^M times error functions of an affine function of ONE log(C*x^k).
func TestErrorFunctionLogPowerChartDeclinesRz05c(t *testing.T) {
	for _, expr := range []string{
		"erf(b*x)", "erf(log(x))*log(1+x)", "erf(a+b*log(x)^2)", "sin(x)*erf(log(x))", "erf(log(x))*erf(log(2+x))",
	} {
		if out, ok := errorFunctionLogPowerChartFallbackOutcome(expr, "x", nil, nil, nil); ok {
			t.Errorf("%s: chart answered %s", expr, out.Formatted)
		}
	}
}
