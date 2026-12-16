package polynomial

import (
	"testing"

	"ferratica/parser"
)

// RUBI batch 22 round 2, family F: the sine chart with a polynomial weight beside a binomial in sin(u), and
// with sin(u)^n beside a+b*sin(u); and the 256-bit rechecks of Hypergeometric2F1 / AppellF1 answers.

var chartRound2Rows = []string{
	"cos(e+f*x)^5*(a+b*sin(e+f*x)^4)^p",
	"cos(e+f*x)^3*(a+b*sin(e+f*x)^n)^p",
	"cos(e+f*x)^5*(a+b*sin(e+f*x)^n)^p",
	"cot(c+d*x)*(a+b*sin(c+d*x)^n)^p",
	"cot(c+d*x)^3*(a+b*sin(c+d*x)^4)^p",
	"cos(c+d*x)^5*sin(c+d*x)^n/(a+b*sin(c+d*x))",
	"cos(c+d*x)^5*sin(c+d*x)^n/(a+b*sin(c+d*x))^2",
	// outside the corpus
	"cos(c+d*x)^7*sin(c+d*x)^n/(a+b*sin(c+d*x))^3",
	"cos(e+f*x)^7*(a+b*sin(e+f*x)^6)^p",
	"cos(c+d*x)^3*sin(c+d*x)^(2/5)/(a+b*sin(c+d*x))",
}

func chartRound2Answer(t *testing.T, in string) string {
	t.Helper()
	parsed, errs := parser.Parse(in)
	if len(errs) > 0 {
		t.Fatalf("%s: %v", in, errs)
	}
	ans, ok := trigLinearChartPrimitive(parsed, "x", nil, false)
	if !ok {
		t.Fatalf("%s: the chart declined", in)
	}
	return ans
}

func TestTrigChartRound2Certified(t *testing.T) {
	for _, in := range chartRound2Rows {
		ans := chartRound2Answer(t, in)
		if ver := verifyHypergeometricAnswerByComplexAD(in, ans, "x"); !ver.Certifies() {
			t.Errorf("%s: not certified: %s (%s)", in, ans, ver.Details)
		}
		if ver := verifyHypergeometricAnswerByComplexAD(in, "(11/10)*("+ans+")", "x"); ver.Certifies() {
			t.Errorf("%s: tampered answer certified", in)
		}
	}
}

// The derivative of the answer equals the integrand on the real line (sin(u) in [-1,1], both signs of
// cos(u) and of the parameters), where the unit carries the locally constant factor.
func TestTrigChartRound2RealAxis(t *testing.T) {
	sets := []map[string]complex128{
		{"a": 1.7, "b": 0.6, "c": 0.4, "d": 1.3, "e": 0.3, "f": 1.1, "n": 2.5, "p": 1.4},
		{"a": -1.7, "b": 0.6, "c": -0.4, "d": -1.3, "e": 0.9, "f": -1.1, "n": 3.0, "p": -0.7},
		{"a": 2.4, "b": -0.9, "c": 1.4, "d": 0.7, "e": -0.3, "f": 0.9, "n": 1.5, "p": 2.0},
	}
	xs := []float64{0.15, 0.6, 1.2, 2.0, 2.9, 3.6, -0.4, -1.3, -2.2}
	for _, in := range chartRound2Rows {
		ans := chartRound2Answer(t, in)
		evaluated := 0
		for _, set := range sets {
			for _, x := range xs {
				v, err := verifyByComplexADAtRealAxis(ans, in, "x", set, []complex128{complex(x, 0)})
				if err != nil || v.checked == 0 {
					continue
				}
				evaluated++
				if v.worst > 1e-6 {
					// Next to sin(u) = +-1 the weight cos(u)^k is tiny and the float64 derivative of the
					// answer cancels (conditioning, not an error): decide at 256 bits, as the certificate does.
					aa, ia := mustParseOrNil(ans), mustParseOrNil(in)
					high := verifyComplexADAtHighPrecision(aa, ia, "x", set, []complex128{complex(x, 0)})
					if high.checked == 0 || high.worst > 1e-8 {
						t.Errorf("%s at x=%v, set %v: float64 worst %.3g, 256-bit worst %.3g (checked %d)", in, x, set, v.worst, high.worst, high.checked)
					}
				}
			}
		}
		if evaluated < 6 {
			t.Errorf("%s: only %d real-axis samples evaluable", in, evaluated)
		}
	}
}

// Negative integer powers of 1 +- U beside U^n and a+b*U (sec^5) are expanded in partial fractions since RUBI
// batch 24 (integrate_trig_chart_monomial_terms.go): each term has three linear forms, an Appell F1, and the
// sum certifies. Two distinct linear forms beside U^n stay declined by the chart.
func TestTrigChartRound2DeclinesOutside(t *testing.T) {
	in := "sec(c+d*x)^5*sin(c+d*x)^n/(a+b*sin(c+d*x))"
	parsed, _ := parser.Parse(in)
	ans, ok := trigLinearChartPrimitive(parsed, "x", nil, false)
	if !ok {
		t.Errorf("%s: the chart declined the partial-fraction class", in)
	} else if ver := verifyHypergeometricAnswerByComplexAD(in, ans, "x"); !ver.Certifies() {
		t.Errorf("%s: answer not certified: %s (%s)", in, ans, ver.Details)
	}
	for _, in := range []string{
		"cos(c+d*x)^5*sin(c+d*x)^n/((a+b*sin(c+d*x))*(g+h*sin(c+d*x)))",
	} {
		parsed, _ := parser.Parse(in)
		if ans, ok := trigLinearChartPrimitive(parsed, "x", nil, false); ok {
			t.Errorf("%s: the chart answered: %s", in, ans)
		}
	}
}

// Through the whole pipeline the post-failure route ships a certified special-function answer.
func TestTrigChartRound2EndToEnd(t *testing.T) {
	for _, in := range []string{
		"cot(c+d*x)*(a+b*sin(c+d*x)^n)^p",
		"cos(c+d*x)^5*sin(c+d*x)^n/(a+b*sin(c+d*x))",
	} {
		got, err := IntegrateStringWithParams(in, "x", []string{"a", "b", "c", "d", "n", "p"})
		if err != nil {
			t.Fatalf("%s: %v", in, err)
		}
		if !specialAnswerCertifies(in, got) {
			t.Errorf("%s: no certified special-function answer: %s", in, got)
		}
	}
}

// The 256-bit recheck resolves answers whose float64 sweep is inconclusive because the derivative of the
// answer cancels against a small integrand (z = (1+sin)/2 close to 1), and still refutes a tampered copy.
func TestHypergeometricHighPrecisionRecheck(t *testing.T) {
	for _, in := range []string{
		"(e*cos(c+d*x))^(4-2*m)*(a+a*sin(c+d*x))^m",
		"cot(e+f*x)^5*(a+a*sin(e+f*x))^m",
		"cos(c+d*x)^7*sin(c+d*x)^n/(a+a*sin(c+d*x))^5",
	} {
		parsed, _ := parser.Parse(in)
		ans, ok := trigLinearChartPrimitive(parsed, "x", nil, false)
		if !ok {
			t.Fatalf("%s: the chart declined", in)
		}
		if ver := verifyHypergeometricAnswerByComplexAD(in, ans, "x"); !ver.Certifies() {
			t.Errorf("%s: not certified: %s", in, ver.Details)
		}
		if ver := verifyHypergeometricAnswerByComplexAD(in, "(11/10)*("+ans+")", "x"); ver.Certifies() {
			t.Errorf("%s: tampered answer certified", in)
		}
	}
}
