package polynomial

import (
	"math/cmplx"
	"strings"
	"testing"

	"ferratica/parser"
)

// lpCases are integrands of the class: single and two-letter symbols, numeric and symbolic residues,
// simple and double poles, weights 1 to 3 (ladders to Li_4).
var lpCases = []struct {
	expr   string
	params []string
}{
	{"log(a+b*x)/(c+d*x)", []string{"a", "b", "c", "d"}},
	{"(a+b*log(c*(d+e*x)^n))/(f+g*x)", []string{"a", "b", "c", "d", "e", "f", "g", "n"}},
	{"(a+b*log(c*(d+e*x)^n))^2/(f+g*x)", []string{"a", "b", "c", "d", "e", "f", "g", "n"}},
	{"(a+b*log(c*(d+e*x)^n))^2/(f+g*x)^2", []string{"a", "b", "c", "d", "e", "f", "g", "n"}},
	{"log(x)^3/(x-2)", nil},
	{"log(x)^2/(x-1)", nil},
	{"log(x+3)^2/(x-1)", nil},
	{"log(x+3)^2/x^2", nil},
	{"log(1-x^2)/(2-x^2)", nil},
	{"log(1+b/x)/x", []string{"b"}},
	{"x^2*log(1+x+x^2)/(2+3*x+x^2)", nil},
	{"log(x)*log(x+1)/x", nil},
	{"(A+B*log(e*(a+b*x)/(c+d*x)))/(c*i+d*i*x)", []string{"A", "B", "a", "b", "c", "d", "e", "i"}},
	{"log((x+1)/(x+2))^2/(x-3)", nil},
	{"(a+b*log(c*x^n))/(d+e*x+f*x^2)", []string{"a", "b", "c", "d", "e", "f", "n"}},
	{"log(c*(d+e*x^n)^p)/x", []string{"c", "d", "e", "n", "p"}},
	{"log(c*(d+e*x^n)^p)^2/x", []string{"c", "d", "e", "n", "p"}},
	{"(f+g*x^(2*n))*log(c*(d+e*x^n)^p)/x", []string{"c", "d", "e", "f", "g", "n", "p"}},
	{"(f+g/x^n)^2*log(c*(d+e*x^n)^p)/x", []string{"c", "d", "e", "f", "g", "n", "p"}},
	{"log(1+x^3)/x", nil},
	{"log(c*(d+e*sqrt(x))^n)/x", []string{"c", "d", "e", "n"}},
	{"(a+b*log(c*(d+e*x^(1/3))^n))^2/x", []string{"a", "b", "c", "d", "e", "n"}},
	// Cubic and quartic binomial denominators (roots r*zeta^j), squares of quadratics (double poles),
	// and products of a linear factor with a double pole (roots met earlier).
	{"log(c+d*x)/(a+b*x^3)", []string{"a", "b", "c", "d"}},
	{"x^2*log(c+d*x)/(a+b*x^3)", []string{"a", "b", "c", "d"}},
	{"log(c+d*x)/(x^2*(a+b*x^3))", []string{"a", "b", "c", "d"}},
	{"log(c+d*x)/(a+b*x^4)", []string{"a", "b", "c", "d"}},
	{"log(c+d*x)/(x^3*(a+b*x^4))", []string{"a", "b", "c", "d"}},
	{"(a+b*log(c*(d+e*x)^n))/(f+g*x^2)^2", []string{"a", "b", "c", "d", "e", "f", "g", "n"}},
	{"x^3*(a+b*log(c*(d+e*x)^n))^2/(f+g*x^2)^2", []string{"a", "b", "c", "d", "e", "f", "g", "n"}},
	{"(a+b*log(c*(d+e*x)^n))/(x*(f+g*x^2)^2)", []string{"a", "b", "c", "d", "e", "f", "g", "n"}},
	{"(a+b*log(c*(d+e*x)^n))/((f+g*x)*(h+i*x)^2)", []string{"a", "b", "c", "d", "e", "f", "g", "h", "i", "n"}},
	// Not in the RUBI corpus.
	{"log(x+3)/(x^3+8)", nil},
	{"log(2*x+1)/(x^4+1)", nil},
	{"log(x)/(x^2+1)^2", nil},
	{"log(x+2)^2/(x^3+1)", nil},
}

func lpRun(t *testing.T, expr string, params []string) (string, bool) {
	t.Helper()
	parsed, errs := parser.Parse(expr)
	if len(errs) > 0 {
		t.Fatalf("parse %q: %v", expr, errs)
	}
	return integrateLogPolylogRun(parsed, "x", params)
}

func TestLogPolylogCertified(t *testing.T) {
	for _, c := range lpCases {
		answer, ok := lpRun(t, c.expr, c.params)
		if !ok {
			t.Errorf("%s: declined", c.expr)
			continue
		}
		if ver := verifyHypergeometricAnswerByComplexAD(c.expr, answer, "x"); !ver.Certifies() {
			t.Errorf("%s: not certified: %s (%s)", c.expr, answer, ver.Details)
		}
	}
}

func TestLogPolylogTamperRefuted(t *testing.T) {
	for _, c := range lpCases[:6] {
		answer, ok := lpRun(t, c.expr, c.params)
		if !ok {
			continue
		}
		tampered := "(11/10)*(" + answer + ")"
		if ver := verifyHypergeometricAnswerByComplexAD(c.expr, tampered, "x"); ver.Certifies() {
			t.Errorf("%s: tampered answer certified", c.expr)
		}
	}
}

func TestLogPolylogDeclines(t *testing.T) {
	for _, expr := range []string{
		"log(x)*log(x+1)*log(x+2)/(x-5)", // three different symbols over a third pole
		"log(x)^2*log(x+1)/(x-5)",        // weight three over a third pole (weight two is polarized, batch 26)
		"log(sin(x))/x",                  // not a rational argument
		"sqrt(x)*log(x)/(x+1)",           // radical
		"log(log(x))/x",                  // nested log
		"log(1-x^2)^2/(x-3)",             // multi-letter power over a pole
	} {
		if answer, ok := lpRun(t, expr, nil); ok {
			t.Errorf("%s: expected decline, got %s", expr, answer)
		}
	}
}

func TestLogPolylogEndToEnd(t *testing.T) {
	out, err := IntegrateStringWithParams("(a+b*log(c*(d+e*x)^n))/(f+g*x)", "x", []string{"a", "b", "c", "d", "e", "f", "g", "n"})
	if err != nil || !strings.Contains(out, "polylog(2") {
		t.Fatalf("got %q, %v", out, err)
	}
}

// The ladder identity of the file comment against a series, independent of the engine:
// d/dx F_s = u^p/(x-alpha-s) for u = n*log(x-alpha).
func TestLogPolylogLadderIdentity(t *testing.T) {
	n, alpha, s := complex(1.5, 0), complex(0.3, 0), complex(2.0, 0)
	for p := 1; p <= 4; p++ {
		F := func(x complex128) complex128 {
			tt := x - alpha
			u := n * lpLog(tt)
			sum := cpow(u, p) * lpLog(1-tt/s)
			coef := complex(1, 0)
			for k := 1; k <= p; k++ {
				coef *= complex(float64(p-k+1), 0)
				li, ok := cmplxPolyLog(k+1, tt/s)
				if !ok {
					t.Fatalf("polylog %d", k+1)
				}
				term := coef * cpow(n, k) * cpow(u, p-k) * li
				if k%2 == 0 {
					term = -term
				}
				sum += term
			}
			return sum
		}
		x := complex(-0.4, 0.2)
		h := complex(1e-5, 0)
		got := (F(x+h) - F(x-h)) / (2 * h)
		want := cpow(n*lpLog(x-alpha), p) / (x - alpha - s)
		if d := got - want; real(d)*real(d)+imag(d)*imag(d) > 1e-12 {
			t.Errorf("p=%d: got %v want %v", p, got, want)
		}
	}
}

func cpow(z complex128, k int) complex128 {
	out := complex(1, 0)
	for i := 0; i < k; i++ {
		out *= z
	}
	return out
}

func lpLog(z complex128) complex128 { return cmplx.Log(z) }

// The change-of-variable cases: tampering refuted, and an integrand just outside the class declined.
func TestLogPolylogChangeOfVariable(t *testing.T) {
	params := []string{"c", "d", "e", "n", "p"}
	for _, expr := range []string{"log(c*(d+e*x^n)^p)/x", "log(c*(d+e*sqrt(x))^n)/x", "(f+g/x^n)^2*log(c*(d+e*x^n)^p)/x"} {
		ps := append([]string{"f", "g"}, params...)
		answer, ok := lpRun(t, expr, ps)
		if !ok {
			t.Errorf("%s: declined", expr)
			continue
		}
		if ver := verifyHypergeometricAnswerByComplexAD(expr, answer, "x"); !ver.Certifies() {
			t.Errorf("%s: not certified (%s)", expr, ver.Details)
		}
		if ver := verifyHypergeometricAnswerByComplexAD(expr, "(11/10)*("+answer+")", "x"); ver.Certifies() {
			t.Errorf("%s: tampered answer certified", expr)
		}
	}
	for _, expr := range []string{
		"log(c*(d+e*x^n)^p)/sqrt(x)",            // x^(1/2) and x^n: no common power
		"log(c*(d+e*x^n)^p)*log(1+x)/x",         // a second symbol that is not a power of x^n
		"log(c*(d+e*x^n)^p)^2*log(1+x^n)/(x+1)", // a third pole
	} {
		if answer, ok := lpRun(t, expr, params); ok {
			t.Errorf("%s: expected decline, got %s", expr, answer)
		}
	}
}

// Tampered answers of the new denominators are refuted, and just-outside integrands are declined.
func TestLogPolylogBinomialDenominators(t *testing.T) {
	for _, c := range lpCases[22:] {
		answer, ok := lpRun(t, c.expr, c.params)
		if !ok {
			t.Errorf("%s: declined", c.expr)
			continue
		}
		if ver := verifyHypergeometricAnswerByComplexAD(c.expr, "(11/10)*("+answer+")", "x"); ver.Certifies() {
			t.Errorf("%s: tampered answer certified", c.expr)
		}
	}
	for _, expr := range []string{
		"log(c+d*x)/(a+b*x+c*x^3)",        // a cubic that is not a binomial: roots not explicit
		"log(c+d*x)^2*log(a+x)/(a+b*x^3)", // weight three over a third pole (weight two is polarized, batch 26)
		"log(x)/(x^5+1)",                  // quintic binomial
	} {
		if answer, ok := lpRun(t, expr, []string{"a", "b", "c", "d"}); ok {
			t.Errorf("%s: expected decline, got %s", expr, answer)
		}
	}
}

// Regression: the cosmetic log(A + 1) -> log(1 + A) pass also matched the tail of polylog( and turned
// polylog(2, x*e + 1) into polylog(1 + 2, x*e), i.e. polylog(3, x*e): a wrong answer.
func TestLogPolylogDisplayKeepsPolylogArgument(t *testing.T) {
	in := "polylog(2, x*e + 1)*n*b + log(x*e + 1)"
	got := canonicalizeLogAddOne(in)
	if got != "polylog(2, x*e + 1)*n*b + log(1 + x*e)" {
		t.Errorf("got %q", got)
	}
	out, err := IntegrateStringWithParams("(a+b*log(c*x^n))*log(1+e*x)", "x", []string{"a", "b", "c", "e", "n"})
	if err != nil || !strings.Contains(out, "polylog(2, x*e + 1)") || strings.Contains(out, "polylog(3") {
		t.Fatalf("got %q, %v", out, err)
	}
	if ver := verifyHypergeometricAnswerByComplexAD("(a+b*log(c*x^n))*log(1+e*x)", out, "x"); !ver.Certifies() {
		t.Errorf("printed answer not certified: %s", ver.Details)
	}
}

// Real-axis behaviour (RUBI batch 22): the derivative of the answer agrees with the integrand ON the real
// axis, with the evaluator's cut conventions, at points on both sides of every real letter, and a
// tampered answer is refuted there. (The value of the answer jumps across the roots of a two-letter symbol,
// where the integrand is integrable: lpAnswerJumps reports it, the project standard is the derivative.)
func TestLogPolylogRealAxis(t *testing.T) {
	cases := []struct {
		expr string
		xs   []float64
	}{
		{"log(-1+x+x^2)^2/x^3", []float64{-3, -1.9, -1.619, -1.617, -1, -0.3, -0.001, 0.001, 0.3, 0.55, 0.617, 0.619, 0.7, 1.5, 4}},
		{"log(x^2-3*x+1)/x^2", []float64{-2, -0.001, 0.001, 0.2, 0.381, 0.383, 1.5, 2.617, 2.619, 5}},
		{"log(1-x^2)^2/x^3", []float64{-3, -1.001, -0.999, -0.5, 0.5, 0.999, 1.001, 3}},
		{"log(2-x-x^2)/(x-3)", []float64{-4, -2.001, -1.999, 0, 0.999, 1.001, 2.9, 3.1, 6}},
	}
	for _, c := range cases {
		answer, ok := lpRun(t, c.expr, nil)
		if !ok {
			t.Errorf("%s: declined", c.expr)
			continue
		}
		if okR, why := lpRealAxisAccept(c.expr, answer, "x"); !okR {
			t.Errorf("%s: real-axis acceptance failed: %s", c.expr, why)
		}
		tampered := "(11/10)*(" + answer + ")"
		if okR, _ := lpRealAxisAccept(c.expr, tampered, "x"); okR {
			t.Errorf("%s: tampered answer accepted on the real axis", c.expr)
		}
		for _, x := range c.xs {
			v, err := verifyByComplexADAtRealAxis(answer, c.expr, "x", map[string]complex128{}, []complex128{complex(x, 0)})
			if err != nil || v.checked != 1 || v.worst > 1e-8 {
				t.Errorf("%s at x=%v: residual %.3g checked=%d err=%v", c.expr, x, v.worst, v.checked, err)
			}
		}
	}
}
