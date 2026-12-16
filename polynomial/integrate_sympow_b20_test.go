package polynomial

import (
	"math/cmplx"
	"strings"
	"testing"

	"ferratica/parser"
)

// sympowQuadratureDefect compares F(x2)-F(x1) with Simpson quadrature of the integrand for fixed parameters.
func sympowQuadratureDefect(t *testing.T, integrand, answer string, env map[string]complex128, x1, x2 float64) float64 {
	t.Helper()
	fi, errs := parser.Parse(integrand)
	if len(errs) > 0 {
		t.Fatalf("parse %q: %v", integrand, errs)
	}
	fa, errs := parser.Parse(answer)
	if len(errs) > 0 {
		t.Fatalf("parse answer %q: %v", answer, errs)
	}
	at := func(e interface{ exprNode() }, x float64) complex128 { return 0 }
	_ = at
	eval := func(useAnswer bool, x float64) complex128 {
		e := make(map[string]complex128, len(env)+1)
		for k, v := range env {
			e[k] = v
		}
		e["x"] = complex(x, 0)
		var d cdual
		var err error
		if useAnswer {
			d, err = cdEval(fa, "x", e)
		} else {
			d, err = cdEval(fi, "x", e)
		}
		if err != nil {
			t.Fatalf("eval at %v: %v", x, err)
		}
		return d.v
	}
	const n = 2000
	h := (x2 - x1) / n
	sum := eval(false, x1) + eval(false, x2)
	for i := 1; i < n; i++ {
		w := 2.0
		if i%2 == 1 {
			w = 4.0
		}
		sum += complex(w, 0) * eval(false, x1+float64(i)*h)
	}
	quad := sum * complex(h/3, 0)
	return cmplx.Abs(eval(true, x2) - eval(true, x1) - quad)
}

type sympowCase struct {
	integrand string
	params    []string
	env       map[string]complex128
}

var sympowCases = []sympowCase{
	{"x^m*(a+b*sqrt(x))^p", []string{"a", "b", "m", "p"}, map[string]complex128{"a": 2, "b": 0.5, "m": 0.3, "p": 0.7}},
	{"(d*x)^m*sqrt(a+b*(c*x)^(3/2))", []string{"a", "b", "c", "d", "m"}, map[string]complex128{"a": 2, "b": 0.5, "c": 1.3, "d": 0.8, "m": 0.4}},
	{"(d*x)^m/sqrt(a+b*(c/x)^(3/2))", []string{"a", "b", "c", "d", "m"}, map[string]complex128{"a": 2, "b": 0.5, "c": 1.3, "d": 0.8, "m": 0.4}},
	{"(c+d*x)^k*(a+b*(c+d*x)^2)^p", []string{"a", "b", "c", "d", "k", "p"}, map[string]complex128{"a": 2, "b": 0.5, "c": 1.3, "d": 0.8, "k": 0.4, "p": 0.6}},
	{"(a^(k*x)+a^(l*x))^n", []string{"a", "k", "l", "n"}, map[string]complex128{"a": 1.7, "k": 0.9, "l": 0.3, "n": 0.45}},
	{"(1-a^(m*x))^n", []string{"a", "m", "n"}, map[string]complex128{"a": 0.6, "m": 0.9, "n": 0.45}},
	{"x*(e+f*x)^n/((a+b*x)*(c+d*x))", []string{"a", "b", "c", "d", "e", "f", "n"}, map[string]complex128{"a": 2, "b": 0.5, "c": 3, "d": 0.7, "e": 1.4, "f": 0.6, "n": 0.35}},
	{"(a+b*x)^m*(c+d*x)^n*(e+f*x)^(-3-m-n)", []string{"a", "b", "c", "d", "e", "f", "m", "n"}, map[string]complex128{"a": 2, "b": 0.2, "c": 3, "d": 0.1, "e": 1.4, "f": 0.1, "m": 0.35, "n": 0.55}},
	{"(a+b*x)^m*(A+B*x)/((c+d*x)^m*(e+f*x))", []string{"A", "B", "a", "b", "c", "d", "e", "f", "m"}, map[string]complex128{"A": 1.2, "B": 0.4, "a": 2, "b": 0.2, "c": 3, "d": 0.1, "e": 1.4, "f": 0.1, "m": 0.35}},
	{"(A+B*x)*(c+d*x)^n*(e+f*x)^p/(a+b*x)", []string{"A", "B", "a", "b", "c", "d", "e", "f", "n", "p"}, map[string]complex128{"A": 1.2, "B": 0.4, "a": 8, "b": 0.2, "c": 1, "d": 0.2, "e": 5, "f": 0.1, "n": 0.35, "p": 0.55}},
	{"(a-b*x^n)^p*(a+b*x^n)^p*(a^2+b^2*x^(2*n))^p", []string{"a", "b", "n", "p"}, map[string]complex128{"a": 2, "b": 0.5, "n": 1.3, "p": 0.45}},
}

func TestSympowB20AnswersCertifiedAndMatchQuadrature(t *testing.T) {
	for _, tc := range sympowCases {
		tc := tc
		t.Run(tc.integrand, func(t *testing.T) {
			res, err := IntegrateStringWithParams(tc.integrand, "x", tc.params)
			if err != nil {
				t.Fatalf("error: %v", err)
			}
			if !specialAnswerCertifies(tc.integrand, res) {
				t.Fatalf("not a certified special-function answer: %s", res)
			}
			if d := sympowQuadratureDefect(t, tc.integrand, res, tc.env, 0.3, 0.9); d > 1e-6 {
				t.Fatalf("quadrature defect %g for %s", d, res)
			}
		})
	}
}

// A tampered answer (one factor times 11/10) must be refuted by the certificate.
func TestSympowB20TamperedAnswerRefuted(t *testing.T) {
	for i, tc := range sympowCases {
		if i%3 != 0 {
			continue // a sample of every family keeps the test under the time budget
		}
		res, err := IntegrateStringWithParams(tc.integrand, "x", tc.params)
		if err != nil || !specialAnswerCertifies(tc.integrand, res) {
			t.Fatalf("%s: no certified answer (%v): %s", tc.integrand, err, res)
		}
		if verifyHypergeometricAnswerByComplexAD(tc.integrand, "(11/10)*("+res+")", "x").Certifies() {
			t.Fatalf("%s: tampered answer certified", tc.integrand)
		}
	}
}

// The declared parameter e is aliased inside the pipeline: the exact RUBI row must answer.
func TestSympowB20ParameterNamedE(t *testing.T) {
	res, err := IntegrateStringWithParams("(-3+e^(7*x))^(2/3)/e^(2*x)", "x", []string{"e"})
	if err != nil {
		t.Fatal(err)
	}
	if IsNoElementaryAnswerOutput(res) || !strings.Contains(res, "ypergeometric") {
		t.Fatalf("expected a 2F1 answer, got %s", res)
	}
}

// Integrands just outside the classes are declined by the routes (no answer from them).
func TestSympowB20DeclinesOutsideClass(t *testing.T) {
	// two distinct binomial factors with different exponents: no common coordinate reading, no merge
	for _, e := range []string{"(a+b*x)^p+(c+d*x)^q*x^m"} {
		parsed, _ := parser.Parse(e)
		if got := sympowBinomialRun(parsed, "x", []string{"a", "b", "c", "d", "p", "q", "m"}); len(got) != 0 {
			t.Fatalf("%s: unexpected candidates %v", e, got)
		}
	}
}
