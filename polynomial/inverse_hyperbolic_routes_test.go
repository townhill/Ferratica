package polynomial

// Tests of the RUBI batch 26 family C routes:
//
//	inverse_hyperbolic_exp_polylog.go        P(x)*atanh/acoth(rational in exp)        -> polylog ladder
//	inverse_hyperbolic_log_polylog.go        R(x)*poly(atanh/acoth(rational))         -> Li_2, Li_3, ...
//	inverse_composition_affine_power.go      (e+f*x)^m*atanh(tanh(a+b*x))^n            -> 2F1
//	inverse_hyperbolic_algebraic_by_parts.go x^r*atanh(algebraic)                      -> nested requests

import (
	"math"
	"math/cmplx"
	"os"
	"reflect"
	"runtime"
	"strings"
	"testing"

	"ferratica/ast"
	"ferratica/parser"
)

// ihDual evaluates src and its x-derivative (forward-mode AD) at a point.
func ihDual(t *testing.T, src string, point complex128, env map[string]complex128) cdual {
	t.Helper()
	parsed, errs := parser.Parse(src)
	if len(errs) > 0 {
		t.Fatalf("parse %q: %v", src, errs)
	}
	full := map[string]complex128{"x": point}
	for k, v := range env {
		full[k] = v
	}
	out, err := cdEval(parsed, "x", full)
	if err != nil {
		t.Fatalf("eval %q at %v: %v", src, point, err)
	}
	return out
}

func ihClose(a, b complex128, tol float64) bool {
	return cmplx.Abs(a-b) <= tol*(1+cmplx.Abs(b))
}

// TestInverseHyperbolicDerivativeIdentity: D atanh(g) = D acoth(g) = D g/(1-g^2) (NIST 4.38.11, 4.38.14),
// checked by a central difference of the VALUES (independent of the AD derivative rules), for the
// arguments the routes read, at complex points.
func TestInverseHyperbolicDerivativeIdentity(t *testing.T) {
	env := map[string]complex128{"a": 0.3, "b": 1.1, "c": 0.4, "d": 0.7}
	args := []string{"c+d*tanh(a+b*x)", "c+d*cot(a+b*x)", "1-i*d+d*tan(a+b*x)", "exp(a+b*x)", "cosh(x)", "a+b*x", "(a+b*x)/(c+d*x)", "x*sqrt(c)/sqrt(d+c*x^2)"}
	const h = 1e-5
	for _, g := range args {
		for _, name := range []string{"atanh", "acoth"} {
			for _, x := range []complex128{complex(0.37, 0.21), complex(-0.8, 0.45), complex(1.9, -0.6)} {
				u := name + "(" + g + ")"
				fd := (ihDual(t, u, x+h, env).v - ihDual(t, u, x-h, env).v) / (2 * h)
				gd := (ihDual(t, g, x+h, env).v - ihDual(t, g, x-h, env).v) / (2 * h)
				gv := ihDual(t, g, x, env).v
				want := gd / (1 - gv*gv)
				if !ihClose(fd, want, 1e-6) {
					t.Fatalf("D %s at %v: difference quotient %v, D g/(1-g^2) = %v", u, x, fd, want)
				}
			}
		}
	}
}

// TestInverseHyperbolicTangentsToExp: tan, cot, tanh, coth as rational functions of exp(2*i*u), exp(2*u)
// (NIST 4.14.4, 4.14.7, 4.28.4, 4.28.7) agree in value with the calls.
func TestInverseHyperbolicTangentsToExp(t *testing.T) {
	env := map[string]complex128{"a": 0.3, "b": 1.1}
	for _, src := range []string{"tan(a+b*x)", "cot(a+b*x)", "tanh(a+b*x)", "coth(a+b*x)", "x*(2+3*tan(a+b*x))/(1-cot(a+b*x))"} {
		parsed, _ := parser.Parse(src)
		rewritten := strings.TrimSpace(formatExpr(ihepTangentsToExp(parsed)))
		if strings.Contains(rewritten, "tan") || strings.Contains(rewritten, "cot") {
			t.Fatalf("%s: not rewritten: %s", src, rewritten)
		}
		for _, x := range []complex128{complex(0.37, 0.21), complex(-1.3, 0.5), complex(2.2, -0.4)} {
			if got, want := ihDual(t, rewritten, x, env).v, ihDual(t, src, x, env).v; !ihClose(got, want, 1e-11) {
				t.Fatalf("%s at %v: %v, rewritten %v", src, x, want, got)
			}
		}
	}
	if p, _ := parser.Parse("x*tanh(x)*cosh(x)"); ihepTangentsOnly(p, "x") {
		t.Fatal("cosh must keep the reading in E")
	}
}

// TestInverseCompositionIdentities: (1) w = G(F(a+b*x)) has the constant derivative of the table;
// (2) d/dw [w^(n+1)/(n+1)*F(-m, n+1; n+2; -w/k)] = w^n*(1+w/k)^m (NIST 15.5.4, 15.4.6), by a central
// difference of the values.
func TestInverseCompositionIdentities(t *testing.T) {
	env := map[string]complex128{"a": 0.3, "b": 1.1}
	for outer, inners := range icapSign {
		for inner, sign := range inners {
			w := outer + "(" + inner + "(a+b*x))"
			for _, x := range []complex128{complex(0.37, 0.21), complex(-1.3, 0.5)} {
				if d := ihDual(t, w, x, env).d; !ihClose(d, complex(float64(sign)*1.1, 0), 1e-10) {
					t.Fatalf("D %s at %v = %v, want %v", w, x, d, float64(sign)*1.1)
				}
			}
		}
	}
	penv := map[string]complex128{"m": 0.7, "n": 1.3, "k": 2.1}
	prim := "x^(n+1)/(n+1)*Hypergeometric2F1(-m,n+1,n+2,-x/k)"
	const h = 1e-5
	for _, x := range []complex128{complex(0.4, 0.2), complex(1.3, -0.5), complex(0.9, 0.8)} {
		fd := (ihDual(t, prim, x+h, penv).v - ihDual(t, prim, x-h, penv).v) / (2 * h)
		want := ihDual(t, "x^n*(1+x/k)^m", x, penv).v
		if !ihClose(fd, want, 1e-6) {
			t.Fatalf("2F1 primitive at %v: %v, want %v", x, fd, want)
		}
	}
}

type ihCase struct {
	integrand string
	env       map[string]complex128
	lo, hi    float64
	want      string // a function the answer must carry
}

var ihCases = []ihCase{
	// RUBI 7.3.5 / 7.4.1 shapes: exponential arguments
	{"x^2*atanh(c+d*tanh(a+b*x))", map[string]complex128{"a": 0.3, "b": 1.1, "c": 0.2, "d": 0.3}, 0.1, 1.2, "polylog"},
	{"x*atanh(1+d+d*tanh(a+b*x))", map[string]complex128{"a": 0.3, "b": 1.1, "d": -0.4}, 0.1, 1.2, "polylog"},
	{"(e+f*x)^2*acoth(tan(a+b*x))", map[string]complex128{"a": 0.2, "b": 0.5, "e": 0.7, "f": 0.9}, 0.1, 0.9, "polylog"},
	{"x*acoth(c+d*cot(a+b*x))", map[string]complex128{"a": 0.3, "b": 0.7, "c": 2.5, "d": 0.4}, 0.2, 1.3, "polylog"},
	{"x^2*acoth(e^(a+b*x))", map[string]complex128{"a": 0.3, "b": 1.1}, 0.2, 1.3, "polylog"},
	{"x*atanh(a+b*f^(c+d*x))", map[string]complex128{"a": 0.1, "b": 0.2, "c": 0.3, "d": 0.5, "f": 1.7}, 0.1, 1.2, "polylog"},
	{"x*acoth(cosh(x))", map[string]complex128{}, 0.3, 1.6, "polylog"},
	// variations outside the corpus
	{"(2+3*x)*atanh(2*coth(1+x))", map[string]complex128{}, 0.2, 1.4, "polylog"},
	{"x^3*acoth(3+exp(2*x))", map[string]complex128{}, 0.1, 1.1, "polylog"},
	{"x*(a+b*atanh(c*tanh(x)))", map[string]complex128{"a": 0.6, "b": 1.4, "c": 0.5}, 0.1, 1.3, "polylog"},
	// rational arguments
	{"acoth(a*x)^2/x", map[string]complex128{"a": 1.3}, 1.1, 2.4, "polylog(3"},
	{"acoth(a*x)^3/x^2", map[string]complex128{"a": 1.3}, 1.1, 2.4, "polylog(3"},
	{"acoth(c*x)^2/(d+e*x)", map[string]complex128{"c": 1.3, "d": 0.7, "e": 0.9}, 1.1, 2.4, "polylog(3"},
	{"acoth(a+b*x)/(c+d*x^2)", map[string]complex128{"a": 0.4, "b": 1.2, "c": 0.8, "d": 0.6}, 0.9, 2.2, "polylog(2"},
	{"(a+b*acoth(c+d*x))^2/(e+f*x)", map[string]complex128{"a": 0.4, "b": 1.2, "c": 0.8, "d": 0.6, "e": 0.3, "f": 0.9}, 0.9, 2.2, "polylog(3"},
	{"atanh(a*x)^2/x", map[string]complex128{"a": 0.4}, 0.2, 1.5, "polylog(3"},
	{"atanh(x)^3/(2+x)", map[string]complex128{}, -0.6, 0.7, "polylog(4"},
	{"acoth(a+b*x^2)/(c+d*x)", map[string]complex128{"a": 0.4, "b": 1.2, "c": 0.8, "d": 0.6}, 0.9, 2.2, "polylog(2"},
	{"acoth(a+b*x)/(c+d*sqrt(x))", map[string]complex128{"a": 0.4, "b": 1.2, "c": 0.8, "d": 0.6}, 0.9, 2.2, "polylog(2"},
	{"(a+b*acoth(c*x))*(d+e*log(f+g*x^2))/x^2", map[string]complex128{"a": 0.4, "b": 1.2, "c": 1.3, "d": 0.6, "e": 0.9, "f": 0.5, "g": 0.7}, 1.1, 2.2, "polylog(2"},
	// a product of two symbols with a common letter over a foreign pole: u*v = (A^2 - B^2)/(4*kappa)
	{"(a+b*acoth(c*x))*(d+e*log(1-c^2*x^2))/x", map[string]complex128{"a": 0.4, "b": 1.2, "c": 1.3, "d": 0.6, "e": 0.9}, 1.1, 2.2, "polylog(3"},
	{"atanh(x)*log(1-x^2)/(2+x)", map[string]complex128{}, -0.6, 0.7, "polylog(3"},
	// second pass: a cube and a fourth power of a parametric quadratic (square-free split before root lookup)
	{"acoth(a*x)/(c+d*x^2)^3", map[string]complex128{"a": 1.3, "c": 0.8, "d": 0.6}, 1.1, 2.2, "polylog(2"},
	{"atanh(a*x)/(c+d*x^2)^4", map[string]complex128{"a": 0.3, "c": 0.8, "d": 0.6}, 0.2, 1.4, "polylog(2"},
	// second pass: log(f*x^m) carried through t = x^n as a symbol with derivative m/(n*t)
	{"(a+b*atanh(c*x^n))*(d+e*log(f*x^m))/x", map[string]complex128{"a": 0.4, "b": 1.2, "c": 0.3, "d": 0.6, "e": 0.9, "f": 1.7, "m": 1.5, "n": 0.8}, 0.3, 1.4, "polylog(3"},
	{"log(f*x^m)^2*log(1+c*x^n)/x", map[string]complex128{"c": 0.3, "f": 1.7, "m": 1.5, "n": 0.8}, 0.3, 1.4, "polylog(4"},
	// second pass: the sin / sinh chart of one even quadratic radical
	{"acoth(x)/(a-a*x^2)^(1/2)", map[string]complex128{"a": -1.3}, 1.2, 2.4, "polylog(2"},
	{"atanh(c*x)/sqrt(1-x^2)", map[string]complex128{"c": 0.6}, -0.5, 0.7, "polylog(2"},
	{"log(x)/sqrt(d+e*x^2)", map[string]complex128{"d": 1.3, "e": 0.7}, 0.3, 1.6, "polylog(2"},
	{"atanh(x*sqrt(e)/sqrt(d+e*x^2))/x", map[string]complex128{"d": 1.3, "e": 0.7}, 0.3, 1.6, "polylog(2"},
	// a symbolic power of an affine form
	{"(e+f*x)^m*(a+b*acoth(c+d*x))", map[string]complex128{"a": 0.4, "b": 1.2, "c": 2.5, "d": 0.6, "e": 0.3, "f": 0.2, "m": 0.7}, 0.2, 1.4, "Hypergeometric2F1"},
	{"(2+3*x)^m*atanh(x/7)", map[string]complex128{"m": -0.4}, 0.2, 1.4, "Hypergeometric2F1"},
	// inverse of its own function
	{"atanh(tanh(a+b*x))^n/x", map[string]complex128{"a": -2, "b": 1.1, "n": 1.4}, 0.4, 1.5, "Hypergeometric2F1"},
	{"x^m*acoth(tanh(a+b*x))^n", map[string]complex128{"a": -2, "b": 1.1, "m": 0.6, "n": 1.4}, 0.4, 1.5, "Hypergeometric2F1"},
	{"(2+3*x)^m*arctan(cot(a+b*x))^n", map[string]complex128{"a": 0.3, "b": 0.4, "m": 0.6, "n": 2}, 0.4, 1.5, "arctan(cot("},
	// algebraic arguments
	{"x^(1/2)*atanh(x*sqrt(e)/sqrt(d+e*x^2))", map[string]complex128{"d": 1.3, "e": 0.7}, 0.3, 1.6, "atanh"},
	{"atanh(x*sqrt(e)/sqrt(d+e*x^2))/x^(7/2)", map[string]complex128{"d": 1.3, "e": 0.7}, 0.3, 1.6, "atanh"},
}

// TestInverseHyperbolicRoutesAgainstQuadrature runs each case through the public string API: the answer
// must be certified, carry the expected function, and F(hi) - F(lo) must agree with an independent
// Simpson quadrature of the integrand on a real interval free of singularities.
func TestInverseHyperbolicRoutesAgainstQuadrature(t *testing.T) {
	ihRunCases(t, ihCases[:len(ihCases)/3])
}

// TestInverseHyperbolicRoutesAgainstQuadratureSecondThird and ...LastThird are the rest of the same table
// (kept apart so that no test runs long).
func TestInverseHyperbolicRoutesAgainstQuadratureSecondThird(t *testing.T) {
	ihRunCases(t, ihCases[len(ihCases)/3:2*len(ihCases)/3])
}

func TestInverseHyperbolicRoutesAgainstQuadratureLastThird(t *testing.T) {
	ihRunCases(t, ihCases[2*len(ihCases)/3:])
}

func ihRunCases(t *testing.T, cases []ihCase) {
	t.Helper()
	for _, tc := range cases {
		tc := tc
		t.Run(tc.integrand, func(t *testing.T) {
			var params []string
			for name := range tc.env {
				params = append(params, name)
			}
			ans, err := IntegrateStringWithParams(tc.integrand, "x", params)
			if err != nil {
				t.Fatal(err)
			}
			if !strings.Contains(strings.ToLower(ans), strings.ToLower(tc.want)) {
				t.Fatalf("answer lacks %s: %s", tc.want, ans)
			}
			if ver := verifyHypergeometricAnswerByComplexAD(tc.integrand, ans, "x"); !ver.Certifies() {
				t.Fatalf("not certified: %s\n%s", ver.Details, ans)
			}
			if ver := verifyHypergeometricAnswerByComplexAD(tc.integrand, "(11/10)*("+ans+")", "x"); ver.Certifies() {
				t.Fatalf("tampered answer certified: %s", ans)
			}
			env := map[string]complex128{}
			for k, v := range tc.env {
				env[k] = v
			}
			if _, declared := env["e"]; !declared {
				env["e"] = complex(2.718281828459045, 0)
			}
			got := epEvalAt(t, ans, complex(tc.hi, 0), env) - epEvalAt(t, ans, complex(tc.lo, 0), env)
			want := epQuadrature(t, tc.integrand, tc.lo, tc.hi, env)
			if cmplx.Abs(got-want) > 1e-6*(1+cmplx.Abs(want)) {
				t.Fatalf("F(hi)-F(lo) = %v but quadrature gives %v\n%s", got, want, ans)
			}
		})
	}
}

// TestInverseHyperbolicRoutesTamperedTerm: one TERM of the answer scaled by 11/10 (not the whole answer)
// must be refuted by the certificate.
func TestInverseHyperbolicRoutesTamperedTerm(t *testing.T) {
	for _, src := range []string{"x*acoth(e^(a+b*x))", "acoth(a*x)^2/x", "atanh(tanh(a+b*x))^n/x^2"} {
		ans, err := IntegrateStringWithParams(src, "x", nil)
		if err != nil {
			t.Fatal(err)
		}
		if ver := verifyHypergeometricAnswerByComplexAD(src, ans, "x"); !ver.Certifies() {
			t.Fatalf("%s: not certified: %s", src, ver.Details)
		}
		for _, fn := range []string{"polylog(", "Hypergeometric2F1("} {
			if i := strings.Index(ans, fn); i >= 0 {
				tampered := ans[:i] + "(11/10)*" + ans[i:]
				if ver := verifyHypergeometricAnswerByComplexAD(src, tampered, "x"); ver.Certifies() {
					t.Fatalf("%s: tampered term certified: %s", src, tampered)
				}
			}
		}
	}
}

// TestInverseHyperbolicRoutesDecline: integrands just outside each class are declined by the route's own
// entry point (a decline, never an answer), and quickly.
func TestInverseHyperbolicRoutesDecline(t *testing.T) {
	for _, src := range []string{
		"atanh(tanh(a+b*x))^2/(1+x^2)^(1/3)", // not a power of an affine form
		"atanh(tanh(a+b*x))^(-1)/x",          // n = -1: a logarithm, not the 2F1 primitive
		"atanh(tanh(a+b*x^2))^n/x",           // the inner argument is not affine
	} {
		parsed, _ := parser.Parse(src)
		if ans, ok := icapRun(parsed, "x", []string{"a", "b", "n"}); ok {
			t.Fatalf("%s: answered %s", src, ans)
		}
	}
	for _, src := range []string{
		"x*atanh(tanh(x))^2",       // a power of the call
		"x/atanh(c+d*tanh(a+b*x))", // the call in a denominator
		"x*atanh(x+tanh(x))",       // the argument is not rational in E
		"atanh(tan(x))*atanh(cot(x))",
		"sqrt(x)*atanh(tan(x))", // the cofactor is no polynomial
	} {
		parsed, _ := parser.Parse(src)
		if ans, ok := ihepAnswer(parsed, "x"); ok {
			t.Fatalf("%s: answered %s", src, ans)
		}
	}
	if o, ok := inverseHyperbolicLogPolylogFallbackOutcome("atanh(x)/(1+x^5+x^7)", "x", nil, nil, nil); ok {
		t.Fatalf("answered an irreducible septic denominator: %v", o)
	}
	if p, _ := parser.Parse("x*atanh(sqrt(x))*sin(x)"); ihbpAlgebraic(p, "x") {
		t.Fatal("sin(x) is not algebraic")
	}
}

// TestInverseHyperbolicProductOfSymbols: the virtual symbols A = u + v/2 and B = u - v/2 of u = acoth(c*x),
// v = log(1-c^2*x^2) have ONE letter each (D A = 1/(x+1/c), D B = -1/(x-1/c), checked on the values by a
// central difference). A product with no common letter goes to the polarization rule.
func TestInverseHyperbolicProductOfSymbols(t *testing.T) {
	env := map[string]complex128{"c": 1.3}
	const h = 1e-5
	for _, x := range []complex128{complex(0.37, 0.21), complex(-1.8, 0.45), complex(1.9, -0.6)} {
		for src, want := range map[string]string{
			"acoth(c*x)+log(1-c^2*x^2)/2": "1/(x+1/c)",
			"acoth(c*x)-log(1-c^2*x^2)/2": "-1/(x-1/c)",
		} {
			fd := (ihDual(t, src, x+h, env).v - ihDual(t, src, x-h, env).v) / (2 * h)
			if w := ihDual(t, want, x, env).v; !ihClose(fd, w, 1e-6) {
				t.Fatalf("D(%s) at %v = %v, want %v", src, x, fd, w)
			}
		}
	}
	// Two one-letter symbols over a third pole are answered by polarization since
	// integrate_log_polylog_polarization.go; the answer must certify, and a tampered one must not.
	const twoLetters = "log(1+x)*log(2-x)/x"
	parsed, _ := parser.Parse(twoLetters)
	ans, ok := integrateLogPolylogRun(parsed, "x", nil)
	if !ok {
		t.Fatalf("%s was declined", twoLetters)
	}
	if ver := verifyHypergeometricAnswerByComplexAD(twoLetters, ans, "x"); !ver.Certifies() {
		t.Fatalf("%s: answer not certified: %s", twoLetters, ans)
	}
	if ver := verifyHypergeometricAnswerByComplexAD(twoLetters, "11/10*("+ans+")", "x"); ver.Certifies() {
		t.Fatalf("%s: tampered answer certified", twoLetters)
	}
}

// TestSfbpLeavesAcothOfExponentialsAlone: acoth of a circular, hyperbolic or exponential function is no
// atom of the special-function by-parts route (its nested requests ran for minutes on acoth(tan(a+b*x)));
// acoth of an algebraic argument still is.
func TestSfbpLeavesAcothOfExponentialsAlone(t *testing.T) {
	for src, want := range map[string]bool{
		"acoth(tan(a+b*x))":      false,
		"acoth(1-i*d+d*tan(x))":  false,
		"acoth(e^(a+b*x))":       false,
		"acoth(cosh(x))":         false,
		"acoth(a*x)":             true,
		"acoth(sqrt(1+x)/(2+x))": true,
	} {
		parsed, _ := parser.Parse(src)
		if _, got := sfbpAtomOf(parsed, "x"); got != want {
			t.Fatalf("sfbpAtomOf(%s) = %v, want %v", src, got, want)
		}
	}
}

// TestInverseHyperbolicFormerTimeoutsAnswerFast: the rows that ran into the 120 s cap return an answer.
func TestInverseHyperbolicFormerTimeoutsAnswerFast(t *testing.T) {
	if os.Getenv("BL_SLOW_TESTS") == "" && testing.Short() {
		t.Skip("short")
	}
	for _, src := range []string{"acoth(tan(a+b*x))", "x*acoth(1-i*d+d*tan(a+b*x))", "(e+f*x)*acoth(cot(a+b*x))", "acoth(1+i*d+d*cot(a+b*x))"} {
		ans, err := IntegrateStringWithParams(src, "x", []string{"a", "b", "d", "e", "f"})
		if err != nil {
			t.Fatal(err)
		}
		if !strings.Contains(ans, "polylog") {
			t.Fatalf("%s: %s", src, ans)
		}
		if ver := verifyHypergeometricAnswerByComplexAD(src, ans, "x"); !ver.Certifies() {
			t.Fatalf("%s: not certified: %s", src, ver.Details)
		}
	}
}

// TestLogPolylogRealAxisResamplesDegenerateSet: the first verifier parameter set makes a denominator of
// this answer vanish identically (c*sqrt(-4*f/g) = 2); the real-axis acceptance re-samples it, as the
// complex-point certificate does, instead of declining a certified answer.
func TestLogPolylogRealAxisResamplesDegenerateSet(t *testing.T) {
	src := "(a+b*acoth(c*x))*(d+ee*log(f+g*x^2))"
	parsed, _ := parser.Parse(src)
	ans, ok := integrateLogPolylogRun(parsed, "x", []string{"a", "b", "c", "d", "ee", "f", "g"})
	if !ok {
		t.Fatal("declined")
	}
	if ver := verifyHypergeometricAnswerByComplexAD(src, ans, "x"); !ver.Certifies() {
		t.Fatalf("not certified: %s", ver.Details)
	}
	if ok, why := lpRealAxisAccept(src, ans, "x"); !ok {
		t.Fatalf("declined on the real axis: %s", why)
	}
	// A wrong answer is still refused on the real axis.
	if ok, _ := lpRealAxisAccept(src, "(11/10)*("+ans+")", "x"); ok {
		t.Fatal("tampered answer accepted on the real axis")
	}
}

// TestLogPolylogSquareFreeSplit: the poles of 1/(c+d*x^2)^m for m = 3, 4 are found through the square-free
// part (Yun's first step) and the Laurent parts sum back to the function at numeric points; the remembered
// factor is the quadratic itself.
func TestLogPolylogSquareFreeSplit(t *testing.T) {
	env := map[string]complex128{"c": 0.8, "d": 0.6}
	for _, src := range []string{"1/(c+d*x^2)^3", "(1+x)/(c+d*x^2)^4", "x^2/((c+d*x^2)^3*(1-x))"} {
		eng := &lpEngine{variable: "x", params: []string{"c", "d"}, memo: map[string]ast.Expr{}, failed: map[string]bool{}}
		eng.s = &sfbpEngine{variable: "x", params: eng.params, inner: sfbpMaxInner, memo: map[string]ast.Expr{}}
		parsed, _ := parser.Parse(src)
		dec, ok := eng.decompose(parsed)
		if !ok || len(dec.poles) == 0 {
			t.Fatalf("%s: not decomposed", src)
		}
		for _, x := range []complex128{complex(0.37, 0.21), complex(-1.3, 0.5)} {
			sum := complex(0, 0)
			for k, c := range dec.poly {
				sum += ihDual(t, formatExpr(c), x, env).v * cmplx.Pow(x, complex(float64(k), 0))
			}
			for _, pole := range dec.poles {
				beta := ihDual(t, formatExpr(pole.beta), x, env).v
				for j, c := range pole.coefs {
					sum += ihDual(t, formatExpr(c), x, env).v / cmplx.Pow(x-beta, complex(float64(j), 0))
				}
			}
			if want := ihDual(t, src, x, env).v; !ihClose(sum, want, 1e-9) {
				t.Fatalf("%s at %v: Laurent parts sum to %v, want %v", src, x, sum, want)
			}
		}
	}
	// A square-free sextic with unknown roots is still declined.
	eng := &lpEngine{variable: "x", params: nil, memo: map[string]ast.Expr{}, failed: map[string]bool{}}
	eng.s = &sfbpEngine{variable: "x", inner: sfbpMaxInner, memo: map[string]ast.Expr{}}
	parsed, _ := parser.Parse("1/(1+x+x^6)")
	if dec, ok := eng.decompose(parsed); ok {
		t.Fatalf("square-free sextic decomposed: %d poles", len(dec.poles))
	}
}

// TestExpPolylogSplitsSquareOfQuadratic: the E-field factors a4*(E^2+b*E+c)^2 into two double roots and
// still declines a quartic that is no such square.
func TestExpPolylogSplitsSquareOfQuadratic(t *testing.T) {
	c := newEPCtx()
	// 3*(E^2 - 5E + 6)^2 = 3*((E-2)(E-3))^2
	quad := epPoly{epIntK(6), epIntK(-5), epIntK(1)}
	p := c.epPScale(c.epPMul(quad, quad), epIntK(3))
	lc, factors := c.splitFactors(p)
	if !epEqual(lc, epIntK(3)) || len(factors) != 2 || factors[0].exp != 2 || factors[1].exp != 2 {
		t.Fatalf("lc %v factors %v", lc, factors)
	}
	roots := map[string]bool{}
	for _, f := range factors {
		r, ok := epRatConst(f.root)
		if !ok {
			t.Fatal("irrational root")
		}
		roots[r.RatString()] = true
	}
	if !roots["2"] || !roots["3"] {
		t.Fatalf("roots %v", roots)
	}
	declined := false
	func() {
		defer func() { declined = recover() != nil }()
		c.splitFactors(epPoly{epIntK(1), epIntK(1), epIntK(0), epIntK(0), epIntK(1)})
	}()
	if !declined {
		t.Fatal("E^4+E+1 was factored")
	}
}

// TestLogPolylogCarriesMonomialLogs: the placeholder of log(f*x^m) under t = x^n has the derivative
// m/(n*t) (central difference of its value), a log that is readable in t is left alone, and the answer
// carries the user's call, not log(f*(x^n)^(m/n)).
func TestLogPolylogCarriesMonomialLogs(t *testing.T) {
	s := &sfbpEngine{variable: "x", params: []string{"f", "m", "n"}, inner: sfbpMaxInner, memo: map[string]ast.Expr{}}
	parsed, _ := parser.Parse("log(f*x^m)*log(1+x^n)*log(x^n)")
	carried, placeholders := lpCarryMonomialLogs(parsed, "x", "tq", ast.NewVar("n"), s)
	if len(placeholders) != 1 {
		t.Fatalf("placeholders: %v in %s", placeholders, formatExpr(carried))
	}
	env := map[string]complex128{"f": 1.7, "m": 1.5, "n": 0.8}
	const h = 1e-5
	for key, call := range placeholders {
		if sfbpKey(call) != "log(f*x^m)" {
			t.Fatalf("placeholder stands for %s", sfbpKey(call))
		}
		inX := strings.ReplaceAll(key, "tq", "x")
		for _, x := range []complex128{complex(0.7, 0.3), complex(1.9, -0.4)} {
			fd := (ihDual(t, inX, x+h, env).v - ihDual(t, inX, x-h, env).v) / (2 * h)
			if want := complex(1.5/0.8, 0) / x; !ihClose(fd, want, 1e-6) {
				t.Fatalf("D %s at %v = %v, want %v", key, x, fd, want)
			}
		}
	}
	ans, err := IntegrateStringWithParams("log(f*x^m)*atanh(c*x^n)/x", "x", []string{"c", "f", "m", "n"})
	if err != nil || !strings.Contains(ans, "log(x^m*f)") && !strings.Contains(ans, "log(f*x^m)") {
		t.Fatalf("answer does not carry the user's call: %s (%v)", ans, err)
	}
}

// TestRadicalChartIdentities: with u = x*beta/alpha, w = sqrt(q)/alpha (the integrand's own radical) and
// E = u + w (hyperbolic) or E = w + i*u (circular): E*(w - u) = 1 resp. E*(w - i*u) = 1, (E - 1/E)/2 = u resp.
// (E - 1/E)/(2i) = u, and (E + 1/E)/2 = w, at REAL x and real parameters of both signs (evaluated on the
// axis with the project's real-axis conventions) and at complex points: the identities the chart rests on.
func TestRadicalChartIdentities(t *testing.T) {
	type chart struct{ u, w, e, inv, s, c string }
	charts := []chart{
		{"x*sqrt(e)/sqrt(d)", "sqrt(d+e*x^2)/sqrt(d)", "(x*sqrt(e)/sqrt(d)+sqrt(d+e*x^2)/sqrt(d))",
			"(sqrt(d+e*x^2)/sqrt(d)-x*sqrt(e)/sqrt(d))", "(E-1/E)/2", "(E+1/E)/2"},
		{"x*sqrt(-e)/sqrt(d)", "sqrt(d+e*x^2)/sqrt(d)", "(sqrt(d+e*x^2)/sqrt(d)+i*x*sqrt(-e)/sqrt(d))",
			"(sqrt(d+e*x^2)/sqrt(d)-i*x*sqrt(-e)/sqrt(d))", "(E-1/E)/(2*i)", "(E+1/E)/2"},
	}
	for _, ch := range charts {
		for _, d := range []float64{1.3, -0.856} {
			for _, e := range []float64{0.7, -0.329} {
				for _, x := range []complex128{2.323, -1.7, 0.4, -0.2, complex(0.37, 0.21), complex(-1.8, -0.45)} {
					env := map[string]complex128{"d": complex(d, 0), "e": complex(e, 0)}
					if imag(x) == 0 {
						env[cdRealAxisKey], env[cdTinyConstantsKey] = 0, 0
					}
					ev := func(src string) complex128 {
						return ihDual(t, strings.ReplaceAll(src, "E", ch.e), x, env).v
					}
					if got := ev("E*" + ch.inv); !ihClose(got, 1, 1e-10) {
						t.Fatalf("d=%v e=%v x=%v: E*(1/E) = %v", d, e, x, got)
					}
					if got, want := ev(ch.s), ev(ch.u); !ihClose(got, want, 1e-10) {
						t.Fatalf("d=%v e=%v x=%v: S(theta) = %v, u = %v", d, e, x, got, want)
					}
					if got, want := ev(ch.c), ev(ch.w); !ihClose(got, want, 1e-10) {
						t.Fatalf("d=%v e=%v x=%v: C(theta) = %v, w = %v", d, e, x, got, want)
					}
				}
			}
		}
	}
	// Outside the class: two different radicands, a radicand that is no even quadratic, no other call.
	for _, src := range []string{"log(x)/(sqrt(1+x^2)*sqrt(2+x^2))", "log(x)/sqrt(1+x+x^2)", "x/sqrt(1+x^2)"} {
		parsed, _ := parser.Parse(src)
		if ans, ok := epRun(func() (ast.Expr, bool) { return ihrcAnswer(parsed, "x", nil) }); ok {
			t.Fatalf("%s: answered %s", src, formatExpr(ans))
		}
	}
}

// TestRealAxisGate: the gate refuses an answer whose derivative is right off the real axis and wrong on it
// (2*sqrt(x) for sqrt(1/x), wrong at x < 0), and one that is wrong only for a NEGATIVE parameter
// ((2/3)*x*sqrt(d*x) for sqrt(d)*sqrt(x), wrong at d < 0, x < 0); it accepts the right answers, a locally
// constant ratio included; a tampered answer, wrong on and off the axis alike, is left to the complex-point
// certificate (the gate decides the SIDE of a cut, nothing else).
func TestRealAxisGate(t *testing.T) {
	for _, tc := range []struct {
		integrand, answer string
		params            []string
		want              bool
	}{
		{"sqrt(1/x)", "2*sqrt(x)", nil, false},
		{"sqrt(1/x)", "2*x*sqrt(1/x)", nil, true},
		{"1/x", "log(x)", nil, true},
		{"sqrt(d)*sqrt(x)", "(2/3)*x*sqrt(d*x)", []string{"d"}, false},
		{"sqrt(d)*sqrt(x)", "(2/3)*x*sqrt(d)*sqrt(x)", []string{"d"}, true},
		{"sqrt(d*x)", "(2/3)*x*sqrt(d*x)", []string{"d"}, true},
		{"atanh(x)", "x*atanh(x)+log(1-x^2)/2", nil, true},
		{"acoth(x)", "x*acoth(x)+log(1-x^2)/2", nil, true},
		{"atanh(x)", "x*atanh(x)+log(1-x)/2+log(1+x)/2", nil, true},
	} {
		got, why := ihRealAxisAccept(tc.integrand, tc.answer, "x", tc.params)
		if got != tc.want {
			t.Fatalf("gate(%s, %s) = %v (%s), want %v", tc.integrand, tc.answer, got, why, tc.want)
		}
	}
	// Wrong on and off the axis alike (acoth for atanh: i*pi/2 off everywhere): not the gate's business, the
	// complex-point certificate refutes it.
	if ok, _ := ihRealAxisAccept("atanh(x)", "x*acoth(x)+log(1-x^2)/2", "x", nil); !ok {
		t.Fatal("the gate refused an answer that is wrong on both sides of the axis as well")
	}
	if ver := verifyHypergeometricAnswerByComplexAD("atanh(x)", "x*acoth(x)+log(1-x^2)/2", "x"); ver.Certifies() {
		t.Fatal("acoth for atanh certified")
	}
	// A root symbol of the parameter-radical reparametrization takes the principal roots of both signs.
	positive, imaginary := false, false
	for _, env := range ihRealParamSets([]string{"dRoot2"}) {
		v := env["dRoot2"]
		positive = positive || (imag(v) == 0 && real(v) > 0)
		imaginary = imaginary || (math.Abs(real(v)) < 1e-12 && imag(v) > 0)
		if real(v) < -1e-12 {
			t.Fatalf("a negative real value %v for a square-root symbol", v)
		}
	}
	if !positive || !imaginary {
		t.Fatal("root symbol not sampled at both signs of its radicand")
	}
	if n := len(ihRealParamSets([]string{"a", "b", "c"})); n != 16 {
		t.Fatalf("3 parameters: %d sets, want 2*8", n)
	}
}

// TestRadicalChartRealAxisNegativeParameters: the chart family through the public API, then at REAL x and
// real parameters with d < 0 and with e < 0 (cut intervals of the atanh, the radical and the answer's
// logarithms included): D(answer) = integrand on the axis under the project's real-axis conventions AND
// under plain evaluation at exactly real points, and F(hi) - F(lo) equals a Simpson quadrature of the
// integrand along the axis.
func TestRadicalChartRealAxisNegativeParameters(t *testing.T) {
	type region struct {
		env    map[string]complex128
		lo, hi float64
	}
	for _, tc := range []struct {
		integrand string
		params    []string
		regions   []region
	}{
		{"atanh(x*sqrt(e)/sqrt(d+e*x^2))/x", []string{"d", "e"}, []region{
			{map[string]complex128{"d": -0.856, "e": 0.329}, 2.0, 2.6},   // the atanh on its cut
			{map[string]complex128{"d": -0.856, "e": 0.329}, 0.3, 1.2},   // d+e*x^2 < 0
			{map[string]complex128{"d": 1.3, "e": -0.7}, 0.2, 1.1},       // e < 0, d+e*x^2 > 0
			{map[string]complex128{"d": 1.3, "e": -0.7}, 1.6, 2.5},       // e < 0, d+e*x^2 < 0
			{map[string]complex128{"d": -1.1, "e": -0.6}, 0.4, 1.9},      // both negative
			{map[string]complex128{"d": 1.3, "e": 0.7}, -2.2, -0.4},      // x < 0
			{map[string]complex128{"d": -0.856, "e": 0.329}, -2.6, -2.0}, // x < 0 and d < 0
		}},
		{"log(x)/sqrt(d+e*x^2)", []string{"d", "e"}, []region{
			{map[string]complex128{"d": -0.856, "e": 0.329}, 2.0, 2.6},
			{map[string]complex128{"d": -0.856, "e": 0.329}, 0.3, 1.2},
			{map[string]complex128{"d": 1.3, "e": -0.7}, 0.2, 1.1},
			{map[string]complex128{"d": -1.1, "e": -0.6}, -1.9, -0.4},
		}},
		{"acoth(x)/(a-a*x^2)^(1/2)", []string{"a"}, []region{
			{map[string]complex128{"a": -1.3}, 1.2, 2.4},
			{map[string]complex128{"a": 1.3}, 1.2, 2.4},
			{map[string]complex128{"a": 1.3}, -0.8, -0.1}, // the acoth on its cut
			{map[string]complex128{"a": -1.3}, -0.8, -0.1},
		}},
	} {
		ans, err := IntegrateStringWithParams(tc.integrand, "x", tc.params)
		if err != nil || !strings.Contains(ans, "polylog") {
			t.Fatalf("%s: %s (%v)", tc.integrand, ans, err)
		}
		if ok, why := ihRealAxisAccept(tc.integrand, ans, "x", tc.params); !ok {
			t.Fatalf("%s: gate: %s", tc.integrand, why)
		}
		for _, rg := range tc.regions {
			realEnv := map[string]complex128{cdRealAxisKey: 0, cdTinyConstantsKey: 0}
			for k, v := range rg.env {
				realEnv[k] = v
			}
			for k := 0; k <= 6; k++ {
				x := complex(rg.lo+(rg.hi-rg.lo)*float64(k)/6, 0)
				v, errV := verifyByComplexADAtRealAxis(ans, tc.integrand, "x", rg.env, []complex128{x})
				if errV != nil || v.checked != 1 || v.worst > 1e-8 {
					t.Fatalf("%s at x=%v %v: on-axis residual %v (checked %d, %v) %v", tc.integrand, x, rg.env, v.worst, v.checked, v.excluded, errV)
				}
				if plain := ihDual(t, ans, x, rg.env).d - ihDual(t, tc.integrand, x, rg.env).v; cmplx.Abs(plain) > 1e-8 {
					t.Fatalf("%s at x=%v %v: plain evaluation residual %v", tc.integrand, x, rg.env, plain)
				}
			}
			got := epEvalAt(t, ans, complex(rg.hi, 0), realEnv) - epEvalAt(t, ans, complex(rg.lo, 0), realEnv)
			want := epQuadrature(t, tc.integrand, rg.lo, rg.hi, realEnv)
			if cmplx.Abs(got-want) > 1e-7*(1+cmplx.Abs(want)) {
				t.Fatalf("%s on [%v, %v] %v: F(hi)-F(lo) = %v, quadrature %v", tc.integrand, rg.lo, rg.hi, rg.env, got, want)
			}
		}
	}
}

// TestInverseHyperbolicByPartsRemainderSkipsArctanByParts: RUBI 7.3.5 line 32 and 7.4 line 124. The
// by-parts remainder of these rows is rewritten over sqrt(constant) and re-enters the pipeline through the
// string API, three requests deep, with an arctan of an algebraic argument beside two square roots. The
// arctan by-parts last resort (integrate_inverse_circular_by_parts.go) must decline there: it ground on
// a parametric compositum integral for more than ten minutes, where the atanh route returns a certified
// dilogarithm answer once the remainder is declined. Opt-in (about a minute per row).
func TestInverseHyperbolicByPartsRemainderSkipsArctanByParts(t *testing.T) {
	if os.Getenv("BL_SLOW_TESTS") == "" {
		t.Skip("set BL_SLOW_TESTS=1")
	}
	for _, src := range []string{
		"(a+b*atanh(sqrt(1-c*x)/sqrt(1+c*x)))/(1-c^2*x^2)",
		"(a+b*acoth(sqrt(1-c*x)/sqrt(1+c*x)))/(1-c^2*x^2)",
		"atanh(sqrt(1-c*x)/sqrt(1+c*x))/(1-c^2*x^2)",
	} {
		ans, err := IntegrateStringWithParams(src, "x", []string{"a", "b", "c"})
		if err != nil {
			t.Fatalf("%s: %v", src, err)
		}
		if IsNoElementaryAnswerOutput(ans) {
			t.Fatalf("%s: no answer: %s", src, ans)
		}
		if ver := verifyHypergeometricAnswerByComplexAD(src, ans, "x"); !ver.Certifies() {
			t.Fatalf("%s: not certified: %s", src, ver.Details)
		}
		if ver := verifyHypergeometricAnswerByComplexAD(src, "(11/10)*("+ans+")", "x"); ver.Certifies() {
			t.Fatalf("%s: tampered answer certified", src)
		}
	}
}

// icbpTestInnerFrame stands in for integrateInnerOutcomeWith on the stack.
//
//go:noinline
func icbpTestInnerFrame(f func() bool) bool { return f() }

// TestArctanByPartsDeclinesInsideInnerRequest: the route's own gate. Under an inner-request frame (the
// one every sub-integral of another route carries) it declines; the same request at the top level is
// answered.
func TestArctanByPartsDeclinesInsideInnerRequest(t *testing.T) {
	for _, src := range []string{"x^(3/2)*arctan(x)", "sqrt(x)*arccot(x)", "x^(1/3)*arctan(2*x)"} {
		run := func() bool {
			out, ok := inverseTangentByPartsFallbackOutcome(src, "x", nil, &IntegrateOptions{AllowHeuristics: true}, nil)
			return ok && out != nil
		}
		if !run() {
			t.Fatalf("%s: top-level request declined", src)
		}
		saved := innerOutcomeFuncName
		innerOutcomeFuncName = runtime.FuncForPC(reflect.ValueOf(icbpTestInnerFrame).Pointer()).Name()
		nested := icbpTestInnerFrame(run)
		innerOutcomeFuncName = saved
		if nested {
			t.Fatalf("%s: answered inside an inner request", src)
		}
	}
}
