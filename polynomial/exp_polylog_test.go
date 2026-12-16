package polynomial

import (
	"math"
	"math/cmplx"
	"regexp"
	"strings"
	"testing"

	"ferratica/ast"
	"ferratica/parser"
)

// epEvalAt evaluates an expression string at x = point with the given parameter bindings.
func epEvalAt(t *testing.T, src string, point complex128, env map[string]complex128) complex128 {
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
	return out.v
}

// epQuadrature integrates the integrand over [lo, hi] by composite Simpson (independent of the
// derivative rules the certificate uses).
func epQuadrature(t *testing.T, src string, lo, hi float64, env map[string]complex128) complex128 {
	t.Helper()
	const n = 400
	h := (hi - lo) / n
	sum := epEvalAt(t, src, complex(lo, 0), env) + epEvalAt(t, src, complex(hi, 0), env)
	for k := 1; k < n; k++ {
		w := 2.0
		if k%2 == 1 {
			w = 4
		}
		sum += complex(w, 0) * epEvalAt(t, src, complex(lo+float64(k)*h, 0), env)
	}
	return sum * complex(h/3, 0)
}

type epCase struct {
	integrand string
	env       map[string]complex128
	lo, hi    float64
}

var epCases = []epCase{
	// RUBI shapes
	{"(c+d*x)^3*csc(a+b*x)", map[string]complex128{"a": 0.3, "b": 1.1, "c": 0.7, "d": 0.9}, 0.2, 1.4},
	{"(c+d*x)^2*sec(a+b*x)^3", map[string]complex128{"a": 0.3, "b": 1.1, "c": 0.7, "d": 0.9}, 0.1, 0.6},
	{"(c+d*x)^2/(a+a*sin(e+f*x))", map[string]complex128{"a": 1.3, "e": 0.4, "f": 0.8, "c": 0.5, "d": 1.2}, 0.2, 1.5},
	{"(e+f*x)*sin(c+d*x)/(a+b*sin(c+d*x))^2", map[string]complex128{"a": 2.5, "b": 1.5, "c": 0.4, "d": 0.8, "e": 0.3, "f": 1.7}, 0.1, 2.0},
	{"x^3/(a+b*sin(c+d*x^2))", map[string]complex128{"a": 2.5, "b": 1.5, "c": 0.4, "d": 0.8}, 0.2, 1.3},
	{"x/sqrt(a-a*cos(x))", map[string]complex128{"a": 1.3}, 0.5, 2.5},
	{"x^2/(a+a*cos(c+d*x))^(3/2)", map[string]complex128{"a": 1.3, "c": 0.2, "d": 0.9}, 0.2, 1.5},
	// variations outside the RUBI corpus: hyperbolic and exponential carriers
	{"x^2*sech(x)", map[string]complex128{}, 0.1, 1.5},
	{"x/(1+3*exp(x))", map[string]complex128{}, 0.1, 1.5},
	{"x^2/(a+b*exp(2*x))^2", map[string]complex128{"a": 1.5, "b": 0.5}, 0.1, 1.5},
	// logarithms
	{"x^2*log(log(x)*sin(x))", map[string]complex128{}, 1.2, 2.4},
	{"log(e^x*log(x)*sin(x))", map[string]complex128{}, 1.2, 2.4},
	{"x*log(d+e*(f^(c*(a+b*x)))^n)", map[string]complex128{"a": 0.2, "b": 0.9, "c": 0.8, "d": 2, "e": 0.5, "f": 1.3, "n": 2}, 0.1, 1.2},
	{"log(a*sin(x))", map[string]complex128{"a": 1.7}, 0.4, 2.0},
	{"x*log(a*cos(x)^2)", map[string]complex128{"a": 1.7}, 0.1, 1.2},
}

// TestExpPolylogAgainstQuadrature compares F(hi) - F(lo) of the returned antiderivative with an
// independent Simpson quadrature of the integrand, and checks the complex-AD certificate.
func TestExpPolylogAgainstQuadrature(t *testing.T) {
	for _, tc := range epCases {
		tc := tc
		t.Run(tc.integrand, func(t *testing.T) {
			parsed, errs := parser.Parse(tc.integrand)
			if len(errs) > 0 {
				t.Fatal(errs)
			}
			ans, ok := expPolylogAnswer(parsed, "x")
			if !ok {
				t.Fatalf("route declined %s", tc.integrand)
			}
			if !strings.Contains(ans, "polylog") && !strings.Contains(ans, "log(") {
				t.Fatalf("answer has neither a polylogarithm nor a logarithm: %s", ans)
			}
			if ver := verifyHypergeometricAnswerByComplexAD(tc.integrand, ans, "x"); !ver.Certifies() {
				t.Fatalf("not certified: %s\n%s", ver.Details, ans)
			}
			got := epEvalAt(t, ans, complex(tc.hi, 0), tc.env) - epEvalAt(t, ans, complex(tc.lo, 0), tc.env)
			want := epQuadrature(t, tc.integrand, tc.lo, tc.hi, tc.env)
			if cmplx.Abs(got-want) > 1e-7*(1+cmplx.Abs(want)) {
				t.Fatalf("F(hi)-F(lo) = %v but quadrature gives %v\n%s", got, want, ans)
			}
		})
	}
}

// TestExpPolylogTamperedAnswerIsRefuted scales the answer by 11/10 and by a different factor on one
// summand; the certificate must reject both.
func TestExpPolylogTamperedAnswerIsRefuted(t *testing.T) {
	for _, src := range []string{"(c+d*x)^2*csc(a+b*x)", "x/sqrt(a-a*cos(x))", "log(a*tanh(x))"} {
		parsed, _ := parser.Parse(src)
		ans, ok := expPolylogAnswer(parsed, "x")
		if !ok {
			t.Fatalf("declined %s", src)
		}
		if ver := verifyHypergeometricAnswerByComplexAD(src, "(11/10)*("+ans+")", "x"); ver.Certifies() {
			t.Fatalf("tampered answer certified for %s", src)
		}
		if ver := verifyHypergeometricAnswerByComplexAD(src, "("+ans+") + x", "x"); ver.Certifies() {
			t.Fatalf("shifted answer certified for %s", src)
		}
	}
}

// TestExpPolylogDeclinesOutsideTheClass: a denominator in x, a denominator of degree above 2 in E,
// mixed carriers and two logarithms are not handled, and are declined rather than answered.
func TestExpPolylogDeclinesOutsideTheClass(t *testing.T) {
	for _, src := range []string{
		"sin(x)/x",
		"x/(a+b*sin(x)+c*sin(2*x))",
		"x*sin(x)*exp(x)",
		"log(sin(x))*log(cos(x))",
		"x*sin(x)^(1/3)",
		"x/sqrt(a+b*sin(x))",
	} {
		parsed, errs := parser.Parse(src)
		if len(errs) > 0 {
			t.Fatal(errs)
		}
		if ans, ok := expPolylogAnswer(parsed, "x"); ok {
			t.Errorf("%s must be declined, got %s", src, ans)
		}
	}
}

// TestExpPolylogEndToEnd runs representatives through the public string API: the answer must carry
// polylogarithms and be certified against the integrand.
func TestExpPolylogEndToEnd(t *testing.T) {
	for _, src := range []string{
		"(c+d*x)^2*csc(a+b*x)",
		"x^3/sqrt(a+a*sin(c+d*x))",
		"x^2*sin(x)/(2+cos(x))",
	} {
		out, err := IntegrateStringWithParams(src, "x", nil)
		if err != nil {
			t.Fatalf("%s: %v", src, err)
		}
		if !strings.Contains(out, "polylog") {
			t.Fatalf("%s: no polylogarithm in %s", src, out)
		}
		if ver := verifyHypergeometricAnswerByComplexAD(src, out, "x"); !ver.Certifies() {
			t.Fatalf("%s: not certified: %s", src, ver.Details)
		}
	}
}

// TestExpPolylogFieldArithmetic checks the exact field: i^2 = -1, s^2 = Delta, inverses, and the quadratic
// formula that produces the roots of b*E^2 + 2*i*a*E - b.
func TestExpPolylogFieldArithmetic(t *testing.T) {
	ctx := newEPCtx()
	a := ctx.fromAST(ast.NewVar("a"))
	b := ctx.fromAST(ast.NewVar("b"))
	one := epIntK(1)
	if !epEqual(ctx.epMul(epIK(), epIK()), epNeg(one)) {
		t.Fatal("i*i != -1")
	}
	quad := epPoly{epNeg(b), ctx.epMul(epIntK(2), ctx.epMul(epIK(), a)), b}
	_, factors := ctx.splitFactors(quad)
	if len(factors) != 2 {
		t.Fatalf("expected two roots, got %d", len(factors))
	}
	for _, f := range factors {
		v := epZeroK()
		pw := one
		for _, c := range quad {
			v = epAdd(v, ctx.epMul(c, pw))
			pw = ctx.epMul(pw, f.root)
		}
		if !epIsZero(v) {
			t.Fatal("a root of the quadratic does not annihilate it")
		}
		if !epEqual(ctx.epMul(f.root, ctx.epInv(f.root)), one) {
			t.Fatal("inverse failed")
		}
	}
	s := ctx.epSqrt(epSub(ctx.epMul(a, a), ctx.epMul(b, b)))
	if !epEqual(ctx.epMul(s, s), epSub(ctx.epMul(a, a), ctx.epMul(b, b))) {
		t.Fatal("s^2 != a^2-b^2")
	}
	if math.IsNaN(0) {
		t.Fatal()
	}
}

// TestExpPolylogNestedLogarithm: the user's log call stays, the cot part goes through the polylogarithm
// ladder, and S/(x*log x) goes to a nested request that comes back as Ei(k*log(x)) (not li(x^k), whose
// derivative is wrong at complex x where log(x^k) != k*log(x)).
func TestExpPolylogNestedLogarithm(t *testing.T) {
	for _, src := range []string{"x*log(log(x)*sin(x))", "x^2*log(log(x)*sin(x))", "x*log(e^x*log(x)*sin(x))"} {
		parsed, _ := parser.Parse(src)
		ans, ok := expPolylogAnswer(parsed, "x")
		if !ok {
			t.Fatalf("declined %s", src)
		}
		if !strings.Contains(ans, "log(log(x)*sin(x))") && !strings.Contains(ans, "log(exp(x)*log(x)*sin(x))") {
			t.Fatalf("%s: the user's logarithm is not kept: %s", src, ans)
		}
		if ver := verifyHypergeometricAnswerByComplexAD(src, ans, "x"); !ver.Certifies() {
			t.Fatalf("%s: not certified: %s", src, ver.Details)
		}
		if ver := verifyHypergeometricAnswerByComplexAD(src, "(11/10)*("+ans+")", "x"); ver.Certifies() {
			t.Fatalf("%s: tampered answer certified", src)
		}
	}
}

var epArtefacts = regexp.MustCompile(`(^|[^0-9.a-zA-Z_])1\*|\^1([^0-9]|$)|\(-1\)\*|- \(-`)

// TestExpPolylogDisplayIsTidyAndCertified: the returned string has none of the raw artefacts (1*, ^1, (-1)*,
// a - (-b)), and the string that the outcome carries, after every display step, is certified.
func TestExpPolylogDisplayIsTidyAndCertified(t *testing.T) {
	for _, src := range []string{"(c+d*x)^2/(a+a*sin(e+f*x))", "(c+d*x)*csc(a+b*x)", "x/sqrt(a-a*cos(x))", "(e+f*x)*sin(c+d*x)/(a+b*sin(c+d*x))^2"} {
		parsed, _ := parser.Parse(src)
		ans, ok := expPolylogAnswer(parsed, "x")
		if !ok {
			t.Fatalf("declined %s", src)
		}
		if loc := epArtefacts.FindStringIndex(ans); loc != nil {
			t.Errorf("%s: artefact %q in %s", src, ans[loc[0]:loc[1]], ans)
		}
		out, okO := expPolylogFallbackOutcome(src, "x", nil, nil, nil)
		if !okO {
			t.Fatalf("outcome declined for %s", src)
		}
		if ver := verifyHypergeometricAnswerByComplexAD(src, out.Formatted, "x"); !ver.Certifies() {
			t.Fatalf("%s: the displayed string is not certified: %s", src, ver.Details)
		}
		if loc := epArtefacts.FindStringIndex(out.Formatted); loc != nil {
			t.Errorf("%s: artefact %q in displayed %s", src, out.Formatted[loc[0]:loc[1]], out.Formatted)
		}
	}
}
