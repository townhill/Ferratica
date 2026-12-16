package polynomial

import (
	"math"
	"math/big"
	"math/cmplx"
	"strings"
	"testing"

	"ferratica/ast"
)

// Ferratica-b15: AppellF1 with a SYMBOLIC exponent of x (x^(-2-2*p), x^(q-1)), and the
// by-parts route x^m (d+e*x^n)^p (A+B*W(c*x)) with (m+1)+n*(p+1) = 0 that needs it
// (integrate_appell_by_parts.go, RUBI 5.3.4).
//
// A parameter named e is read as Euler's number by hypergeometricFreeParams, so the verifier leaves it
// unbound and shifts the values of the parameters sorted after it (p = 1.5 instead of 0.7 makes
// s = -2, outside the AppellF1 evaluator's range). The direct builder tests therefore spell the
// second base's coefficient f; the route renames e itself, and the tests that read its answer with e
// certify the renamed pair.

func b15Rename(t *testing.T, text, from, to string) string {
	t.Helper()
	return formatExpr(substituteSymbolAST(mustParseExpr(t, text), from, ast.NewVar(to)))
}

// b15CertifyAndTamper asserts that answer is certified by branch-aware complex AD and that
// (11/10)*(answer) is decisively refuted.
func b15CertifyAndTamper(t *testing.T, integrand, answer string) {
	t.Helper()
	if ver := verifyHypergeometricAnswerByComplexAD(integrand, answer, "x"); !ver.Certifies() {
		t.Fatalf("answer for %q is not certified by complex AD: %s (%+v)", integrand, answer, ver)
	}
	tampered := "(11/10)*(" + answer + ")"
	if ver := verifyHypergeometricAnswerByComplexAD(integrand, tampered, "x"); !ver.Refuted() {
		t.Fatalf("complex AD did not refute the tampered answer for %q: %s (%+v)", integrand, tampered, ver)
	}
}

// b15DefiniteIntegralAgrees compares answer(x1) - answer(x0) with Simpson's rule on the integrand
// written in plain float64 arithmetic: a check independent of the complex-AD derivative machinery. All
// bases stay positive on [x0,x1], so no branch is involved.
func b15DefiniteIntegralAgrees(t *testing.T, name, answer string, params map[string]float64, f func(x float64) float64, x0, x1 float64) {
	t.Helper()
	parsed := mustParseExpr(t, answer)
	at := func(x float64) complex128 {
		env := map[string]complex128{"x": complex(x, 0)}
		for k, v := range params {
			env[k] = complex(v, 0)
		}
		v, err := cdEval(parsed, "x", env)
		if err != nil {
			t.Fatalf("%s: answer undefined at x=%v: %v", name, x, err)
		}
		return v.v
	}
	delta := at(x1) - at(x0)
	if math.Abs(imag(delta)) > 1e-9*(1+cmplx.Abs(delta)) {
		t.Fatalf("%s: answer difference has an imaginary part: %v", name, delta)
	}
	const n = 4000
	h := (x1 - x0) / n
	sum := f(x0) + f(x1)
	for i := 1; i < n; i++ {
		w := 2.0
		if i%2 == 1 {
			w = 4.0
		}
		sum += w * f(x0+float64(i)*h)
	}
	want := sum * h / 3
	if math.Abs(real(delta)-want) > 1e-8*(1+math.Abs(want)) {
		t.Errorf("%s: answer(x1)-answer(x0) = %.12g but int f = %.12g", name, real(delta), want)
	}
}

func TestAppellF1SymbolicExponentOfXBuilder(t *testing.T) {
	cases := []struct {
		integrand string
		params    map[string]float64
		f         func(x float64) float64
	}{
		{
			// The remainder of the RUBI row (m = -2-2*p, s = -1/2-p), the second base spelled f.
			"x^(-2-2*p)*(d+f*x^2)^(1+p)/(1+c^2*x^2)",
			map[string]float64{"c": 0.8, "d": 1.5, "f": 0.7, "p": 0.3},
			func(x float64) float64 {
				return math.Pow(x, -2.6) * math.Pow(1.5+0.7*x*x, 1.3) / (1 + 0.64*x*x)
			},
		},
		{
			"x^(q-1)*(1+x^2)^p/(2+x^2)",
			map[string]float64{"p": 0.3, "q": 1.4},
			func(x float64) float64 { return math.Pow(x, 0.4) * math.Pow(1+x*x, 0.3) / (2 + x*x) },
		},
		{
			// A symbolic power of x in the denominator.
			"(1+x^2)^p/(x^(2*q)*(2+x^2))",
			map[string]float64{"p": 0.3, "q": 0.4},
			func(x float64) float64 { return math.Pow(1+x*x, 0.3) / (math.Pow(x, 0.8) * (2 + x*x)) },
		},
		{
			// n = 3 and a rational part of the exponent.
			"x^(2*q+1)*(a+b*x^3)^(1/3)/(c+d*x^3)",
			map[string]float64{"a": 1.2, "b": 0.7, "c": 2.0, "d": 0.9, "q": 0.35},
			func(x float64) float64 {
				return math.Pow(x, 1.7) * math.Cbrt(1.2+0.7*x*x*x) / (2 + 0.9*x*x*x)
			},
		},
	}
	for _, tc := range cases {
		t.Run(tc.integrand, func(t *testing.T) {
			parsed := mustParseExpr(t, tc.integrand)
			answer, _, ok := appellF1BinomialProductCandidate(parsed, "x")
			if !ok || !strings.Contains(answer, "AppellF1") {
				t.Fatalf("the builder declined %q (answer %q)", tc.integrand, answer)
			}
			b15CertifyAndTamper(t, tc.integrand, answer)
			b15DefiniteIntegralAgrees(t, tc.integrand, answer, tc.params, tc.f, 0.3, 0.9)
		})
	}
}

// The 2F1 builder keeps declining a symbolic exponent of x: Chebyshev's elementary cases cannot be
// excluded symbolically, and its rational twin is still accepted.
func TestSymbolic2F1BuilderStillDeclinesSymbolicExponentOfX(t *testing.T) {
	if _, _, ok := symbolicBinomial2F1Candidate(mustParseExpr(t, "x^(1/2)*(a+b*x^2)^p"), "x"); !ok {
		t.Fatalf("the rational twin x^(1/2)*(a+b*x^2)^p should still be answered by the 2F1 builder")
	}
	for _, s := range []string{"x^q*(a+b*x^2)^p", "x^(q-1)*(a+b*x^2)^p", "(a+b*x^2)^p/x^(2*q)"} {
		if answer, _, ok := symbolicBinomial2F1Candidate(mustParseExpr(t, s), "x"); ok {
			t.Errorf("%s: the 2F1 builder must decline a symbolic exponent of x, got %s", s, answer)
		}
	}
}

func TestBinomialMatcherSymbolicExponentOfX(t *testing.T) {
	in, ok := matchBinomialProductIntegrand(mustParseExpr(t, "x^(-3-2*p)*(d+f*x^2)^p/(1+c^2*x^2)"), "x")
	if !ok || in.mSym == nil || in.m.Cmp(big.NewRat(-3, 1)) != 0 {
		t.Fatalf("x^(-3-2*p): ok=%v in=%+v", ok, in)
	}
	if form, okForm := parseExpForm(in.mSym); !okForm || form.c.Sign() != 0 ||
		len(form.coef) != 1 || form.coef["p"] == nil || form.coef["p"].Cmp(big.NewRat(-2, 1)) != 0 {
		t.Fatalf("the parameter part of x^(-3-2*p) should be -2*p, got %s", formatExpr(in.mSym))
	}
	// binomialS is the rational-exponent API: it must refuse a symbolic exponent rather than return
	// s for the rational part alone (trigBinomialImagePrimitive reads it).
	if s, ok := binomialS(in); ok {
		t.Errorf("binomialS accepted a symbolic exponent of x: s=%v", s)
	}
	// An exponent that is a constant in disguise is folded into the rational part.
	in, ok = matchBinomialProductIntegrand(mustParseExpr(t, "x^(p-p+3)*(1+x^2)^(1/3)/(2+x^2)"), "x")
	if !ok || in.mSym != nil || in.m.Cmp(big.NewRat(3, 1)) != 0 {
		t.Fatalf("x^(p-p+3): ok=%v in=%+v", ok, in)
	}
	for _, s := range []string{
		"x^p*x^q*(1+x^2)^r/(2+x^2)", // two symbolic powers of x are not merged
		"x^(x)*(1+x^2)^r/(2+x^2)",   // the exponent depends on x
	} {
		if _, ok := matchBinomialProductIntegrand(mustParseExpr(t, s), "x"); ok {
			t.Errorf("%s: the matcher should decline", s)
		}
	}
	// s = 0 for the rational part is the existing decline; it is reached through a constant-in-disguise
	// exponent too.
	if answer, _, ok := appellF1BinomialProductCandidate(mustParseExpr(t, "x^(p-p-1)*(1+x^3)^(1/3)/(2+x^3)"), "x"); ok {
		t.Errorf("s = 0 must decline, got %s", answer)
	}
}

func TestExponentFormArithmeticForSymbolicM(t *testing.T) {
	// (m+1)/n + p + 1 for m = -3-2*p, n = 2 is the zero form: decided by coefficients.
	m, ok := parseExpForm(mustParseExpr(t, "-3-2*p"))
	if !ok {
		t.Fatal("-3-2*p is a form")
	}
	p, _ := parseExpForm(mustParseExpr(t, "p"))
	one, half := big.NewRat(1, 1), big.NewRat(1, 2)
	if total := m.plusConst(one).scaled(half).plus(p).plusConst(one); !total.isZero() {
		t.Errorf("(m+1)/2 + p + 1 should vanish identically, got %s", formatExpr(total.expr()))
	}
	// ... and not for m = -2-2*p.
	m2, _ := parseExpForm(mustParseExpr(t, "-2-2*p"))
	if m2.plusConst(one).scaled(half).plus(p).plusConst(one).isZero() {
		t.Errorf("(m+1)/2 + p + 1 does not vanish for m = -2-2*p")
	}
	// Canonical rendering round-trips to the same form.
	for _, s := range []string{"-3-2*p", "q-1", "1/2*(-1-2*p)", "(p+1)/2", "-p", "3", "p-p+3", "2*p-q/3+1/4"} {
		a, ok := parseExpForm(mustParseExpr(t, s))
		if !ok {
			t.Errorf("%s: should be a form", s)
			continue
		}
		back, ok := parseExpForm(mustParseExpr(t, formatExpr(a.expr())))
		if !ok || !back.plus(a.neg()).isZero() {
			t.Errorf("%s: canonical form %s does not round-trip", s, formatExpr(a.expr()))
		}
	}
}

// ---------------------------------------------------------------------------------------------
// The by-parts route.
// ---------------------------------------------------------------------------------------------

const (
	b15RowIntegrand = "x^(-3-2*p)*(d+e*x^2)^p*(a+b*arctan(c*x))"
	b15RowExpected  = "-1/2*b*c*x^(-1-2*p)*(d+e*x^2)^p*AppellF1(1/2*(-1-2*p),1,-1-p,1/2*(1-2*p),-c^2*x^2,-e*x^2/d)/((1+3*p+2*p^2)*(1+e*x^2/d)^p)-1/2*(d+e*x^2)^(1+p)*(a+b*arctan(c*x))/(d*(1+p)*x^(2*(1+p)))"
	b15Params       = "a,b,c,d,e,p"
)

// b15Row checks the public string API on one integrand: a verified answer that RubiResultEquivalent
// accepts against an independently written expected form, certified (and the 11/10 tamper refused) on
// the pair with e renamed to a bound parameter. RubiResultEquivalent decides an AppellF1 answer by
// verifyHypergeometricAnswerByComplexAD on the spelling it is given, where the literal e is Euler's
// number and not a parameter: whether that binding is conclusive depends on which names the integrand
// has (an integrand without a and b binds p = 1.5, so s = -2 is an integer and the evaluator declines).
// checkOriginal asserts the equivalence on the original spelling too; it is always asserted on the
// renamed one.
func b15Row(t *testing.T, integrand, expected string, checkOriginal bool) string {
	t.Helper()
	renamedIntegrand := b15Rename(t, integrand, "e", "k")
	renamedExpected := b15Rename(t, expected, "e", "k")
	// The expected form itself must be an antiderivative (guards the hand-written formulas).
	b15CertifyAndTamper(t, renamedIntegrand, renamedExpected)
	result, err := IntegrateStringWithParams(integrand, "x", strings.Split(b15Params, ","))
	if err != nil {
		t.Fatalf("IntegrateStringWithParams(%q): %v", integrand, err)
	}
	if !strings.Contains(result, "AppellF1") {
		t.Fatalf("IntegrateStringWithParams(%q) = %q, want an AppellF1 antiderivative", integrand, result)
	}
	renamedResult := b15Rename(t, result, "e", "k")
	if !RubiResultEquivalent(renamedIntegrand, "x", renamedResult, renamedExpected) {
		t.Fatalf("RubiResultEquivalent rejected the result for %q (e renamed to k):\n result:   %s\n expected: %s", integrand, renamedResult, renamedExpected)
	}
	if checkOriginal && !RubiResultEquivalent(integrand, "x", result, expected) {
		t.Fatalf("RubiResultEquivalent rejected the result for %q:\n result:   %s\n expected: %s", integrand, result, expected)
	}
	b15CertifyAndTamper(t, renamedIntegrand, renamedResult)
	return result
}

func b15Options() *IntegrateOptions {
	opts := DefaultIntegrateOptions()
	opts.Params = strings.Split(b15Params, ",")
	return opts
}

func TestAppellByPartsRubiRow(t *testing.T) {
	outcome, err := IntegrateExpr(b15RowIntegrand, "x", b15Options())
	if err != nil || outcome == nil {
		t.Fatalf("IntegrateExpr: outcome=%v err=%v", outcome, err)
	}
	if outcome.Status != IntegrationStatusSuccess || outcome.Semantics != IntegrationSemanticCertifiedSpecialFunction {
		t.Fatalf("status=%s semantics=%s, want a certified special-function success: %+v", outcome.Status, outcome.Semantics, outcome)
	}
	if outcome.Certificate == nil || outcome.Certificate.Method != "appell-f1-by-parts" || !outcome.Certificate.Verified {
		t.Fatalf("certificate %+v", outcome.Certificate)
	}
	if !strings.Contains(outcome.Certificate.Reason, "NOT a proof that no elementary antiderivative exists") {
		t.Errorf("a special-function answer must say it proves nothing about elementarity: %s", outcome.Certificate.Reason)
	}
	b15Row(t, b15RowIntegrand, b15RowExpected, true)
}

func TestAppellByPartsVariations(t *testing.T) {
	t.Run("no constant term", func(t *testing.T) {
		// Without a and b the original spelling binds p = 1.5 (s = -2): see b15Row.
		b15Row(t, "x^(-3-2*p)*(d+e*x^2)^p*arctan(c*x)",
			"-1/2*c*x^(-1-2*p)*(d+e*x^2)^p*AppellF1(1/2*(-1-2*p),1,-1-p,1/2*(1-2*p),-c^2*x^2,-e*x^2/d)/((1+3*p+2*p^2)*(1+e*x^2/d)^p)-1/2*(d+e*x^2)^(1+p)*arctan(c*x)/(d*(1+p)*x^(2*(1+p)))", false)
	})
	t.Run("scaled arctan", func(t *testing.T) {
		b15Row(t, "x^(-3-2*p)*(d+e*x^2)^p*b*arctan(c*x)",
			"-1/2*b*c*x^(-1-2*p)*(d+e*x^2)^p*AppellF1(1/2*(-1-2*p),1,-1-p,1/2*(1-2*p),-c^2*x^2,-e*x^2/d)/((1+3*p+2*p^2)*(1+e*x^2/d)^p)-1/2*b*(d+e*x^2)^(1+p)*arctan(c*x)/(d*(1+p)*x^(2*(1+p)))", true)
	})
	t.Run("second exponent pair", func(t *testing.T) {
		// m = -1-2*p, p -> p-1: (m+1)/2 + (p-1) + 1 = -p + p = 0.
		b15Row(t, "x^(-1-2*p)*(d+e*x^2)^(p-1)*(a+b*arctan(c*x))",
			"-(d+e*x^2)^p*(a+b*arctan(c*x))/(2*d*p*x^(2*p))+b*c*x^(1-2*p)*(d+e*x^2)^p*AppellF1(1/2*(1-2*p),-p,1,1/2*(3-2*p),-e*x^2/d,-c^2*x^2)/(2*d*p*(1-2*p)*(1+e*x^2/d)^p)", true)
	})
}

func TestAppellByPartsWFamilies(t *testing.T) {
	params := map[string]float64{"a": 1.2, "b": -0.6, "c": 0.8, "d": 1.5, "f": 0.7, "p": 0.3}
	base := func(x float64) float64 { return math.Pow(x, -3.6) * math.Pow(1.5+0.7*x*x, 0.3) }
	cases := []struct {
		integrand string
		f         func(x float64) float64
	}{
		{"x^(-3-2*p)*(d+f*x^2)^p*(a+b*arctan(c*x))", func(x float64) float64 { return base(x) * (1.2 - 0.6*math.Atan(0.8*x)) }},
		{"x^(-3-2*p)*(d+f*x^2)^p*arccot(c*x)", func(x float64) float64 { return base(x) * (math.Pi/2 - math.Atan(0.8*x)) }},
		{"x^(-3-2*p)*(d+f*x^2)^p*arcsin(c*x)", func(x float64) float64 { return base(x) * math.Asin(0.8*x) }},
		{"x^(-3-2*p)*(d+f*x^2)^p*(a+b*arccos(c*x))", func(x float64) float64 { return base(x) * (1.2 - 0.6*math.Acos(0.8*x)) }},
		{"x^(-3-2*p)*(d+f*x^2)^p*arcsinh(c*x)", func(x float64) float64 { return base(x) * math.Asinh(0.8*x) }},
		{"2*x^(-3-2*p)*(d+f*x^2)^p*(a-b*arctan(c*x)/3)", func(x float64) float64 { return 2 * base(x) * (1.2 + 0.2*math.Atan(0.8*x)) }},
		{"(a+b*arctan(c*x))/(x^(3+2*p)*(d+f*x^2)^(-p))", func(x float64) float64 { return base(x) * (1.2 - 0.6*math.Atan(0.8*x)) }},
	}
	for _, tc := range cases {
		t.Run(tc.integrand, func(t *testing.T) {
			answer, _, ver, ok := appellByPartsAnswer(mustParseExpr(t, tc.integrand), "x")
			if !ok || ver == nil || !ver.Certifies() {
				t.Fatalf("the by-parts route declined %q", tc.integrand)
			}
			b15CertifyAndTamper(t, tc.integrand, answer)
			b15DefiniteIntegralAgrees(t, tc.integrand, answer, params, tc.f, 0.3, 0.9)
		})
	}
}

// A rational exponent pair with (m+1)/2 + p + 1 = 0 is answered by the same theorem.
func TestAppellByPartsRationalExponents(t *testing.T) {
	integrand := "x^(-5/2)*(d+f*x^2)^(-1/4)*(a+b*arctan(c*x))"
	answer, _, ver, ok := appellByPartsAnswer(mustParseExpr(t, integrand), "x")
	if !ok || ver == nil || !ver.Certifies() {
		t.Fatalf("the by-parts route declined %q", integrand)
	}
	b15CertifyAndTamper(t, integrand, answer)
	b15DefiniteIntegralAgrees(t, integrand, answer,
		map[string]float64{"a": 1.2, "b": -0.6, "c": 0.8, "d": 1.5, "f": 0.7},
		func(x float64) float64 {
			return math.Pow(x, -2.5) * math.Pow(1.5+0.7*x*x, -0.25) * (1.2 - 0.6*math.Atan(0.8*x))
		}, 0.3, 0.9)
}

func TestAppellByPartsDeclines(t *testing.T) {
	for _, tc := range []struct{ integrand, why string }{
		{"x^(-2-2*p)*(d+e*x^2)^p*arctan(c*x)", "(m+1)/2 + p + 1 = 1/2, not 0"},
		{"x^(-3-2*p)*(d+e*x^2)^p", "no inverse circular call"},
		{"x^(-3-2*p)*(d+e*x^2)^p*arctan(c*x^2)", "w' is not a binomial in x^2 of this shape"},
		{"x^(-3-2*p)*(d+e*x^2)^p*arctan(c*x)^2", "w to the second power"},
		{"x^(-3-2*p)*(d+e*x^2)^p*(a*x+b*arctan(c*x))", "A depends on x"},
		{"x^(-3-2*p)*(d+e*x^2)^p*(arctan(c*x)+arcsin(c*x))", "two different inverse calls"},
		{"x^(-3-2*p)*(d+e*x^2)^p*(f+g*x)^q*arctan(c*x)", "F is not a single binomial product"},
		{"x^(-4-3*p)*(d+e*x^3)^p*arctan(c*x)", "identity holds but n = 3: the remainder is not a product of binomials in one power"},
		{"x^(-3-2*p)*(d+e*x^2)^p/arctan(c*x)", "w in a denominator"},
	} {
		t.Run(tc.integrand, func(t *testing.T) {
			if answer, _, _, ok := appellByPartsAnswer(mustParseExpr(t, tc.integrand), "x"); ok {
				t.Fatalf("must decline (%s), got %s", tc.why, answer)
			}
		})
	}
}

// The route is a post-failure fallback of the pipeline: a nested structural sub-integration is
// never answered by it, and an elementary integrand keeps its elementary answer.
func TestAppellByPartsIsAFallbackOnly(t *testing.T) {
	nested := b15Options()
	nested.nestedWork = true
	if out, ok := appellByPartsFallbackOutcome(b15RowIntegrand, "x", nil, nested, nil); ok {
		t.Fatalf("a nested sub-integration must not be answered by the by-parts route: %+v", out)
	}
	got, err := IntegrateStringWithParams("x*arctan(x)", "x", nil)
	if err != nil || strings.Contains(got, "AppellF1") {
		t.Fatalf("x*arctan(x) = %q (%v), want the elementary answer", got, err)
	}
}
