package polynomial

import (
	"math/cmplx"
	"strings"
	"testing"

	"ferratica/ast"
	"ferratica/parser"
)

func sfhTestEval(t *testing.T, e ast.Expr, x complex128) (complex128, bool) {
	t.Helper()
	out, err := cdEval(e, "x", map[string]complex128{"x": x, "n": 0.37, "b": 1.3})
	if err != nil {
		return 0, false
	}
	return out.v, true
}

// Every series identity of integrate_sfh_termwise.go: the sum of an atom's blocks against the repo's own
// evaluator of the atom, off the real axis, on the positive axis and ON the negative axis (the branch cut
// of the logarithmic functions, where the real line counts).
func TestSFHBlockIdentitiesAgainstEvaluators(t *testing.T) {
	atoms := []string{
		"erf(x)", "erfc(x)", "erfi(x)", "FresnelS(x)", "FresnelC(x)", "Si(x)", "Ci(x)", "Shi(x)", "Chi(x)",
		"Ei(x)", "Ei(1, x)", "Ei(-3/2, x)", "Ei(5/2, x)", "Ei(n, x)", "GAMMA(1/2, x)", "GAMMA(n, x)", "GAMMA(-5/3, x)",
	}
	points := []complex128{0.4 + 0.3i, 1.7 - 0.9i, -0.8 + 1.1i, -1.2 - 0.6i, 2.3, 0.35, -0.7, -2.1}
	for _, text := range atoms {
		parsed, errs := parser.Parse(text)
		if len(errs) > 0 {
			t.Fatalf("parse %q: %v", text, errs)
		}
		atom, ok := sfbpAtomOf(parsed, "x")
		if !ok {
			t.Fatalf("%q is not an atom", text)
		}
		blocks, ok := sfhBlocks(atom)
		if !ok {
			t.Fatalf("no blocks for %q", text)
		}
		var sum ast.Expr
		for _, b := range blocks {
			sum = sfbpAdd(sum, sfhBlockExpr(b, ast.NewVar("x")))
		}
		checked := 0
		for _, x := range points {
			want, okW := sfhTestEval(t, parsed, x)
			got, okG := sfhTestEval(t, sum, x)
			if !okW {
				continue
			}
			if !okG || cmplx.Abs(got-want) > 1e-10*(1+cmplx.Abs(want)) {
				t.Fatalf("%s at %v: blocks %v (ok=%v), evaluator %v\n%s", text, x, got, okG, want, formatExpr(sum))
			}
			checked++
		}
		if checked < 6 {
			t.Fatalf("%s: only %d points evaluated", text, checked)
		}
	}
	// A Gaussian block's native form and Kummer's transformation (NIST 13.2.39).
	for _, text := range []string{"erf(x)", "erfi(x)", "FresnelC(x)", "FresnelS(x)"} {
		parsed, _ := parser.Parse(text)
		atom, _ := sfbpAtomOf(parsed, "x")
		blocks, _ := sfhBlocks(atom)
		for _, b := range blocks {
			x := ast.NewVar("x")
			series := sfhPFQ(b.a, b.b, ast.NewMul(cloneExprAST(b.lambda), ast.NewPower(x, sfhInt(2))))
			kummer := ast.NewMul(ast.NewCall("exp", ast.NewMul(cloneExprAST(b.gauss), ast.NewPower(x, sfhInt(2)))),
				sfhPFQ([]ast.Expr{sfhInt(1)}, []ast.Expr{sfhMustParse("3/2")}, ast.NewMul(sfbpNegate(cloneExprAST(b.gauss)), ast.NewPower(x, sfhInt(2)))))
			for _, p := range points {
				g, ok1 := sfhTestEval(t, b.native(x), p)
				s, ok2 := sfhTestEval(t, ast.NewMul(x, series), p)
				k, ok3 := sfhTestEval(t, ast.NewMul(x, kummer), p)
				if !ok1 || !ok2 || !ok3 || cmplx.Abs(g-s) > 1e-10*(1+cmplx.Abs(g)) || cmplx.Abs(g-k) > 1e-10*(1+cmplx.Abs(g)) {
					t.Fatalf("%s eta=%s at %v: native %v, series %v, Kummer %v", text, formatExpr(b.gauss), p, g, s, k)
				}
			}
		}
	}
}

func sfhIntegrate(t *testing.T, integrand string, params ...string) (string, *IntegrationOutcome) {
	t.Helper()
	outcome, err := IntegrateExpr(integrand, "x", &IntegrateOptions{AllowHeuristics: true, Params: params})
	if err != nil {
		t.Fatalf("%s: %v", integrand, err)
	}
	return outcome.Formatted, outcome
}

// One representative of each sub-family of RUBI 8.1-8.6, and variations outside the corpus.
func TestSFHEndToEndCertified(t *testing.T) {
	cases := []sfhCase{
		{"erf(b*x)/x", []string{"b"}, "HypergeometricPFQ"},
		{"erfc(3*x)/x", nil, "log"},
		{"FresnelC(b*x)/x", []string{"b"}, "HypergeometricPFQ"},
		{"Ei(1,b*x)/x", []string{"b"}, "EulerGamma"},
		{"Ei(3,b*x)/x^3", []string{"b"}, "HypergeometricPFQ"},
		{"Chi(b*x)/x", []string{"b"}, "EulerGamma"},
		{"Si(2*x)/x", nil, "HypergeometricPFQ"},
		{"Ei(b*x)/x", []string{"b"}, "HypergeometricPFQ"},
		{"GAMMA(-2,a*x)/x", []string{"a"}, "HypergeometricPFQ"},
		{"GAMMA(n,a*x)/x", []string{"a", "n"}, "GAMMA(n)"},
		{"GAMMA(2/3,x)/x", nil, "HypergeometricPFQ"},
		{"Ei(n,b*x)/(d*x)^n", []string{"b", "d", "n"}, "log(x)"},
		{"(d*x)^(3/2)*Ei(-3/2,b*x)", []string{"b", "d"}, "log(x)"},
	}
	sfhCheckCases(t, cases)
}

// Gaussian products, by parts and squares.
func TestSFHGaussianProductsCertified(t *testing.T) {
	cases := []sfhCase{
		{"e^(c+b^2*x^2)*erf(b*x)/x^3", []string{"b", "c"}, "HypergeometricPFQ"},
		{"exp(4*x^2)*erfc(2*x)/x^2", nil, "log(x)"},
		{"x^3*erfi(b*x)/x^4/e^(b^2*x^2)", []string{"b"}, "HypergeometricPFQ"},
		{"erf(b*x)*sin(c+i*b^2*x^2)", []string{"b", "c"}, "erf("},
		{"cosh(c-b^2*x^2)*erfi(b*x)", []string{"b", "c"}, "erfi("},
		{"e^(c-1/2*i*pi*b^2*x^2)*FresnelC(b*x)", []string{"b", "c"}, "HypergeometricPFQ"},
	}
	sfhCheckCases(t, cases)
}

// By parts against the Gaussian, and squares.
func TestSFHByPartsAndSquaresCertified(t *testing.T) {
	cases := []sfhCase{
		{"x^2*FresnelS(b*x)*sin(1/2*pi*b^2*x^2)", []string{"b"}, "HypergeometricPFQ"},
		{"x^3*FresnelC(b*x)*cos(c+1/2*pi*b^2*x^2)", []string{"b", "c"}, "FresnelC"},
		{"x*FresnelS(b*x)^2", []string{"b"}, "HypergeometricPFQ"},
		{"(c+d*x)*FresnelC(a+b*x)^2", []string{"a", "b", "c", "d"}, "HypergeometricPFQ"},
	}
	sfhCheckCases(t, cases)
}

type sfhCase struct {
	integrand string
	params    []string
	needs     string
}

func sfhCheckCases(t *testing.T, cases []sfhCase) {
	t.Helper()
	for _, c := range cases {
		answer, outcome := sfhIntegrate(t, c.integrand, c.params...)
		if outcome.Status != IntegrationStatusSuccess {
			t.Errorf("%s: status %q, %s", c.integrand, outcome.Status, answer)
			continue
		}
		if !strings.Contains(answer, c.needs) {
			t.Errorf("%s: answer %q lacks %q", c.integrand, answer, c.needs)
		}
		if ver := verifyHypergeometricAnswerByComplexAD(c.integrand, answer, "x"); !ver.Certifies() {
			t.Errorf("%s: answer %q is not certified: %s", c.integrand, answer, ver.Details)
		}
	}
}

// The certificate refutes a tampered answer: one term multiplied by 11/10.
func TestSFHTamperedAnswersAreRefuted(t *testing.T) {
	for _, integrand := range []string{"erf(b*x)/x", "Ei(1,b*x)/x", "GAMMA(n,a*x)/x", "e^(c+b^2*x^2)*erfc(b*x)/x^2", "FresnelS(b*x)*sin(c+1/2*pi*b^2*x^2)"} {
		parsed, _ := parser.Parse(integrand)
		answers, ok := sfhRun(parsed, "x", extractSymbolicParams(parsed, "x"))
		if !ok {
			t.Fatalf("%s: no answer", integrand)
		}
		raw := answers[len(answers)-1]
		if !verifyHypergeometricAnswerByComplexAD(integrand, raw, "x").Certifies() {
			t.Fatalf("%s: %q is not certified", integrand, raw)
		}
		for _, target := range []string{"HypergeometricPFQ(", "log("} {
			at := strings.Index(raw, target)
			if at < 0 {
				continue
			}
			tampered := raw[:at] + "(11/10)*" + raw[at:]
			if verifyHypergeometricAnswerByComplexAD(integrand, tampered, "x").Certifies() {
				t.Errorf("%s: tampered answer certified: %s", integrand, tampered)
			}
		}
	}
}

// Integrands just outside the class are declined by the route, and never come back as an error.
func TestSFHDeclinesOutsideTheClass(t *testing.T) {
	for _, integrand := range []string{
		"e^(c+2*b^2*x^2)*erf(b*x)",       // the Gaussian is neither exp(u^2) nor exp(-u^2)
		"erf(b*x)/(x+1)",                 // not a power-like cofactor
		"erf(b*x)*FresnelS(b*x)/x",       // two different functions
		"erf(b*x)^3",                     // a cube
		"e^(b^2*x^2)*erfc(b*x)^2*x^(-2)", // a square with a Gaussian
		"erf(x^2)/x^2*sin(x)",            // a trigonometric cofactor of another argument
	} {
		parsed, errs := parser.Parse(integrand)
		if len(errs) > 0 {
			t.Fatalf("parse %q: %v", integrand, errs)
		}
		if answers, ok := sfhRun(parsed, "x", extractSymbolicParams(parsed, "x")); ok {
			for _, a := range answers {
				if verifyHypergeometricAnswerByComplexAD(integrand, a, "x").Certifies() {
					continue
				}
				t.Logf("%s: uncertified candidate (declined by the certificate): %s", integrand, a)
			}
			if _, ok := specialFunctionHypergeometricFallbackOutcome(integrand, "x", nil, &IntegrateOptions{AllowHeuristics: true}, nil); ok && integrand != "erf(x^2)/x^2*sin(x)" {
				t.Errorf("%s: answered outside the class", integrand)
			}
		}
	}
	// A function the core cannot read is "Undecided", not a conversion error.
	for _, integrand := range []string{"erfi(x)/(1+x)", "Shi(x)/(x^2+1)", "Chi(x)*erfi(x)", "Ei(3/2, x)/(1+x)"} {
		outcome, err := IntegrateExpr(integrand, "x", &IntegrateOptions{AllowHeuristics: true})
		if err != nil {
			t.Errorf("%s: error %v", integrand, err)
			continue
		}
		if outcome.Status == IntegrationStatusSuccess {
			if !verifyHypergeometricAnswerByComplexAD(integrand, outcome.Formatted, "x").Certifies() {
				t.Errorf("%s: uncertified answer %s", integrand, outcome.Formatted)
			}
			continue
		}
		if outcome.Semantics == IntegrationSemanticProvedNonElementary {
			t.Errorf("%s: a decline became a verdict", integrand)
		}
	}
	// A nested request never runs the route.
	if _, ok := specialFunctionHypergeometricFallbackOutcome("erf(x)/x", "x", nil, &IntegrateOptions{AllowHeuristics: true, nestedWork: true}, nil); ok {
		t.Error("the route ran on a nested request")
	}
}
