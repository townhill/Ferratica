package polynomial

import (
	"os"
	"regexp"
	"strings"
	"testing"

	"ferratica/ast"
	"ferratica/parser"
)

// eulerName matches the parameter e as a whole word.
var eulerName = regexp.MustCompile(`\be\b`)

// RUBI 1.2.1.2 lines 929-939: (2+e*x)^(k/2)*(12-3*e^2*x^2)^(+-1/4) are the numeric integrals
// (2+u)^(k/2)*(12-3*u^2)^(+-1/4) at u = e*x. The exact core answers the image and declined the
// parametric original (the Puiseux residues at infinity over Q(e)); the affine descent pushes the
// image's answer forward (Ferratica-uzrxh). Every answer is certified by the harness's
// complex-AD comparison and a 1% tampering is rejected.
func TestParameterAffineDescentFourthRootFamily(t *testing.T) {
	rows := []string{
		"(2+e*x)^(1/2)*(12-3*e^2*x^2)^(1/4)",
		"(12-3*e^2*x^2)^(1/4)/(2+e*x)^(1/2)",
		"(12-3*e^2*x^2)^(1/4)/(2+e*x)^(3/2)",
		"(2+e*x)^(5/2)/(12-3*e^2*x^2)^(1/4)",
		"(2+e*x)^(3/2)/(12-3*e^2*x^2)^(1/4)",
		"(2+e*x)^(1/2)/(12-3*e^2*x^2)^(1/4)",
		"1/((2+e*x)^(1/2)*(12-3*e^2*x^2)^(1/4))",
		// Variations: another parameter name, a shift (mu != 0) and a scaled linear factor.
		"(2+f*x)^(1/2)*(12-3*f^2*x^2)^(1/4)",
		"(3+2*e*x)^(1/2)*(27-12*e^2*x^2)^(1/4)",
	}
	for _, integrand := range rows {
		params := collectFreeParams(mustParseForTest(t, integrand), "x")
		got, err := IntegrateStringWithParams(integrand, "x", params)
		if err != nil {
			t.Fatalf("%s: %v", integrand, err)
		}
		if IsNoElementaryAnswerOutput(got) {
			t.Fatalf("%s: no answer: %s", integrand, got)
		}
		if !RubiResultEquivalent(integrand, "x", got, "0") {
			t.Fatalf("%s: answer not certified: %s", integrand, got)
		}
		if RubiResultEquivalent(integrand, "x", "(101/100)*("+got+")", "0") {
			t.Fatalf("%s: tampered answer must not certify", integrand)
		}
	}
}

// The substitution search: lambda = 1/e, mu = 0 and kappa = 1 for the fourth-root family (no unit);
// completing the square supplies mu, and a radicand whose image needs a constant reports it.
func TestParameterAffineDescentSubstitutionSearch(t *testing.T) {
	e := mustParseForTest(t, "(2+e*x)^(1/2)*(12-3*e^2*x^2)^(1/4)")
	rads, ok := collectAffineDescentRadicands(e, "x")
	if !ok || len(rads) != 2 {
		t.Fatalf("radicands: ok=%v n=%d", ok, len(rads))
	}
	cand, ok := chooseAffineDescent(rads, nil, "u")
	if !ok || cand.units != 0 || cand.lambda.String() != "1 / e" || !cand.mu.IsZero() {
		t.Fatalf("candidate: ok=%v %+v", ok, cand)
	}
	if cand.images[0].String() != "u + 2" || cand.images[1].String() != "-3*u^2 + 12" {
		t.Fatalf("images: %s, %s", cand.images[0], cand.images[1])
	}

	e = mustParseForTest(t, "1/((d+e*x)*(d^2+3*e^2*x^2)^(1/3))")
	rads, ok = collectAffineDescentRadicands(e, "x")
	if !ok || len(rads) != 1 {
		t.Fatalf("radicands: ok=%v n=%d", ok, len(rads))
	}
	cand, ok = chooseAffineDescent(rads, nil, "u")
	if !ok || cand.units != 1 || cand.kappas[0].IsOne() || !affineDescentRationalCoefficients(cand.images[0]) {
		t.Fatalf("candidate with a constant: ok=%v %+v", ok, cand)
	}

	// A shifted family: sqrt(e*x+d)*(12-3*(e*x+d)^2)^(1/4) is the fourth-root family at u = e*x+d,
	// so mu = -d/e (completing the square of the quadratic) and lambda = 1/e give kappa = 1 twice.
	e = mustParseForTest(t, "sqrt(e*x+d)*(12-3*(e*x+d)^2)^(1/4)")
	rads, ok = collectAffineDescentRadicands(e, "x")
	if !ok || len(rads) != 2 {
		t.Fatalf("radicands: ok=%v n=%d", ok, len(rads))
	}
	if cand, ok = chooseAffineDescent(rads, nil, "u"); !ok || cand.mu.IsZero() || cand.units != 0 || cand.lambda.String() != "1 / e" {
		t.Fatalf("shifted candidate: ok=%v lambda=%v mu=%v units=%d", ok, cand.lambda, cand.mu, cand.units)
	}
}

// Declines: parameter-free radicands (nothing to descend), a transcendental function of x, a
// radicand of degree 3, and a nested radical.
func TestParameterAffineDescentDeclines(t *testing.T) {
	opts := DefaultIntegrateOptions()
	for _, in := range []string{
		"(2+3*x)^(1/2)*(12-27*x^2)^(1/4)",
		"exp(x)*sqrt(2+e*x)",
		"sqrt(e*x^3+1)",
		"sqrt(1+sqrt(e*x+2))",
		"(d+e*x)^2",
	} {
		expr := mustParseForTest(t, in)
		opts.Params = collectFreeParams(expr, "x")
		if res, ok := tryIntegrateParameterAffineDescent(expr, "x", opts); ok {
			t.Fatalf("%s: expected a decline, got %s", in, res)
		}
	}
	// rationalSquareScale certifies by multiplying back and declines a non-square odd part. (The
	// builder reads a bare e as Euler's number even when declared, which is why IntegrateExpr aliases
	// a declared e; the helper is exercised with f here.)
	fb := NewFieldBuilderWithParams("x", []string{"f"})
	r, err := fb.BuildNormalized(mustParseForTest(t, "-3*f^2"))
	if err != nil {
		t.Fatal(err)
	}
	m, c, ok := rationalSquareScale(r)
	if !ok || c.String() != "-3/1" || strings.TrimSpace(m.String()) != "f" {
		t.Fatalf("rationalSquareScale(-3*f^2) = %v, %v, %v", m, c, ok)
	}
	r, err = fb.BuildNormalized(mustParseForTest(t, "f"))
	if err != nil {
		t.Fatal(err)
	}
	if _, _, ok := rationalSquareScale(r); ok {
		t.Fatalf("f is not a rational multiple of a square")
	}
}

func mustParseForTest(t *testing.T, s string) ast.Expr {
	t.Helper()
	e, errs := parser.Parse(s)
	if len(errs) > 0 || e == nil {
		t.Fatalf("parse %q: %v", s, errs)
	}
	return e
}

// RUBI 1.2.1.2 line 2227, 1/((d+e*x)^2*(a+b*x+c*x^2)^5): a rational integrand whose exact-core answer
// over five parameters is several megabytes and times out the harness's two-minute verification.
// At |m| >= affineDescentMinIntegerQuadraticPower the quadratic is collected like a radicand, the
// image 1/(u^2*(K1+K2*u+K3*u^2)^5) is integrated over three fresh parameters and specialised back
// (Ferratica-uzrxh). The lower powers keep the exact core's path, and so does a NUMERATOR
// linear factor, (d+e*x)^5/(a+b*x+c*x^2)^5: the pre-core hook fires only beside a parametric linear
// pole (TestParameterAffineDescentPreCoreShapeRequiresPole), and the core answers that row itself.
func TestParameterAffineDescentIntegerQuadraticPowers(t *testing.T) {
	params := []string{"a", "b", "c", "d", "e"}
	numerator := "(d+e*x)^5/(a+b*x+c*x^2)^5"
	out, err := IntegrateExpr(numerator, "x", &IntegrateOptions{Params: params, AllowSplit: true, AllowHeuristics: true, Verify: true})
	if err != nil || out == nil {
		t.Fatalf("%s: %v", numerator, err)
	}
	if out.Certificate == nil || out.Certificate.Method == "parameter-affine-descent" {
		t.Fatalf("%s: a numerator linear factor is the core's own case, got %+v", numerator, out.Certificate)
	}
	if IsNoElementaryAnswerOutput(out.Formatted) || verifyAntiderivativeNumericVerdict(numerator, out.Formatted, "x", params) != numericDerivativePass {
		t.Fatalf("%s: the core must answer, got %s", numerator, out.Formatted)
	}
	for _, integrand := range []string{"1/((d+e*x)^2*(a+b*x+c*x^2)^5)", "1/((d+e*x)^3*(a+b*x+c*x^2)^4)"} {
		out, err := IntegrateExpr(integrand, "x", &IntegrateOptions{Params: params, AllowSplit: true, AllowHeuristics: true, Verify: true})
		if err != nil || out == nil {
			t.Fatalf("%s: %v", integrand, err)
		}
		if out.Certificate == nil || out.Certificate.Method != "parameter-affine-descent" {
			t.Fatalf("%s: expected the descent, got %+v", integrand, out.Certificate)
		}
		got := out.Formatted
		if len(got) > 200000 {
			t.Fatalf("%s: answer still huge (%d chars)", integrand, len(got))
		}
		if v := verifyAntiderivativeNumericVerdict(integrand, got, "x", params); v != numericDerivativePass {
			t.Fatalf("%s: numeric verdict %v", integrand, v)
		}
		if !RubiResultEquivalent(integrand, "x", got, "0") {
			t.Fatalf("%s: answer not certified by the harness", integrand)
		}
		if RubiResultEquivalent(integrand, "x", "(101/100)*("+got+")", "0") {
			t.Fatalf("%s: tampered answer must not certify", integrand)
		}
	}
	// Below the threshold the quadratic is not collected and the route declines (the core answers).
	expr := mustParseForTest(t, "1/((d+e*x)^2*(a+b*x+c*x^2)^3)")
	rads, ok := collectAffineDescentRadicands(expr, "x")
	if !ok || len(rads) != 0 {
		t.Fatalf("a cubic power must not be collected: ok=%v n=%d", ok, len(rads))
	}
}

// The pre-core hook fires only beside a parametric linear POLE. A numerator linear factor,
// (b1+c1*x)/(a+2*b*x+c*x^2)^4 (TestParametricQuadraticPowerIntegrals) or the Ostrogradsky
// remainder the imaginary-poles route integrates through the pipeline, is the core's and the
// Ostrogradsky route's own case, and their presentation is what the re-parsing callers read:
// with the descent in front of them the imaginary-poles route received a pushed-forward root
// sum for x/((1+x^2)*(a+b*x+c*x^2)^(3/2)) and declined (TestQuadraticRadicalImaginaryPoles).
func TestParameterAffineDescentPreCoreShapeRequiresPole(t *testing.T) {
	for _, tc := range []struct {
		in   string
		want bool
	}{
		{"1/((d+e*x)^2*(a+b*x+c*x^2)^5)", true},
		{"(a+b*x+c*x^2)^(3/2)/(d+e*x)^6", true},
		{"(d+e*x)^(-3)*sqrt(a+b*x+c*x^2)", true},
		{"sqrt(a+b*x+c*x^2)*(d+e*x)^(-1)", true},
		{"(b1+c1*x)/(a+2*b*x+c*x^2)^4", false},
		{"(d+e*x)^3*(a+b*x+c*x^2)^(5/2)", false},
		{"-(a*b + (a-c)*c*x)/(((a-c)^2+b^2)*(a+b*x+c*x^2)*sqrt(a+b*x+c*x^2))", false},
		{"x/((1+x^2)*(a+b*x+c*x^2)^(3/2))", false},
	} {
		expr := mustParseForTest(t, tc.in)
		if got := affineDescentPreCoreShape(expr, "x"); got != tc.want {
			t.Fatalf("affineDescentPreCoreShape(%s) = %v, want %v", tc.in, got, tc.want)
		}
	}
	// The last-resort search still sees every parametric linear factor as a shift candidate.
	expr := mustParseForTest(t, "(d+e*x)^3*(a+b*x+c*x^2)^(5/2)")
	if got := collectAffineDescentLinearFactors(expr, "x", false); len(got) != 1 {
		t.Fatalf("expected the numerator factor d+e*x among the shift candidates, got %d", len(got))
	}
	if got := collectAffineDescentLinearFactors(expr, "x", true); len(got) != 0 {
		t.Fatalf("expected no linear pole, got %d", len(got))
	}
}

// A pushed-forward root sum is a top-level sum of a plain part and blocks, with the chain-rule
// factor folded into each block's coefficient, never factor*(... + Σ ...): the complex-AD verifier
// of rootsum_complex_derivative_test.go (and any reader that lifts blocks out of the text) drops a
// factor around a block, and the correct m = 4 answer of TestParametricQuadraticPowerIntegrals was
// reported wrong by it (relative error 4e2) while the rendered evaluator read it as a Match.
func TestDistributeFactorOverRootSums(t *testing.T) {
	// 2*(x/2 + Σ 1/(2z) log(x-z)) = x + 2*arctan(x) is an antiderivative of 1 + 2/(1+x^2).
	answer := "x/2 + Σ_{z: z^2 + 1 = 0} (1/(2*z))*log(x - z)"
	got, ok := distributeFactorOverRootSums("2", answer)
	if !ok {
		t.Fatal("distributeFactorOverRootSums declined")
	}
	if strings.HasPrefix(got, "(2)*(") && strings.Contains(got[len("(2)*("):], "Σ_{") && !strings.Contains(got, ") + Σ_{") {
		t.Fatalf("the factor must not wrap the block: %s", got)
	}
	if got != "(2)*(x/2) + Σ_{z: z^2 + 1 = 0} (2)*(1/(2*z))*log(x - z)" {
		t.Fatalf("the factor must be folded into the plain part and the block's coefficient, got %s", got)
	}
	xs := []float64{-1.3, -0.4, 0.25, 0.9, 2.1}
	worst, evaluated := verifyRenderedAnswerComplex(t, "1 + 2/(1+x^2)", got, "x", map[string]float64{}, xs)
	if !evaluated || worst > 1e-6 {
		t.Fatalf("distributed answer does not verify (evaluated=%v, worst=%.3e): %s", evaluated, worst, got)
	}
	if verdict := verifyRenderedRootSumNumeric("1 + 2/(1+x^2)", got, "x"); verdict != renderedMatch {
		t.Fatalf("rendered verdict %v for %s", verdict, got)
	}
	// A subtracted block keeps its sign in the coefficient; a block inside a product declines.
	got, ok = distributeFactorOverRootSums("3", "x - Σ_{z: z^2 + 1 = 0} (1/(2*z))*log(x - z)")
	if !ok || !strings.Contains(got, "(-(3))*(1/(2*z))") {
		t.Fatalf("subtracted block: ok=%v got=%s", ok, got)
	}
	if _, ok = distributeFactorOverRootSums("3", "x*(1 + Σ_{z: z^2 + 1 = 0} (1/(2*z))*log(x - z))"); ok {
		t.Fatal("a block inside a product must decline")
	}
	terms := splitTopLevelAdditiveTerms("-a*(b - c) + d/(e+f) - %s + -g")
	want := []additiveTerm{{-1, "a*(b - c) "}, {1, " d/(e+f) "}, {-1, " %s "}, {-1, "g"}} // "+ -g" is -g
	if len(terms) != len(want) {
		t.Fatalf("splitTopLevelAdditiveTerms: got %v", terms)
	}
	for i := range want {
		if terms[i] != want[i] {
			t.Fatalf("term %d: got %+v, want %+v (all: %v)", i, terms[i], want[i], terms)
		}
	}
}

// RUBI 1.2.1.3, (A+B*x)*(d+e*x)^m*(a+b*x+c*x^2)^p with m < 0 and half-integer p. The pre-core
// descent shifts the pole to the origin, and the pushed-forward answer carries constants such as
// sqrt(c/e^2). With the parameters DECLARED the image's answer is in RootSum form, so acceptance
// goes through the rendered verifier, which declined: it computed ee^2 in polar form, the result for
// ee < 0 had a rounding-size imaginary part, and every sample of the bindings with c < 0 was
// discarded as "near a branch cut". The request then fell through to the exact core and stalled
// (over 3m45s for the first row; 6 s through the descent). Each row is run with the parameters
// declared and undeclared: both must be answered by the descent, certified, and reject a 1%
// tampering.
func TestParameterAffineDescentLinearPoleDeclaredParameters(t *testing.T) {
	declared := []string{"A", "B", "a", "b", "c", "d", "e"}
	rows := []struct {
		integrand string
		slow      bool
	}{
		{"(A+B*x)/((d+e*x)^2*(a+b*x+c*x^2)^(5/2))", false},
		{"(A+B*x)/((d+e*x)^2*(a+b*x+c*x^2)^(1/2))", false},
		{"(A+B*x)*(a+b*x+c*x^2)^(1/2)/(d+e*x)^2", false},
		{"1/((d+e*x)^2*(a+b*x+c*x^2)^(5/2))", false},
		// Other exponents of the pole and of the radical; a few seconds each.
		{"(A+B*x)/((d+e*x)*(a+b*x+c*x^2)^(5/2))", true},
		{"(A+B*x)/((d+e*x)^3*(a+b*x+c*x^2)^(5/2))", true},
		{"(A+B*x)/((d+e*x)^2*(a+b*x+c*x^2)^(3/2))", true},
		{"(A+B*x)/((d+e*x)^3*(a+b*x+c*x^2)^(3/2))", true},
	}
	for _, row := range rows {
		for _, params := range [][]string{declared, nil} {
			name := row.integrand + "/undeclared"
			if params != nil {
				name = row.integrand + "/declared"
			}
			t.Run(name, func(t *testing.T) {
				if row.slow && os.Getenv("BL_SLOW_TESTS") == "" {
					t.Skip("set BL_SLOW_TESTS=1: this variation takes several seconds")
				}
				opts := DefaultIntegrateOptions()
				opts.Params = params
				out, err := IntegrateExpr(row.integrand, "x", opts)
				if err != nil {
					t.Fatalf("integrate: %v", err)
				}
				if out == nil || IsNoElementaryAnswerOutput(out.Formatted) {
					t.Fatalf("no answer: %+v", out)
				}
				if out.Certificate == nil || out.Certificate.Engine != "pre-core-affine-descent" || !out.Certificate.Verified {
					t.Fatalf("want a verified pre-core affine descent answer, got certificate %+v", out.Certificate)
				}
				// An independent check of the printed answer by complex AD. The parameter e is spelled ee
				// for it: a bare e is Euler's number to the evaluator. (The harness's RubiResultEquivalent
				// first tries a symbolic differentiation that takes minutes on these answers.)
				integrand := eulerName.ReplaceAllString(row.integrand, "ee")
				got := eulerName.ReplaceAllString(out.Formatted, "ee")
				if v := verifyRenderedAnswerNumeric(integrand, got, "x"); v != renderedMatch {
					t.Fatalf("answer not certified (%v): %s", v, got)
				}
				if v := verifyRenderedAnswerNumeric(integrand, "(101/100)*("+got+")", "x"); v == renderedMatch {
					t.Fatal("tampered answer must not certify")
				}
			})
		}
	}
}
