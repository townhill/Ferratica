package polynomial

import (
	"math/cmplx"
	"strings"
	"testing"
)

// The theorem of integrate_exp_inverse_hyperbolic_tangent.go, on the whole cut plane: off the real axis,
// on both sides of the cuts, and for |Re z| > 1 where (1+z)/(1-z) is not a positive real.
func TestExpOfArctanhIdentityOnTheCutPlane(t *testing.T) {
	for _, z := range []complex128{
		complex(0.3, 0), complex(-0.7, 0), complex(2, 0.5), complex(2, -0.5), complex(-3, 0.25), complex(-3, -0.25),
		complex(0, 4), complex(0, -4), complex(1.5, 1e-3), complex(1.5, -1e-3),
	} {
		for _, k := range []float64{1, -1, 2, 3, -3, 0.5, 5} {
			want := cmplx.Exp(complex(k, 0) * cmplx.Atanh(z))
			got := cmplx.Pow(1+z, complex(k/2, 0)) * cmplx.Pow(1-z, complex(-k/2, 0))
			if cmplx.Abs(want-got) > 1e-10*cmplx.Abs(want) {
				t.Errorf("z=%v k=%v: exp(k*atanh z) = %v, (1+z)^(k/2)*(1-z)^(-k/2) = %v", z, k, want, got)
			}
		}
	}
}

func TestRewriteExpOfInverseHyperbolicTangent(t *testing.T) {
	for _, tc := range []struct{ in, want string }{
		{"e^atanh(a*x)", "sqrt(1 + a*x)/sqrt(1 - a*x)"},
		{"exp(atanh(x))", "sqrt(1 + x)/sqrt(1 - x)"},
		{"e^(-atanh(x))", "sqrt(1 - x)/sqrt(1 + x)"},
		{"e^(2*atanh(x))", "(1 + x)/(1 - x)"},
		{"e^(atanh(x)*3)", "(1 + x)^(3/2)/(1 - x)^(3/2)"},
		{"e^(atanh(x)/2)", "(1 + x)^(1/4)/(1 - x)^(1/4)"},
		{"e^acoth(x)", "sqrt(1 + 1/x)/sqrt(1 - 1/x)"},
	} {
		got := strings.TrimSpace(formatExpr(rewriteExpOfInverseHyperbolicTangent(mustParseExpr(t, tc.in), "x")))
		if got != tc.want {
			t.Errorf("%s: got %q, want %q", tc.in, got, tc.want)
		}
	}
	// A symbolic multiple is a transcendental monomial, and other inverse functions are not in the theorem.
	for _, in := range []string{"e^(p*atanh(x))", "e^(2*(1+p)*atanh(x))", "e^asinh(x)", "e^arctan(x)", "atanh(x)", "e^atanh(2)", "e^atanh(a)", "exp(3*atanh(a))"} {
		parsed := mustParseExpr(t, in)
		want := strings.TrimSpace(formatExpr(parsed))
		if got := strings.TrimSpace(formatExpr(rewriteExpOfInverseHyperbolicTangent(parsed, "x"))); got != want {
			t.Errorf("%s: rewritten to %q", in, got)
		}
	}
}

// b17AssertCertified integrates integrand and checks the answer against it by complex AD, with the
// 1001/1000 and 11/10 copies refuted.
func b17AssertCertified(t *testing.T, integrand string, params ...string) string {
	t.Helper()
	answer, err := IntegrateStringWithParams(integrand, "x", params)
	if err != nil {
		t.Fatalf("%s: %v", integrand, err)
	}
	if isNonElementaryOutputString(answer) || strings.Contains(answer, UndecidedIntegralText) {
		t.Fatalf("%s: no answer: %s", integrand, answer)
	}
	if !RubiResultEquivalent(integrand, "x", answer, answer) {
		t.Fatalf("%s: answer is not accepted against itself: %s", integrand, answer)
	}
	if strings.Contains(answer, "Σ") {
		return answer
	}
	if v := verifyHypergeometricAnswerByComplexAD(integrand, answer, "x"); !v.Certifies() {
		t.Fatalf("%s: complex AD does not certify %s: %+v", integrand, answer, v)
	}
	for _, factor := range []string{"1001/1000", "11/10"} {
		if v := verifyHypergeometricAnswerByComplexAD(integrand, "("+factor+")*("+answer+")", "x"); v.Certifies() {
			t.Fatalf("%s: the %s control certified", integrand, factor)
		}
	}
	return answer
}

func TestExpOfArctanhRows(t *testing.T) {
	for _, integrand := range []string{
		// RUBI 7.3.4
		"e^atanh(a*x)*x^4",
		"e^atanh(a*x)/x^3",
		"1/(e^atanh(a*x)*(c-a*c*x)^2)",
		"(c-a*c*x)/e^atanh(a*x)",
		"e^atanh(a*x)*x^2/sqrt(1-a^2*x^2)",
		"e^atanh(a+b*x)*x",
		// variations: other multiples, including the even ones that are rational
		"e^(3*atanh(a*x))*x",
		"e^(2*atanh(a*x))/x",
		"e^(-2*atanh(a*x))*x^2",
		"e^(-3*atanh(x))",
		"exp(atanh(x))/(1+x)",
	} {
		integrand := integrand
		t.Run(integrand, func(t *testing.T) { b17AssertCertified(t, integrand, "a", "b", "c") })
	}
}

func TestAcothRows(t *testing.T) {
	for _, integrand := range []string{
		// RUBI 7.4.1
		"acoth(x)/(1-x^2)^3",
		"x^2*acoth(sqrt(x))",
		"acoth(1/x)",
		"acoth(x)/(1-x^2)",
		"1/((1-x^2)*acoth(x))",
		// variations: a parameter, the spelling, the exponential
		"x*acoth(a*x)",
		"arccoth(x)/x^2",
		"e^(2*acoth(x))/x",
		"e^acoth(x)",
	} {
		integrand := integrand
		t.Run(integrand, func(t *testing.T) { b17AssertCertified(t, integrand, "a") })
	}
}

func TestAcothDerivativeAndEvaluators(t *testing.T) {
	d, err := DifferentiateString("acoth(x^2)", "x")
	if err != nil {
		t.Fatal(err)
	}
	if !radicalStringIsZero("(" + d + ")-2*x/(1-x^4)") {
		t.Errorf("D(acoth(x^2)) = %s", d)
	}
	// arccoth z = arctanh(1/z), NIST Handbook 4.37.9, and it is real and finite outside [-1, 1].
	if v := verifyHypergeometricAnswerByComplexAD("1/(1-x^2)", "acoth(x)", "x"); !v.Certifies() {
		t.Errorf("complex AD: D(acoth(x)) = 1/(1-x^2) not certified: %+v", v)
	}
	if v := verifyHypergeometricAnswerByComplexAD("1/(1-x^2)", "atanh(1/x)", "x"); !v.Certifies() {
		t.Errorf("complex AD: D(atanh(1/x)) = 1/(1-x^2) not certified: %+v", v)
	}
	if v := verifyHypergeometricAnswerByComplexAD("1/(1+x^2)", "acoth(x)", "x"); v.Certifies() {
		t.Errorf("complex AD certified a wrong derivative of acoth(x)")
	}
	if !RubiResultEquivalent("acoth(x)", "x", "x*acoth(x)+1/2*log(1-x^2)", "x*acoth(x)+1/2*log(1-x^2)") {
		t.Errorf("the comparator does not read acoth")
	}
}

// Powers of b*cosh(theta)+c*sinh(theta)+K with K^2 = b^2-c^2 (RUBI 6.7.1).
func TestRotatedAmplitudePowerHyperbolicRows(t *testing.T) {
	rows := []string{
		"(b*cosh(x)+c*sinh(x)+sqrt(b^2-c^2))^(5/2)",
		"(b*cosh(x)+c*sinh(x)+sqrt(b^2-c^2))^(3/2)",
		"(b*cosh(x)+c*sinh(x)+sqrt(b^2-c^2))^(1/2)",
		"1/(b*cosh(x)+c*sinh(x)+sqrt(b^2-c^2))^(1/2)",
		"1/(b*cosh(x)+c*sinh(x)+sqrt(b^2-c^2))^(3/2)",
		"1/(b*cosh(x)+c*sinh(x)+sqrt(b^2-c^2))^(5/2)",
		"(b*cosh(x)+c*sinh(x)-sqrt(b^2-c^2))^(5/2)",
		"(b*cosh(x)+c*sinh(x)-sqrt(b^2-c^2))^(1/2)",
		"1/(b*cosh(x)+c*sinh(x)-sqrt(b^2-c^2))^(5/2)",
		"1/(b*cosh(x)+c*sinh(x)+sqrt(b^2-c^2))",
		"1/(b*cosh(x)+c*sinh(x)+sqrt(b^2-c^2))^4",
		// variations: numeric 5-3-4 and 5-4-3, K negative, a shifted scaled argument, a constant factor
		"sqrt(5*cosh(x)+3*sinh(x)+4)",
		"1/(5*cosh(2*x+1)-4*sinh(2*x+1)-3)^(3/2)",
		"-2*sqrt(5*cosh(x)+3*sinh(x)-4)",
	}
	for _, integrand := range rows {
		integrand := integrand
		t.Run(integrand, func(t *testing.T) {
			answer, ok := tryIntegrateRotatedAmplitudePowerHyperbolic(mustParseExpr(t, integrand), "x")
			if !ok {
				t.Fatalf("route declined %q", integrand)
			}
			if v := verifyHypergeometricAnswerByComplexAD(integrand, answer, "x"); !v.Certifies() {
				t.Fatalf("complex AD does not certify %q: %+v", answer, v)
			}
			for _, factor := range []string{"1001/1000", "11/10"} {
				if v := verifyHypergeometricAnswerByComplexAD(integrand, "("+factor+")*("+answer+")", "x"); v.Certifies() {
					t.Fatalf("the %s control certified", factor)
				}
			}
		})
	}
	for _, integrand := range []string{
		"sqrt(b*cosh(x)+c*sinh(x)+b)",             // K^2 != b^2-c^2
		"sqrt(5*cosh(x)+3*sinh(x)+5)",             // likewise
		"sqrt(b*cosh(x)+c*sinh(x)+sqrt(b^2+c^2))", // the circular amplitude
		"(b*cosh(x)+c*sinh(x)+sqrt(b^2-c^2))^2",   // a polynomial, the exact core's
		"sqrt(b*cosh(x)+c*sinh(2*x)+sqrt(b^2-c^2))",
	} {
		if _, ok := tryIntegrateRotatedAmplitudePowerHyperbolic(mustParseExpr(t, integrand), "x"); ok {
			t.Errorf("%q: route claimed it", integrand)
		}
	}
	// The whole request, not the route alone: the routes before it ground for minutes on these.
	b17AssertCertified(t, "(b*cosh(x)+c*sinh(x)+sqrt(b^2-c^2))^(5/2)", "b", "c")
}

// A small float64 residual is settled at 256 bits, and only a 256-bit pass replaces the float64 verdict.
func TestComplexADRechecksSmallResidualsAtHighPrecision(t *testing.T) {
	integrand := "(b*cosh(x)+c*sinh(x)+sqrt(b^2-c^2))^(5/2)"
	s := "sqrt(b*cosh(x) + c*sinh(x) - sqrt(b^2 - c^2))"
	answer := "(sqrt(b*cosh(x) + c*sinh(x) + sqrt(b^2 - c^2))*" + s + ")/(c*cosh(x) + b*sinh(x))*2*(1/5*" + s + "^5 + 4/3*sqrt(b^2 - c^2)*" + s + "^3 + 4*(b^2-c^2)*" + s + ")"
	if v := verifyHypergeometricAnswerByComplexAD(integrand, answer, "x"); !v.Certifies() {
		t.Fatalf("the correct answer was not certified: %+v", v)
	}
	for _, factor := range []string{"100001/100000", "1001/1000", "11/10"} {
		v := verifyHypergeometricAnswerByComplexAD(integrand, "("+factor+")*("+answer+")", "x")
		if v.Certifies() {
			t.Fatalf("the %s control certified: %+v", factor, v)
		}
	}
}

// exp(atanh(a)) is a constant of the integration: it is left as it is, with its own value on the cut of atanh.
func TestExpOfArctanhOfAConstantIsNotRewritten(t *testing.T) {
	for _, tc := range []struct{ integrand, want string }{
		{"x*exp(atanh(a))", "exp(atanh(a))"},
		{"x*e^(2*atanh(a))", "atanh(a)"},
	} {
		got, err := IntegrateStringWithParams(tc.integrand, "x", []string{"a"})
		if err != nil {
			t.Fatalf("%s: %v", tc.integrand, err)
		}
		if !strings.Contains(got, tc.want) {
			t.Errorf("%s: got %s, want it to keep %s", tc.integrand, got, tc.want)
		}
	}
}

// The rewrite records its domain on the outcome (see the file comment of the route).
func TestExpOfArctanhOutcomeRecordsItsDomain(t *testing.T) {
	outcome, err := IntegrateExpr("exp(atanh(x))", "x", &IntegrateOptions{AllowSplit: true, AllowHeuristics: true, Verify: true})
	if err != nil || outcome == nil {
		t.Fatalf("%v", err)
	}
	found := false
	for _, a := range outcome.Assumptions {
		found = found || a.Kind == "domain"
	}
	if !found {
		t.Errorf("no domain assumption in %+v", outcome.Assumptions)
	}
}
