package polynomial

import (
	"math/cmplx"
	"strings"
	"testing"
	"time"
)

// The principal-branch table of integrate_inverse_hyperbolic_substitution.go, on the whole cut plane: the
// radical r has the value R(theta), and arccosh needs sqrt(z-1)*sqrt(z+1), not sqrt(z^2-1), for Re z < 0.
func TestInverseHyperbolicBranchTable(t *testing.T) {
	points := []complex128{0.3 + 0.2i, -0.7 + 0.1i, -2 + 0.5i, -2 - 0.5i, 3 + 0.25i, 3 - 0.25i, 0.01 + 4i, -0.01 - 4i, -0.5 - 0.7i}
	for _, z := range points {
		sum := func(name string, got, want complex128) {
			t.Helper()
			if cmplx.Abs(got-want) > 1e-10*(1+cmplx.Abs(want)) {
				t.Errorf("z=%v %s: got %v, want %v", z, name, got, want)
			}
		}
		sum("cosh(asinh z) = sqrt(1+z^2)", cmplx.Cosh(cmplx.Asinh(z)), cmplx.Sqrt(1+z*z))
		sum("sinh(acosh z) = sqrt(z-1)*sqrt(z+1)", cmplx.Sinh(cmplx.Acosh(z)), cmplx.Sqrt(z-1)*cmplx.Sqrt(z+1))
		sum("1/cosh(atanh z) = sqrt(1-z^2)", 1/cmplx.Cosh(cmplx.Atanh(z)), cmplx.Sqrt(1-z*z))
		sum("1/cosh(acoth z) = sqrt(1-1/z^2)", 1/cmplx.Cosh(cmplx.Atanh(1/z)), cmplx.Sqrt(1-1/(z*z)))
	}
	// The single root is a different function for Re z < 0: this is why the family carries `root`.
	z := complex128(-2 + 0.5i)
	if cmplx.Abs(cmplx.Sinh(cmplx.Acosh(z))-cmplx.Sqrt(z*z-1)) < 1 {
		t.Errorf("sinh(acosh z) and sqrt(z^2-1) should differ in sign at %v", z)
	}
}

// The 256-bit kernels agree with the complex128 functions everywhere, ON the cuts too: a disagreement there let the
// 256-bit recheck overturn a correct rejection, since the two sides of a cut differ by more than rounding.
func TestBigInverseHyperbolicKernelsMatchComplex128(t *testing.T) {
	env := &rsBigEnv{}
	for _, z := range []complex128{
		0.3 + 0.2i, -2 + 0.5i, -2 - 0.5i, 3 + 0.1i, 0.01 + 0.5i, -0.01 + 3i, -0.5 - 0.7i,
		// the cuts of atanh and acosh, and the points inside (-1, 1)
		2, -2, 1.5, -1.5, 3, -3, 0.5, -0.5,
		// the cuts of asinh, on both sides of the real axis
		2i, -2i, 1.5i, -1.5i, 3i, -3i,
	} {
		bz, ok := rsBigFromComplex(z)
		if !ok {
			t.Fatal(z)
		}
		for _, tc := range []struct {
			name string
			big  func(rsBigComplex) (rsBigComplex, bool)
			want complex128
		}{
			{"asinh", env.bigAsinh, cmplx.Asinh(z)},
			{"acosh", env.bigAcosh, cmplx.Acosh(z)},
			{"atanh", env.bigAtanh, cmplx.Atanh(z)},
		} {
			v, okV := tc.big(bz)
			if !okV {
				t.Fatalf("%s(%v) not evaluated", tc.name, z)
			}
			got, okC := v.c128()
			if !okC || cmplx.Abs(got-tc.want) > 1e-12 {
				t.Errorf("%s(%v): got %v, want %v", tc.name, z, got, tc.want)
			}
		}
	}
}

// A candidate on the wrong side of a cut stays rejected: the recheck must not read atanh(2) with the other sign.
// "The right side" is the counter-clockwise one (user decision 2026-11-07, inverse_function_cuts.go): atanh(2) is
// log(3)/2 - i*pi/2 (the cut [1, inf) from below), asinh(-2*i) is -log(2+sqrt(3)) - i*pi/2 (the cut (-i*inf, -i]
// from the left), and acoth(1/2) = atanh(2). Ferratica-1n986 put the 256-bit recheck on the same
// convention as the float64 evaluators; before it (and before the float64 change, Ferratica-bmhw9) both
// read the OTHER side here, which is what this test pinned.
func TestHighPrecisionRecheckKeepsTheCutConvention(t *testing.T) {
	integrand := "1000+atanh(2)"
	if RubiResultEquivalent(integrand, "x", "(1000+log(3)/2+i*pi/2)*x+Si(1)", "(1000+atanh(2))*x") {
		t.Errorf("the wrong side of the cut was accepted")
	}
	if !RubiResultEquivalent(integrand, "x", "(1000+log(3)/2-i*pi/2)*x+Si(1)", "(1000+atanh(2))*x") {
		t.Errorf("the correct side of the cut was rejected")
	}
	for _, tc := range []struct{ integrand, wrong, right string }{
		{"1000+asinh(-2*i)", "(1000+log(2+sqrt(3))-i*pi/2)*x+Si(1)", "(1000-log(2+sqrt(3))-i*pi/2)*x+Si(1)"},
		{"1000+acoth(1/2)", "(1000+log(3)/2+i*pi/2)*x+Si(1)", "(1000+log(3)/2-i*pi/2)*x+Si(1)"},
	} {
		if RubiResultEquivalent(tc.integrand, "x", tc.wrong, "unused") {
			t.Errorf("%s: the wrong side of the cut was accepted", tc.integrand)
		}
		if !RubiResultEquivalent(tc.integrand, "x", tc.right, "unused") {
			t.Errorf("%s: the correct side of the cut was rejected", tc.integrand)
		}
	}
}

func TestRadicalStringIsZeroOverGaussian(t *testing.T) {
	for _, zero := range []string{
		"i^2+1",
		"(1+i*w)*(1-i*w)-(1+w^2)",
		"((d+i*d*w)*(f-i*f*w))/(1+w^2)-d*f",
		"(((-2)*w*i^2 - 2*w)*f*d)/(w^4 + 2*w^2 + 1)",
		"1/i+i",
		"i^4-1",
	} {
		if !radicalStringIsZeroOverGaussian(zero) {
			t.Errorf("%s should vanish", zero)
		}
	}
	for _, nonzero := range []string{"i^2-1", "1+i", "i", "(1+i*w)*(1+i*w)-(1+w^2)", "sqrt(i)", "w"} {
		if radicalStringIsZeroOverGaussian(nonzero) {
			t.Errorf("%s should not be reported as zero", nonzero)
		}
	}
}

func TestInverseHyperbolicSubstitutionRows(t *testing.T) {
	for _, integrand := range []string{
		// asinh: polynomial, reciprocal, radical of 1+c^2*x^2 with and without a unit
		"x^3*(a+b*asinh(c*x))^2",
		"x^2/(a+b*asinh(c*x))^3",
		"(d+c^2*d*x^2)^(3/2)*(a+b*asinh(c*x))/x^2",
		"(a+b*asinh(c*x))/(d+c^2*d*x^2)^(5/2)",
		"x^3*(1+c^2*x^2)^(5/2)/(a+b*asinh(c*x))^2",
		"(a+b*asinh(c+d*x))^3",
		"(c*e+d*e*x)^3/(a+b*asinh(c+d*x))^4",
		// the conjugate radical pair over Q(i)
		"(a+b*asinh(c*x))*sqrt(d+i*c*d*x)*sqrt(f-i*c*f*x)",
		"(a+b*asinh(c*x))/(sqrt(d+i*c*d*x)*sqrt(f-i*c*f*x))",
		"(a+b*asinh(c*x))^2/(sqrt(d+i*c*d*x)*sqrt(f-i*c*f*x))",
		"(a+b*asinh(c*x))*sqrt(f-i*c*f*x)/(d+i*c*d*x)^(3/2)",
		"(a+b*asinh(c*x))/((d+i*c*d*x)^(5/2)*sqrt(f-i*c*f*x))",
		// acosh, whose root is a product, and a radicand that needs the unit for Re(c*x) < 0
		"x^5/acosh(a*x)",
		"x^2/(a+b*acosh(c*x))^3",
		"(f+g*x)*(d-c^2*d*x^2)^(5/2)*(a+b*acosh(c*x))",
		"acosh(a*x)*sqrt(-1+a*x)*sqrt(1+a*x)",
		"x*acosh(a*x)^2*sqrt(a^2*x^2-1)",
		// atanh and acoth
		"x/((1-a^2*x^2)^2*atanh(a*x))",
		"1/((1-a^2*x^2)^(5/2)*atanh(a*x)^2)",
		"x^2/((1-a^2*x^2)^3*atanh(a*x)^3)",
		"1/((1-a^2*x^2)*acoth(a*x))",
	} {
		integrand := integrand
		t.Run(integrand, func(t *testing.T) {
			b17AssertCertified(t, integrand, b17ParamsOf(t, integrand)...)
		})
	}
}

func b17ParamsOf(t *testing.T, integrand string) []string {
	t.Helper()
	return extractSymbolicParams(mustParseExpr(t, integrand), "x")
}

func TestInverseHyperbolicHalfAngleRows(t *testing.T) {
	for _, integrand := range []string{
		"1/(a+b*acosh(1+d*x^2))",
		"1/(a+b*acosh(-1+d*x^2))^2",
		"1/(a+b*acosh(1+d*x^2))^3",
		"1/(a+b*asinh(i+d*x^2))",
		"1/(a+b*asinh(-i+d*x^2))^2",
		"(a+b*asinh(i+d*x^2))^2",
		"(a+b*asinh(-i+d*x^2))^3",
		"(a+b*asinh(i+d*x^2))^(1/2)",
		"(a+b*asinh(i+d*x^2))^(5/2)",
		"1/(a+b*asinh(-i+d*x^2))^(3/2)",
		"1/(a+b*asinh(-i+d*x^2))^(7/2)",
	} {
		integrand := integrand
		t.Run(integrand, func(t *testing.T) {
			answer, ver, _, ok := inverseTrigSubstitutionAnswer(integrand, "x", []string{"a", "b", "d"})
			if !ok {
				t.Fatal("route declined")
			}
			if ver != nil && !ver.Certifies() {
				t.Fatalf("not certified: %+v", ver)
			}
			if verifyRenderedAnswerNumeric(integrand, "(101/100)*("+answer+")", "x") == renderedMatch {
				t.Fatalf("the 101/100 control matched")
			}
		})
	}
	// Other constant terms have no half angle.
	for _, integrand := range []string{"1/(a+b*acosh(2+d*x^2))", "1/(a+b*asinh(1+d*x^2))", "1/(a+b*asinh(2*i+d*x^2))"} {
		if _, _, ok := inverseTrigHalfAngleAnswer(mustParseExpr(t, integrand), "x", []string{"a", "b", "d"}); ok {
			t.Errorf("%s: the half-angle mode claimed it", integrand)
		}
	}
}

func TestInverseHyperbolicByPartsRows(t *testing.T) {
	params := []string{"a", "b", "c", "d", "f"}
	for _, integrand := range []string{
		"(a+b*asinh(c*x))/(d+f*x^2)^(3/2)",
		"(a+b*asinh(c*x))/(d+f*x^2)^(5/2)",
		"(a+b*asinh(c*x))/(d+f*x^2)^(7/2)",
		"(a+b*acosh(c*x))/(d+f*x^2)^(3/2)",
		"(a+b*acosh(c*x))/(d+f*x^2)^(5/2)",
		"acosh(c*x)/(d+f*x^2)^(9/2)",
		"atanh(c*x)/(d+f*x^2)^(5/2)",
		"2*acoth(c*x)/(d+f*x^2)^(3/2)",
		// a numeric quadratic
		"asinh(x)/(2+3*x^2)^(5/2)",
	} {
		integrand := integrand
		t.Run(integrand, func(t *testing.T) {
			answer, ver, ok := inverseHyperbolicByPartsAnswer(integrand, "x", params)
			if !ok {
				t.Fatal("route declined")
			}
			if ver != nil && !ver.Certifies() {
				t.Fatalf("not certified: %+v", ver)
			}
			if strings.Contains(answer, "*0") {
				t.Errorf("the constant term is not tidied: %s", answer)
			}
			if verifyRenderedAnswerNumeric(integrand, "(101/100)*("+answer+")", "x") == renderedMatch {
				t.Fatalf("the 101/100 control matched")
			}
		})
	}
	for _, integrand := range []string{
		"asinh(c*x)/(d+f*x^2)^2",                // an integer power
		"asinh(c*x)/sqrt(d+f*x^2)",              // k = 1 has a logarithmic V
		"asinh(c*x+1)/(d+f*x^2)^(3/2)",          // not homogeneous
		"asinh(c*x)/(d+f*x+x^2)^(3/2)",          // not even
		"asinh(c*x)*acosh(c*x)/(d+f*x^2)^(3/2)", // two different calls
	} {
		if _, _, ok := inverseHyperbolicByPartsAnswer(integrand, "x", params); ok {
			t.Errorf("%s: the route claimed it", integrand)
		}
	}
}

func TestAffineHalfPowerExpRows(t *testing.T) {
	for _, integrand := range []string{
		"sqrt(a+b*x)*cosh(x)",
		"cosh(x/2)/sqrt(a+b*x)",
		"sqrt(a+b*x)*exp(-2*x)",
		"(a+b*x)^(5/2)*exp(k*x)",
		"sinh(k*x)/(a+b*x)^(3/2)",
		"sqrt(x)*sinh(2*x)",
		"3*sinh(1+2*x)/(1+x)^(5/2)",
		"exp(c+d*x)*(a+b*x)^(3/2)",
	} {
		integrand := integrand
		t.Run(integrand, func(t *testing.T) {
			answer, ver, ok := affineHalfPowerExpAnswer(integrand, "x")
			if !ok {
				t.Fatal("route declined")
			}
			if !ver.Certifies() {
				t.Fatalf("not certified: %+v", ver)
			}
			if !strings.Contains(answer, "erf") {
				t.Errorf("no error function in %s", answer)
			}
			for _, factor := range []string{"1001/1000", "11/10"} {
				if v := verifyHypergeometricAnswerByComplexAD(integrand, "("+factor+")*("+answer+")", "x"); v.Certifies() {
					t.Fatalf("the %s control certified", factor)
				}
			}
		})
	}
	for _, integrand := range []string{
		"(a+b*x)^(1/3)*exp(x)",     // not a half-integer power
		"(a+b*x)^2*exp(x)",         // the exact core's
		"sqrt(a+b*x^2)*exp(x)",     // not affine
		"sqrt(a+b*x)*exp(x^2)",     // not affine
		"sqrt(a+b*x)*cos(x)",       // Fresnel, not erf
		"sqrt(x)*sqrt(1+x)*exp(x)", // two radicals
	} {
		if _, _, ok := affineHalfPowerExpAnswer(integrand, "x"); ok {
			t.Errorf("%s: the route claimed it", integrand)
		}
	}
}

// Inverse hyperbolic functions of hyperbolic functions are s*alpha*x + K with K locally constant.
func TestInverseOfHyperbolicRows(t *testing.T) {
	for _, integrand := range []string{
		"x^4/atanh(tanh(a+b*x))^2",
		"atanh(tanh(a+b*x))^2/x^2",
		"sqrt(x)/atanh(tanh(a+b*x))",
		"1/(atanh(tanh(a+b*x))*sqrt(x))",
		"atanh(tanh(a+b*x))^(3/2)/x^(5/2)",
		"1/(x^(7/2)*atanh(tanh(a+b*x))^(5/2))",
		"x/asinh(sinh(x))",
		"x/acosh(cosh(x))",
		// variations: the other pairs, on the whole real line K differs across the poles of coth
		"x^2/atanh(coth(a+b*x))",
		"x/acoth(tanh(a+b*x))^2",
		"sqrt(x)/acoth(coth(a+b*x))",
		"x/asinh(sinh(a+b*x))^2",
	} {
		integrand := integrand
		t.Run(integrand, func(t *testing.T) {
			got, err := IntegrateStringWithParams(integrand, "x", b17ParamsOf(t, integrand))
			if err != nil {
				t.Fatal(err)
			}
			if isNonElementaryOutputString(got) || strings.Contains(got, UndecidedIntegralText) {
				t.Fatalf("no answer: %s", got)
			}
			if verifyRenderedAnswerNumeric(integrand, got, "x") == renderedMismatch {
				t.Fatalf("refuted: %s", got)
			}
			if verifyRenderedAnswerNumeric(integrand, "(101/100)*("+got+")", "x") == renderedMatch {
				t.Fatalf("the 101/100 control matched")
			}
		})
	}
	// Mixed pairs have a slope that is not locally constant.
	for _, integrand := range []string{"x/asinh(cosh(x))", "x/acosh(sinh(x))", "x/atanh(sinh(x))"} {
		if _, _, _, ok := inverseOfTrigSlope(mustParseExpr(t, strings.TrimPrefix(integrand, "x/")), "x"); ok {
			t.Errorf("%s: read as a locally constant slope", integrand)
		}
	}
}

// A float64 real-sample failure does not refute a correct high-degree answer, and nothing else gets through.
func TestRubiComparatorOverrulesFloatRealFailureOnlyWithBothCertificates(t *testing.T) {
	integrand := "(d+c^2*d*x^2)^(5/2)*(a+b*asinh(c*x))^2"
	answer, err := IntegrateStringWithParams(integrand, "x", []string{"a", "b", "c", "d"})
	if err != nil {
		t.Fatal(err)
	}
	if !RubiResultEquivalent(integrand, "x", answer, "unused") {
		t.Fatalf("a correct answer read DIFFER: %s", answer)
	}
	for _, factor := range []string{"1001/1000", "11/10"} {
		if RubiResultEquivalent(integrand, "x", "("+factor+")*("+answer+")", "unused") {
			t.Fatalf("the %s control was accepted", factor)
		}
	}
}

// The partial fractions of integrate_hyperbolic_quadratic_quotient.go, and the two closed forms it rests on.
func TestHyperbolicQuadraticQuotientRows(t *testing.T) {
	for _, integrand := range []string{
		"(d+e*sinh(x))/(a+b*sinh(x)+c*sinh(x)^2)",
		"(d+e*cosh(x))/(a+b*cosh(x)+c*cosh(x)^2)",
		// variations: a scaled shifted argument, other letters, a sign
		"(d+f*sinh(2*x+1))/(a+b*sinh(2*x+1)+c*sinh(2*x+1)^2)",
		"(d-f*cosh(3*x))/(a-b*cosh(3*x)+c*cosh(3*x)^2)",
		"(1+f*sinh(x))/(a+b*sinh(x)+sinh(x)^2)",
	} {
		integrand := integrand
		t.Run(integrand, func(t *testing.T) {
			outcome, ok := hyperbolicQuadraticQuotientPreCoreOutcome(integrand, "x", &IntegrateOptions{AllowHeuristics: true})
			if !ok {
				t.Fatal("route declined")
			}
			for _, factor := range []string{"1001/1000", "11/10"} {
				if v := verifyHypergeometricAnswerByComplexAD(integrand, "("+factor+")*("+outcome.Formatted+")", "x"); v.Certifies() {
					t.Fatalf("the %s control certified", factor)
				}
			}
		})
	}
	for _, integrand := range []string{
		"1/(a+b*sinh(x)+c*sinh(x)^2)",               // no e: answered by the core in under a second
		"sinh(x)/(a+b*sinh(x)+c*sinh(x)^2)",         // no d
		"(1+2*sinh(x))/(3+5*sinh(x)+7*sinh(x)^2)",   // numeric, the core's
		"(d+e*sinh(x))/(a+b*sinh(x))",               // not quadratic
		"(d+e*sinh(x))/(a+b*cosh(x)+c*sinh(x)^2)",   // two functions
		"(d+e*sin(x))/(a+b*sin(x)+c*sin(x)^2)",      // circular
		"(d+e*sinh(x)^2)/(a+b*sinh(x)+c*sinh(x)^2)", // numerator of degree 2
	} {
		if _, ok := hyperbolicQuadraticQuotientPreCoreOutcome(integrand, "x", &IntegrateOptions{AllowHeuristics: true}); ok {
			t.Errorf("%s: the route claimed it", integrand)
		}
	}
}

func TestVariableRootSubstitutionRows(t *testing.T) {
	for _, integrand := range []string{
		"x^2*(a+b*atanh(c*x^(3/2)))^2",
		"(a+b*atanh(c*x^(3/2)))^2/x^4",
		// variations: another inverse function, a cube root
		"x^(1/2)*(a+b*asinh(c*x^(3/2)))",
		"x^(1/3)*(a+b*atanh(c*x^(2/3)))^2",
	} {
		integrand := integrand
		t.Run(integrand, func(t *testing.T) {
			got, err := IntegrateStringWithParams(integrand, "x", []string{"a", "b", "c"})
			if err != nil {
				t.Fatal(err)
			}
			if isNonElementaryOutputString(got) || strings.Contains(got, UndecidedIntegralText) {
				t.Fatalf("no answer: %s", got)
			}
			if verifyRenderedAnswerNumeric(integrand, got, "x") != renderedMatch {
				t.Fatalf("no Match: %s", got)
			}
			if verifyRenderedAnswerNumeric(integrand, "(101/100)*("+got+")", "x") == renderedMatch {
				t.Fatalf("the 101/100 control matched")
			}
		})
	}
	for _, integrand := range []string{
		"x^2*atanh(c*x)",       // no fractional power
		"x^(1/2)*atanh(c*x)",   // not inside the call: the reparametrization's
		"x^p*atanh(c*x^(3/2))", // a symbolic exponent
	} {
		parsed := mustParseExpr(t, integrand)
		if _, _, ok := variableRootImage(parsed, "x", "s"); ok {
			t.Errorf("%s: read as a root substitution", integrand)
		}
	}
}

// e^atanh(x) next to a power of 1+x or 1-x merges into a polynomial over one radical, and a Fresnel image.
func TestExpOfArctanhFresnelRows(t *testing.T) {
	for _, integrand := range []string{
		"e^atanh(x)*x*(1+x)^(1/2)*sin(x)",
		"e^atanh(x)*(1+x)^(1/2)*sin(x)",
		"e^atanh(x)*(1-x)^(1/2)*x*sin(x)",
		"e^atanh(x)*x*(1+x)^(3/2)*sin(x)",
		"e^atanh(x)*(1+x)^(3/2)*sin(x)",
		"e^atanh(x)*(1-x)^(3/2)*x*sin(x)",
		"e^atanh(x)*(1-x)^(3/2)*sin(x)",
		"e^atanh(x)*x*sin(x)/(1+x)^(1/2)",
		// the guard the images above needed, on its own
		"x^3*sin(x)/sqrt(1-x)",
		"x^4*sin(x)/sqrt(1-x)",
		"x^5*cos(x)/sqrt(1-x)",
	} {
		integrand := integrand
		t.Run(integrand, func(t *testing.T) {
			got, err := IntegrateString(integrand, "x")
			if err != nil {
				t.Fatal(err)
			}
			if isNonElementaryOutputString(got) || strings.Contains(got, UndecidedIntegralText) {
				t.Fatalf("no answer: %s", got)
			}
			if v := verifyHypergeometricAnswerByComplexAD(integrand, got, "x"); !v.Certifies() {
				t.Fatalf("complex AD does not certify %s: %+v", got, v)
			}
			if v := verifyHypergeometricAnswerByComplexAD(integrand, "(11/10)*("+got+")", "x"); v.Certifies() {
				t.Fatalf("the 11/10 control certified")
			}
		})
	}
}

func TestMergeSameBaseFactors(t *testing.T) {
	for _, tc := range []struct{ in, want string }{
		{"sqrt(1+x)*(1+x)^(1/2)*sin(x)", "(1 + x)*sin(x)"},
		{"sqrt(1+x)/sqrt(1-x)*(1+x)^(3/2)", "(1 + x)^2/sqrt(1 - x)"},
		{"sqrt(1-x)/sqrt(1-x)*x", "x"},
		{"2*x*sqrt(x)", "2*x^(3/2)"},
	} {
		got := strings.TrimSpace(formatExpr(mergeSameBaseFactors(mustParseExpr(t, tc.in))))
		if got != tc.want {
			t.Errorf("%s: got %q, want %q", tc.in, got, tc.want)
		}
	}
}

// (A + B/x)^p next to an affine factor proportional to A*x + B carries a locally constant unit.
func TestExpOfArctanhMobiusPowerRows(t *testing.T) {
	for _, integrand := range []string{
		"e^atanh(a*x)*(c-c/(a*x))^p",
		"(c-c/(a*x))^p/e^atanh(a*x)",
		"e^(3*atanh(a*x))*(c-c/(a*x))^p",
	} {
		integrand := integrand
		t.Run(integrand, func(t *testing.T) {
			got, err := IntegrateStringWithParams(integrand, "x", []string{"a", "c", "p"})
			if err != nil {
				t.Fatal(err)
			}
			if isNonElementaryOutputString(got) || strings.Contains(got, UndecidedIntegralText) {
				t.Fatalf("no answer: %s", got)
			}
			if v := verifyHypergeometricAnswerByComplexAD(integrand, got, "x"); !v.Certifies() {
				t.Fatalf("complex AD does not certify %s: %+v", got, v)
			}
			if v := verifyHypergeometricAnswerByComplexAD(integrand, "(11/10)*("+got+")", "x"); v.Certifies() {
				t.Fatalf("the 11/10 control certified")
			}
		})
	}
}

// A symbolic numerator with one x-monomial is not a sum, however its coefficients are spelled, and splitting it must
// end: x*(1-a^2*x^2)/atanh(a*x) used to recurse past 150 s through an ever longer constant.
func TestExpandTopLevelQuotientTidiesSymbolicCoefficients(t *testing.T) {
	if _, ok := expandTopLevelQuotientOverAdd(mustParseExpr(t, "((0 + 0*(-((0 + a^2*0))) + 1*(1 - (0 + a^2*0)))*x)/atanh(a*x)"), "x"); ok {
		t.Errorf("one x-monomial with a constant coefficient was expanded as a sum")
	}
	expanded, ok := expandTopLevelQuotientOverAdd(mustParseExpr(t, "(x*(1-a^2*x^2))/atanh(a*x)"), "x")
	if !ok {
		t.Fatal("a two-monomial numerator was not expanded")
	}
	if terms := collectAddTerms(expanded); len(terms) != 2 {
		t.Errorf("want 2 terms, got %d in %s", len(terms), formatExpr(expanded))
	}
	if text := formatExpr(expanded); strings.Contains(text, "0 +") || strings.Contains(text, "*0") {
		t.Errorf("the coefficients are not tidied: %s", text)
	}
	start := time.Now()
	got, err := IntegrateStringWithParams("x*(1-a^2*x^2)/atanh(a*x)", "x", []string{"a"})
	if err != nil {
		t.Fatal(err)
	}
	if !strings.Contains(got, UndecidedIntegralText) && !isNonElementaryOutputString(got) {
		if verifyRenderedAnswerNumeric("x*(1-a^2*x^2)/atanh(a*x)", got, "x") == renderedMismatch {
			t.Errorf("refuted: %s", got)
		}
	}
	if elapsed := time.Since(start); elapsed > 120*time.Second {
		t.Errorf("took %v", elapsed)
	}
}

func TestHyperbolicAffineCompressionRows(t *testing.T) {
	for _, integrand := range []string{
		"(cosh(a+b*x)^4-sinh(a+b*x)^4)/(cosh(a+b*x)^4+sinh(a+b*x)^4)",
		"(-csch(a+b*x)^4+sech(a+b*x)^4)/(csch(a+b*x)^4+sech(a+b*x)^4)",
		// variations: a scale alone, a shift alone
		"sinh(b*x)^2/(cosh(b*x)^4+sinh(b*x)^4)",
		"1/(cosh(a+x)^4+sinh(a+x)^4)",
	} {
		integrand := integrand
		t.Run(integrand, func(t *testing.T) {
			start := time.Now()
			outcome, ok := hyperbolicAffineCompressionPreCoreOutcome(integrand, "x", &IntegrateOptions{AllowHeuristics: true, AllowSplit: true, Verify: true})
			if !ok {
				t.Fatal("route declined")
			}
			if elapsed := time.Since(start); elapsed > 60*time.Second {
				t.Errorf("took %v", elapsed)
			}
			// The certificate is about the original integrand, not the image in u.
			if outcome.Certificate == nil || !outcome.Certificate.Verified || !outcome.Certificate.Verification.Certifies() {
				t.Fatalf("no certificate against the original integrand: %+v", outcome.Certificate)
			}
			if got := verifyRenderedAnswerNumeric(integrand, outcome.Formatted, "x"); got != renderedMatch {
				t.Fatalf("%v for %s", got, outcome.Formatted)
			}
			if verifyRenderedAnswerNumeric(integrand, "(101/100)*("+outcome.Formatted+")", "x") == renderedMatch {
				t.Fatalf("the 101/100 control matched")
			}
			if v := verifyHypergeometricAnswerByComplexAD(integrand, "(101/100)*("+outcome.Formatted+")", "x"); v.Certifies() {
				t.Fatalf("the 101/100 control certified")
			}
		})
	}
	for _, integrand := range []string{
		"(cosh(x)^4-sinh(x)^4)/(cosh(x)^4+sinh(x)^4)", // no parameter to leave out
		"cosh(a+b*x)^2/(cosh(a+b*x)^2+sinh(a+b*x)^2)", // degree 2
		"c*cosh(a+b*x)/(cosh(a+b*x)^4+sinh(a+b*x)^4)", // a parameter stays in the image
		"x/(cosh(a+b*x)^4+sinh(a+b*x)^4)",             // x outside the argument
		"cosh(a+b*x)/(cosh(a+2*b*x)^4+sinh(a+b*x)^4)", // two arguments
	} {
		if _, ok := hyperbolicAffineCompressionPreCoreOutcome(integrand, "x", &IntegrateOptions{AllowHeuristics: true, AllowSplit: true, Verify: true}); ok {
			t.Errorf("%s: the route claimed it", integrand)
		}
	}
}

// erfi is a special function: an answer in it is not elementary, and may not displace a proof.
func TestErfiIsANamedSpecialFunction(t *testing.T) {
	for _, answer := range []string{"erfi(x)", "x + 2*erfi(sqrt(x))"} {
		if !containsNamedSpecialFunction(answer) {
			t.Errorf("%s: not read as a special function", answer)
		}
	}
	out := &IntegrationOutcome{Status: IntegrationStatusSuccess, Formatted: "x + erfi(x)"}
	if got := classifyIntegrationOutcomeSemantics(out); got != IntegrationSemanticCertifiedSpecialFunction {
		t.Errorf("semantics %q", got)
	}
}

// The inverse secant route reads only arcsec and arccsc as its own, and leaves other inverse calls in the cofactor.
func TestInverseCircularNameExcludesHyperbolic(t *testing.T) {
	for _, name := range []string{"asinh", "arccosh", "atanh", "acoth"} {
		if invCircularCanonicalName(name) != "" {
			t.Errorf("%s read as circular", name)
		}
		if invTrigCanonicalName(name) == "" {
			t.Errorf("%s not read at all", name)
		}
	}
}

// A numeric radicand carries the unit too where the root of F' is not its square root: sqrt(u^2-1) and
// sqrt(u-1)*sqrt(u+1) differ in sign for Re(u) < 0. These declined while their parametric twins answered.
func TestInverseHyperbolicNumericRadicandKeepsTheUnit(t *testing.T) {
	for _, integrand := range []string{
		"acosh(x)*sqrt(x^2-1)",
		"acosh(2*x)*sqrt(4*x^2-1)",
		"x*acosh(x)/sqrt(x^2-1)",
		"acosh(x)^2/sqrt(x^2-1)",
		"x*acoth(x)/sqrt(x^2-1)",
		// their parametric twins, which never had the number
		"acosh(a*x)*sqrt(a^2*x^2-1)",
		// the families whose root is the square root keep the number
		"asinh(x)*sqrt(1+x^2)",
		"x*atanh(x)/sqrt(1-x^2)",
	} {
		integrand := integrand
		t.Run(integrand, func(t *testing.T) {
			got, err := IntegrateStringWithParams(integrand, "x", b17ParamsOf(t, integrand))
			if err != nil {
				t.Fatal(err)
			}
			if isNonElementaryOutputString(got) || strings.Contains(got, UndecidedIntegralText) {
				t.Fatalf("no answer: %s", got)
			}
			if verifyRenderedAnswerNumeric(integrand, got, "x") != renderedMatch {
				t.Fatalf("no Match: %s", got)
			}
			if verifyRenderedAnswerNumeric(integrand, "(101/100)*("+got+")", "x") == renderedMatch {
				t.Fatalf("the 101/100 control matched")
			}
		})
	}
}
