package polynomial

import (
	"strings"
	"testing"
	"time"
)

// Tests for tryIntegrateHyperbolicHalfAngleRadicalRational (Ferratica-60co3), the hyperbolic
// case of the half-angle radical substitution. The route is called directly; every positive row must
// verify numerically as a rendered answer and both perturbed copies must fail (runHalfAngleRowsWith).
// The RUBI rows are also run end to end through IntegrateStringWithParams and compared with RUBI's
// answers by RubiResultEquivalent, which is what the corpus harness does.

var hyperbolicHalfAngleRadicalPositiveRows = []string{
	// The five undecided rows of RUBI batch 16 (6.1.5, TestRubiHyperbolicFunctions61HyperbolicSine613Parametric).
	"1/(a+i*a*sinh(c+d*x))^(1/2)",
	"1/(a+i*a*sinh(c+d*x))^(3/2)",
	"1/(a+i*a*sinh(c+d*x))^(5/2)",
	"sinh(x)/sqrt(a+i*a*sinh(x))",
	"sinh(x)/sqrt(a-i*a*sinh(x))",
	// The rest of that RUBI family: positive powers and the (A+B*sinh) cofactor on either side.
	"(a+i*a*sinh(c+d*x))^(1/2)",
	"(a+i*a*sinh(c+d*x))^(5/2)",
	"(a+i*a*sinh(x))^(3/2)*(A+B*sinh(x))",
	"(A+B*sinh(x))/(a+i*a*sinh(x))^(1/2)",
	"(A+B*sinh(x))/(a+i*a*sinh(x))^(3/2)",
	"(A+B*sinh(x))/(a+i*a*sinh(x))^(5/2)",
	// Variations: numeric coefficients, the minus sign with a reversed slope, csch, a rational cofactor
	// with a pole, a constant factor with a sign and a denominator, powers of T.
	"1/sqrt(1+i*sinh(x))",
	"sqrt(2-2*i*sinh(e-f*x))",
	"csch(x)/sqrt(a+i*a*sinh(x))",
	"(2+sinh(3*x))/(1-i*sinh(3*x))^(3/2)",
	"sqrt(a+i*a*sinh(e+f*x))/(c+d*sinh(e+f*x))",
	"-pi/(3*(a+i*a*sinh(c+d*x))^(3/2))",
	"sinh(x)^3/sqrt(1+i*sinh(x))",
	// The cosh base, eps = +-1 (RUBI 6.2.5 (a +- a*cosh)^(k/2) rows).
	"1/(a+a*cosh(c+d*x))^(1/2)",
	"1/(a-a*cosh(c+d*x))^(3/2)",
	"(A+B*cosh(x))/(a+a*cosh(x))^(5/2)",
	"(a-a*cosh(x))^(3/2)*(A+B*cosh(x))",
	"sech(x)*sqrt(1+cosh(x))",
	"1/sqrt(3+3*cosh(2*x+1))",
}

func TestHyperbolicHalfAngleRadicalRationalPositiveRows(t *testing.T) {
	runHalfAngleRowsWith(t, hyperbolicHalfAngleRadicalPositiveRows, tryIntegrateHyperbolicHalfAngleRadicalRational)
}

// Rows whose numeric radicand is negative on the whole real axis (3 - 3*cosh(u) <= 0). They used to
// need a weaker negative control because the rendered verifier declined every perturbed copy; the
// cause was its 256-bit arbiter, which could not evaluate sinh or cosh (Ferratica-hcfu5),
// not the radicand's sign. Now they take the full controls: Match, and an 11/10 copy that is a
// Mismatch.
func TestHyperbolicHalfAngleRadicalRationalNegativeRealRadicandRowsAreSound(t *testing.T) {
	runHalfAngleRowsWith(t, []string{"1/sqrt(3-3*cosh(2*x+1))", "(2-2*cosh(x))^(3/2)"},
		tryIntegrateHyperbolicHalfAngleRadicalRational)
}

// Integrands the hyperbolic route must NOT claim. Each one is outside a stated hypothesis; a decline
// is "not handled", never a verdict about the integral.
func TestHyperbolicHalfAngleRadicalRationalDeclines(t *testing.T) {
	rows := map[string]string{
		// 1 + sinh is not a constant times a square (an elliptic integral); only +-i*alpha is.
		"sqrt(a+a*sinh(e+f*x))/(c+d*sinh(e+f*x))": "sinh radicand slope is +-alpha, not +-i*alpha",
		// 1 + i*cosh is not a square either; for cosh only +-alpha is.
		"sqrt(a+i*a*cosh(e+f*x))": "cosh radicand slope is +-i*alpha",
		// a + b sinh with b unrelated to a.
		"sqrt(a+b*sinh(e+f*x))": "radicand slope is not a unit times alpha",
		// the complementary function occurs.
		"cosh(e+f*x)*sqrt(a+i*a*sinh(e+f*x))": "C occurs",
		// two different radicands.
		"sqrt(a+i*a*sinh(x))*sqrt(c-i*c*sinh(x))": "two radicands",
		// N even: no radical (the integrand is rational in sinh).
		"(a+i*a*sinh(x))^2/(c+d*sinh(x))": "N even, no radical",
		// a power outside the half-integer family.
		"(a+i*a*sinh(x))^(1/3)": "cube root",
		// an x-dependent factor that is not a function of T(theta).
		"x*sqrt(a+i*a*sinh(e+f*x))": "stray x",
		// tanh is not in the family.
		"tanh(x)*sqrt(a+i*a*sinh(x))": "tanh",
		// sinh and cosh together.
		"sqrt(a+i*a*sinh(x))/(c+d*cosh(x))": "sinh and cosh",
		// a circular call next to the hyperbolic radicand.
		"sqrt(a+i*a*sinh(x))/(c+d*sin(x))": "a circular call",
		// a nonlinear angle: the slope is not x-free.
		"sqrt(a+i*a*sinh(x^2))": "slope depends on x",
		// a different argument inside the same integrand.
		"sqrt(a+i*a*sinh(e+f*x))/(c+d*sinh(2*e+f*x))": "two arguments",
	}
	for integrand, why := range rows {
		integrand, why := integrand, why
		t.Run(why, func(t *testing.T) {
			expr, err := parseStandaloneExpr(integrand)
			if err != nil {
				t.Fatalf("parse %s: %v", integrand, err)
			}
			exact := true
			if ans, ok := tryIntegrateHyperbolicHalfAngleRadicalRational(expr, "x", &exact); ok {
				t.Fatalf("%s (%s) must decline, got %s", integrand, why, ans)
			}
			if exact {
				t.Fatalf("a declined call must leave exactProof false")
			}
		})
	}
}

// The circular route keeps declining hyperbolic integrands, and neither route claims 1 + i*sin, which is
// not a square (sqrt(a + i*a*sin) is an elliptic integral).
func TestHyperbolicHalfAngleRadicalRationalFamiliesStayApart(t *testing.T) {
	for _, integrand := range []string{"1/sqrt(a+i*a*sinh(x))", "1/sqrt(a+a*cosh(x))", "1/sqrt(a+i*a*sin(x))", "1/sqrt(a+i*a*cos(x))"} {
		expr, err := parseStandaloneExpr(integrand)
		if err != nil {
			t.Fatalf("parse %s: %v", integrand, err)
		}
		exact := false
		if ans, ok := tryIntegrateTrigHalfAngleRadicalRational(expr, "x", &exact); ok {
			t.Fatalf("the circular route must decline %s, got %s", integrand, ans)
		}
	}
	for _, integrand := range []string{"1/sqrt(a+i*a*sin(x))", "1/sqrt(a+i*a*cos(x))", "1/sqrt(a+a*sin(x))"} {
		expr, err := parseStandaloneExpr(integrand)
		if err != nil {
			t.Fatalf("parse %s: %v", integrand, err)
		}
		exact := false
		if ans, ok := tryIntegrateHyperbolicHalfAngleRadicalRational(expr, "x", &exact); ok {
			t.Fatalf("the hyperbolic route must decline %s, got %s", integrand, ans)
		}
	}
}

// The identities the theorem rests on, checked by differentiating v = C/sqrt(R) with the repo's own
// differentiator and comparing numerically (alpha = 3, f = 2, theta = 2x + 1, both units, both bases):
// D(v) = f*w/(2*alpha*eps) with w = sqrt(R), and v^2 = mu*(1 - eps*T)/alpha, so
// D(v^2) = -mu*eps*f*C/alpha.
func TestHyperbolicHalfAngleRadicalRationalSubstitutionIdentities(t *testing.T) {
	cases := []struct {
		name, comp, radicand, dv, dSq string
	}{
		{"sinh eps=+i", "cosh", "3+3*i*sinh(2*x+1)", "(-i)*(2*sqrt(3+3*i*sinh(2*x+1)))/(2*3)", "(-2*i)*cosh(2*x+1)/3"},
		{"sinh eps=-i", "cosh", "3-3*i*sinh(2*x+1)", "(i)*(2*sqrt(3-3*i*sinh(2*x+1)))/(2*3)", "(2*i)*cosh(2*x+1)/3"},
		{"cosh eps=+1", "sinh", "3+3*cosh(2*x+1)", "(2*sqrt(3+3*cosh(2*x+1)))/(2*3)", "2*sinh(2*x+1)/3"},
		{"cosh eps=-1", "sinh", "3-3*cosh(2*x+1)", "-(2*sqrt(3-3*cosh(2*x+1)))/(2*3)", "(-2)*sinh(2*x+1)/3"},
	}
	for _, c := range cases {
		c := c
		t.Run(c.name, func(t *testing.T) {
			v := c.comp + "(2*x+1)/sqrt(" + c.radicand + ")"
			dv, err := DifferentiateString(v, "x")
			if err != nil {
				t.Fatalf("differentiate %s: %v", v, err)
			}
			// verifyRenderedAnswerNumeric(integrand, antiderivative): the integrand is D(v) = c.dv.
			if verdict := verifyRenderedAnswerNumeric(c.dv, v, "x"); verdict != renderedMatch {
				t.Fatalf("D(%s) = %s does not match (verdict %v); differentiator returned %s", v, c.dv, verdict, dv)
			}
			sq := "(" + c.comp + "(2*x+1))^2/(" + c.radicand + ")"
			if verdict := verifyRenderedAnswerNumeric(c.dSq, sq, "x"); verdict != renderedMatch {
				t.Fatalf("v^2 identity fails: D(%s) should be %s (verdict %v)", sq, c.dSq, verdict)
			}
		})
	}
}

// The RUBI rows end to end: IntegrateStringWithParams ships an answer (no Undecided, no root sum) and
// RubiResultEquivalent accepts it against RUBI's answer, as the corpus harness does.
func TestHyperbolicHalfAngleRadicalRationalRubiRows(t *testing.T) {
	rows := []struct {
		integrand, expected string
		params              []string
	}{
		{"1/(a+i*a*sinh(c+d*x))^(1/2)", "i*atanh(cosh(c+d*x)*sqrt(a)/(sqrt(2)*sqrt(a+i*a*sinh(c+d*x))))*sqrt(2)/(d*sqrt(a))", []string{"a", "c", "d"}},
		{"1/(a+i*a*sinh(c+d*x))^(3/2)", "1/2*i*cosh(c+d*x)/(d*(a+i*a*sinh(c+d*x))^(3/2))+1/2*i*atanh(cosh(c+d*x)*sqrt(a)/(sqrt(2)*sqrt(a+i*a*sinh(c+d*x))))/(a^(3/2)*d*sqrt(2))", []string{"a", "c", "d"}},
		{"1/(a+i*a*sinh(c+d*x))^(5/2)", "1/4*i*cosh(c+d*x)/(d*(a+i*a*sinh(c+d*x))^(5/2))+3/16*i*cosh(c+d*x)/(a*d*(a+i*a*sinh(c+d*x))^(3/2))+3/16*i*atanh(cosh(c+d*x)*sqrt(a)/(sqrt(2)*sqrt(a+i*a*sinh(c+d*x))))/(a^(5/2)*d*sqrt(2))", []string{"a", "c", "d"}},
		{"sinh(x)/sqrt(a+i*a*sinh(x))", "-atanh(cosh(x)*sqrt(a)/(sqrt(2)*sqrt(a+i*a*sinh(x))))*sqrt(2)/sqrt(a)+2*cosh(x)/sqrt(a+i*a*sinh(x))", []string{"a"}},
		{"sinh(x)/sqrt(a-i*a*sinh(x))", "-atanh(cosh(x)*sqrt(a)/(sqrt(2)*sqrt(a-i*a*sinh(x))))*sqrt(2)/sqrt(a)+2*cosh(x)/sqrt(a-i*a*sinh(x))", []string{"a"}},
		{"(A+B*sinh(x))/(a+i*a*sinh(x))^(1/2)", "(i*A-B)*atanh(cosh(x)*sqrt(a)/(sqrt(2)*sqrt(a+i*a*sinh(x))))*sqrt(2)/sqrt(a)+2*B*cosh(x)/sqrt(a+i*a*sinh(x))", []string{"A", "B", "a"}},
		{"(A+B*sinh(x))/(a+i*a*sinh(x))^(3/2)", "1/2*(i*A-B)*cosh(x)/(a+i*a*sinh(x))^(3/2)+1/2*(i*A+3*B)*atanh(cosh(x)*sqrt(a)/(sqrt(2)*sqrt(a+i*a*sinh(x))))/(a^(3/2)*sqrt(2))", []string{"A", "B", "a"}},
		{"1/(a+a*cosh(c+d*x))^(1/2)", "arctan(sinh(c+d*x)*sqrt(a)/(sqrt(2)*sqrt(a+a*cosh(c+d*x))))*sqrt(2)/(d*sqrt(a))", []string{"a", "c", "d"}},
		{"1/(a-a*cosh(c+d*x))^(3/2)", "-1/2*sinh(c+d*x)/(d*(a-a*cosh(c+d*x))^(3/2))-1/2*arctan(sinh(c+d*x)*sqrt(a)/(sqrt(2)*sqrt(a-a*cosh(c+d*x))))/(a^(3/2)*d*sqrt(2))", []string{"a", "c", "d"}},
	}
	for _, r := range rows {
		r := r
		t.Run(r.integrand, func(t *testing.T) {
			start := time.Now()
			result, err := IntegrateStringWithParams(r.integrand, "x", r.params)
			if err != nil {
				t.Fatalf("integrate %s: %v", r.integrand, err)
			}
			lower := strings.ToLower(result)
			if IsNoElementaryAnswerOutput(result) || strings.Contains(lower, "non-elementary") || strings.Contains(lower, "undecided") || strings.Contains(result, "Σ") {
				t.Fatalf("no transportable answer for %s: %s", r.integrand, result)
			}
			// The imaginary unit's powers are folded (halfAngleTidyImaginaryUnit): no i^2 on display.
			if strings.Contains(result, "i^") {
				t.Fatalf("answer for %s shows an unreduced power of i: %s", r.integrand, result)
			}
			integrated := time.Since(start)
			if !RubiResultEquivalent(r.integrand, "x", result, r.expected) {
				t.Fatalf("answer for %s is not RUBI-equivalent:\n  got  %s\n  RUBI %s", r.integrand, result, r.expected)
			}
			t.Logf("int=%v total=%v  %s  =>  %s", integrated, time.Since(start), r.integrand, result)
		})
	}
}
