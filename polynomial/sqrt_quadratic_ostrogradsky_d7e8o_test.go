package polynomial

import (
	"strings"
	"testing"
	"time"

	"ferratica/parser"
)

// Ferratica-d7e8o: the Ostrogradsky reduction of N(u)/(T(u) Q^m sqrt(Q)) over a parametric quadratic
// Q (integrate_sqrt_quadratic_ostrogradsky.go), which makes the real-pole remainders of the tangent-chart
// images of tan^m/(a+b*tan+c*tan^2)^(3/2) (RUBI 4.3.4 / 4.4.9) fast; and Ferratica-pr2z9: the parity
// split of sec(theta)^(k/3)/(a+b*sec(theta)) after Laurent clearing and the reciprocal-radical factor.

func TestSqrtQuadraticOstrogradskyRows(t *testing.T) {
	rows := []string{
		"(x^3+a*x+b)/(a+b*x+c*x^2)^(3/2)",
		"1/(x^3*(a+b*x+c*x^2)^(3/2))",
		"(A+B*x)/(x^2*sqrt(a+b*x+c*x^2))",
		"(d+e*x+f*x^2+g*x^3)/(x^4*sqrt(a+b*x+c*x^2))",
		// an integer power of Q next to its square root merges into the exponent
		"(x^3+a*x+b)/((a+b*x+c*x^2)*sqrt(a+b*x+c*x^2))",
		// several rational poles (the square-pullback images of the reciprocal charts have u = 0 and u = 1)
		"1/(x*(x-1)^2*sqrt(a+b*x+c*x^2))",
		"(x+2)/((2*x+1)*(x-1)*(a+b*x+c*x^2)^(3/2))",
	}
	for _, integrand := range rows {
		integrand := integrand
		t.Run(integrand, func(t *testing.T) {
			parsed, err := parseStandaloneExpr(integrand)
			if err != nil {
				t.Fatal(err)
			}
			start := time.Now()
			answer, ok := tryIntegrateSqrtQuadraticOstrogradsky(parsed, "x")
			if !ok {
				t.Fatalf("route declined %q after %v", integrand, time.Since(start))
			}
			if v := verifyHypergeometricAnswerByComplexAD(integrand, answer, "x"); !v.Certifies() {
				t.Fatalf("answer not certified: %s\nanswer: %s", describeVerificationState(v), answer)
			}
			if v := verifyHypergeometricAnswerByComplexAD(integrand, "(101/100)*("+answer+")", "x"); v.Certifies() {
				t.Fatalf("tamper control: a 101/100 copy was certified")
			}
		})
	}
	for _, integrand := range []string{
		"(a+b*x+c*x^2)^(3/2)*(d+e*x+f*x^2)^2", // polynomial times a positive power: the established routes
		"x^2/sqrt(a+b*x+c*x^2)",               // polynomial over sqrt(Q): real-form answers of the established routes
		"1/sqrt((b-x)*(-a+x))",                // arctan form (TestParametricRegression_QuadraticRadicalRubiFamilies)
		"1/(x*sqrt(2+3*x+x^2))",               // numeric quadratic
		"1/(x*sqrt(a+c*x^2))",                 // even quadratic
		"1/((x-a)*sqrt(a+b*x+c*x^2))",         // a pole that is not a rational number
		"1/((1+x^2)*sqrt(a+b*x+c*x^2))",       // the pole pair +-i: quadratic-radical-imaginary-poles
	} {
		parsed, err := parseStandaloneExpr(integrand)
		if err != nil {
			t.Fatal(err)
		}
		if _, ok := tryIntegrateSqrtQuadraticOstrogradsky(parsed, "x"); ok {
			t.Fatalf("route answered %q, which is outside its family", integrand)
		}
	}
}

// End to end: the batch rows that timed out (>120 s) before the remainders reached the reduction.
func TestSqrtQuadraticOstrogradskyTrigRows(t *testing.T) {
	rows := []string{
		"tan(d+e*x)^5/(a+b*tan(d+e*x)+c*tan(d+e*x)^2)^(3/2)",
		"cot(d+e*x)^3/(a+b*tan(d+e*x)+c*tan(d+e*x)^2)^(3/2)",
		"tan(d+e*x)/(a+b*cot(d+e*x)+c*cot(d+e*x)^2)^(3/2)",
		"cot(d+e*x)^3/(a+b*tan(d+e*x)^2+c*tan(d+e*x)^4)^(3/2)",
	}
	for _, integrand := range rows {
		integrand := integrand
		t.Run(integrand, func(t *testing.T) {
			start := time.Now()
			answer, err := IntegrateStringWithParams(integrand, "x", []string{"a", "b", "c", "d", "e"})
			if err != nil || IsNoElementaryAnswerOutput(answer) {
				t.Fatalf("no answer for %q after %v: %v %s", integrand, time.Since(start), err, answer)
			}
			t.Logf("%v", time.Since(start).Round(time.Millisecond))
			if v := verifyHypergeometricAnswerByComplexAD(integrand, answer, "x"); !v.Certifies() &&
				verifyRenderedAnswerNumeric(integrand, answer, "x") != renderedMatch {
				t.Fatalf("answer not certified: %s\nanswer: %s", describeVerificationState(v), answer)
			}
		})
	}
}

// The parity split of cos^q R(cos) now reads sec(theta)^(k/3)/(a + b*sec(theta)): a + b*cos^(-1) is cleared to
// cos^(-1) (a cos + b) and (cos^(-1))^(2/3) is cos^(-2/3) times a locally constant cube root of unity.
func TestOddParityParitySplitReciprocalRadicals(t *testing.T) {
	rows := []string{
		"sec(c+d*x)^(2/3)/(a+b*sec(c+d*x))",
		"sec(c+d*x)^(1/3)/(a+b*sec(c+d*x))",
		"1/(sec(c+d*x)^(2/3)*(a+b*sec(c+d*x)))",
		"1/(sec(c+d*x)^(1/3)*(a+b*sec(c+d*x)))",
	}
	for _, integrand := range rows {
		integrand := integrand
		t.Run(integrand, func(t *testing.T) {
			parsed, errs := parser.Parse(integrand)
			if len(errs) > 0 || parsed == nil {
				t.Fatalf("parse: %v", errs)
			}
			var proof bool
			answer, ok := tryIntegrateTrigOddParityChain(parsed, "x", &proof, nil)
			if !ok {
				t.Fatalf("route declined %q", integrand)
			}
			if !strings.Contains(answer, "AppellF1") {
				t.Fatalf("expected an AppellF1 answer: %s", answer)
			}
			if v := verifyHypergeometricAnswerByComplexAD(integrand, answer, "x"); !v.Certifies() {
				t.Fatalf("answer not certified: %s\nanswer: %s", describeVerificationState(v), answer)
			}
			if v := verifyHypergeometricAnswerByComplexAD(integrand, "(101/100)*("+answer+")", "x"); v.Certifies() {
				t.Fatalf("tamper control: a 101/100 copy was certified")
			}
		})
	}
}
