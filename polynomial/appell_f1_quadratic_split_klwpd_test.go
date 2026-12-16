package polynomial

import (
	"strings"
	"testing"

	"ferratica/parser"
)

// Ferratica-klwpd: the AppellF1 post-core fallback splits a denominator factor k*(1+x^2)
// over Q(i) by 1/(k*(1+x^2)) = (1/(2k))*(1/(1+i*x) + 1/(1-i*x)) before the binomial-product
// candidate (appellF1QuadraticSplitCandidate). RUBI 4.3.2.1 rows 674-679 reach it through the tangent
// chart image u^(k/3)/((1+u^2)*sqrt(a+b*u)).
func TestAppellF1QuadraticSplitKlwpd(t *testing.T) {
	for _, tc := range []struct{ expr, rubi string }{
		{"tan(c+d*x)^(2/3)/sqrt(a+b*tan(c+d*x))", "3/10*AppellF1(5/3,1,1/2,8/3,-i*tan(c+d*x),-b*tan(c+d*x)/a)*sqrt(1+b*tan(c+d*x)/a)*tan(c+d*x)^(5/3)/(d*sqrt(a+b*tan(c+d*x)))+3/10*AppellF1(5/3,1,1/2,8/3,i*tan(c+d*x),-b*tan(c+d*x)/a)*sqrt(1+b*tan(c+d*x)/a)*tan(c+d*x)^(5/3)/(d*sqrt(a+b*tan(c+d*x)))"},
		{"1/(sqrt(a+b*tan(c+d*x))*tan(c+d*x)^(1/3))", "3/4*AppellF1(2/3,1,1/2,5/3,-i*tan(c+d*x),-b*tan(c+d*x)/a)*sqrt(1+b*tan(c+d*x)/a)*tan(c+d*x)^(2/3)/(d*sqrt(a+b*tan(c+d*x)))+3/4*AppellF1(2/3,1,1/2,5/3,i*tan(c+d*x),-b*tan(c+d*x)/a)*sqrt(1+b*tan(c+d*x)/a)*tan(c+d*x)^(2/3)/(d*sqrt(a+b*tan(c+d*x)))"},
		{"1/(sqrt(a+b*tan(c+d*x))*tan(c+d*x)^(4/3))", "-3/2*AppellF1(-1/3,1,1/2,2/3,-i*tan(c+d*x),-b*tan(c+d*x)/a)*sqrt(1+b*tan(c+d*x)/a)/(d*sqrt(a+b*tan(c+d*x))*tan(c+d*x)^(1/3))-3/2*AppellF1(-1/3,1,1/2,2/3,i*tan(c+d*x),-b*tan(c+d*x)/a)*sqrt(1+b*tan(c+d*x)/a)/(d*sqrt(a+b*tan(c+d*x))*tan(c+d*x)^(1/3))"},
	} {
		tc := tc
		t.Run(tc.expr, func(t *testing.T) {
			got, err := IntegrateStringWithParams(tc.expr, "x", []string{"a", "b", "c", "d"})
			if err != nil || strings.TrimSpace(got) == "" || isNonElementaryOutputString(got) {
				t.Fatalf("%s: expected an AppellF1 answer, got %q (err %v)", tc.expr, got, err)
			}
			if !RubiResultEquivalent(tc.expr, "x", got, tc.rubi) {
				t.Fatalf("%s: answer %q is not equivalent to RUBI's %q", tc.expr, got, tc.rubi)
			}
		})
	}
	// Direct: the split candidate on the plain image, certified by complex AD; a tampered copy is not.
	for _, integrand := range []string{"x^(2/3)/((1+x^2)*sqrt(a+b*x))", "1/((3+3*x^2)*x^(1/3)*sqrt(2+x))"} {
		parsed, _ := parser.Parse(integrand)
		ans, ok := appellF1QuadraticSplitCandidate(parsed, "x")
		if !ok {
			t.Fatalf("%s: split candidate declined", integrand)
		}
		if v := verifyHypergeometricAnswerByComplexAD(integrand, ans, "x"); !v.Certifies() {
			t.Fatalf("%s: split answer %q not certified: %v", integrand, ans, v.Details)
		}
		if v := verifyHypergeometricAnswerByComplexAD(integrand, "(11/10)*("+ans+")", "x"); v.Certifies() {
			t.Fatalf("%s: an 11/10 copy of the split answer was certified", integrand)
		}
	}
	// Declines: no (1+x^2) factor, and two of them.
	for _, integrand := range []string{"x^(2/3)/((1+x)*sqrt(a+b*x))", "1/((1+x^2)^2*sqrt(1+x))", "1/((1+x^2)*(2+2*x^2)*sqrt(1+x))"} {
		parsed, _ := parser.Parse(integrand)
		if _, ok := appellF1QuadraticSplitCandidate(parsed, "x"); ok {
			t.Fatalf("%s: split candidate should decline", integrand)
		}
	}
}

// A radical whose base is a constant multiple of a piece's 1 +- i*x (sqrt(a+i*a*u) against 1+i*u) is
// merged with it as one base, the piece then being a one-base 2F1 (RUBI 4.3.2.1 rows 247-270,
// tan^(k/3)*(a+i*a*tan)^(q/2)).
func TestAppellF1QuadraticSplitProportionalBaseKlwpd(t *testing.T) {
	for _, tc := range []struct{ expr, rubi string }{
		{"tan(c+d*x)^(1/3)*(a+i*a*tan(c+d*x))^(1/2)", "3/4*a*AppellF1(4/3,1/2,1,7/3,-i*tan(c+d*x),i*tan(c+d*x))*sqrt(1+i*tan(c+d*x))*tan(c+d*x)^(4/3)/(d*sqrt(a+i*a*tan(c+d*x)))"},
		{"(a+i*a*tan(c+d*x))^(1/2)/tan(c+d*x)^(4/3)", "-3*a*AppellF1(-1/3,1/2,1,2/3,-i*tan(c+d*x),i*tan(c+d*x))*sqrt(1+i*tan(c+d*x))/(d*sqrt(a+i*a*tan(c+d*x))*tan(c+d*x)^(1/3))"},
		{"tan(c+d*x)^(1/3)/sqrt(a+i*a*tan(c+d*x))", "3/4*AppellF1(4/3,3/2,1,7/3,-i*tan(c+d*x),i*tan(c+d*x))*sqrt(1+i*tan(c+d*x))*tan(c+d*x)^(4/3)/(d*sqrt(a+i*a*tan(c+d*x)))"},
	} {
		tc := tc
		t.Run(tc.expr, func(t *testing.T) {
			got, err := IntegrateStringWithParams(tc.expr, "x", []string{"a", "c", "d"})
			if err != nil || strings.TrimSpace(got) == "" || isNonElementaryOutputString(got) {
				t.Fatalf("%s: expected a special-function answer, got %q (err %v)", tc.expr, got, err)
			}
			if !RubiResultEquivalent(tc.expr, "x", got, tc.rubi) {
				t.Fatalf("%s: answer %q is not equivalent to RUBI's %q", tc.expr, got, tc.rubi)
			}
		})
	}
}

// A denominator factor that is a rational function of x with a pole at x = 0 or x = 1 is not a linear
// factor: the parity split used to substitute x = 0 into it and panic with a division by zero
// (TestHyperbolicMixedCarrierReported, via the exp-quadratic radical substitution). It must decline.
func TestAppellF1LinearParitySplitRationalFactorKlwpd(t *testing.T) {
	for _, s := range []string{
		"x^2/((1/x+x)*(2+x^2)^(1/3))",
		"1/((x/(x-1))^2*(1+x^2)^(2/3))",
		"x/((1/x)*(3+x)*(1+x^2)^(1/3))",
	} {
		expr, err := parseStandaloneExpr(s)
		if err != nil {
			t.Fatalf("parse %s: %v", s, err)
		}
		func() {
			defer func() {
				if r := recover(); r != nil {
					t.Fatalf("%s: panic %v", s, r)
				}
			}()
			appellF1LinearParitySplitCandidate(expr, "x")
		}()
	}
}
