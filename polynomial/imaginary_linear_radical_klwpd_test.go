package polynomial

import (
	"strings"
	"testing"

	"ferratica/parser"
)

// Ferratica-klwpd: one radical of an affine radicand with the imaginary unit in its coefficients
// is rationalized (tryIntegrateLinearRadicalOverImaginaryUnit) and the image integrated by the exact core
// over Q(i) (integrateRationalImageOverConstantField); the fresh-substitution helper no longer aliases i
// to a free parameter, which made (a+i*a*x)^(-1/3)/(1+x^2) a root sum with leading coefficient
// 64*a^2*(i^2+1).
func TestImaginaryLinearRadicalRationalizationKlwpd(t *testing.T) {
	for _, integrand := range []string{
		"(a+i*a*x)^(-1/3)/(1+x^2)",
		"x/((a+i*a*x)^(1/3)*(1+x^2))",
		"(2-3*i*x)^(1/3)/x",
		"sqrt(c-i*c*x)/((1+i*x)^2*(1+x^2))",
	} {
		parsed, _ := parser.Parse(integrand)
		got, ok := tryIntegrateLinearRadicalOverImaginaryUnit(parsed, "x")
		if !ok || strings.TrimSpace(got) == "" {
			t.Fatalf("%s: route declined", integrand)
		}
		if strings.Contains(got, "__const") {
			t.Fatalf("%s: an alias leaked into the answer %q", integrand, got)
		}
		if v := verifyRenderedAnswerNumeric(integrand, got, "x"); v != renderedMatch {
			t.Fatalf("%s: answer %q does not verify (%v)", integrand, got, v)
		}
		if v := verifyRenderedAnswerNumeric(integrand, "(11/10)*("+got+")", "x"); v == renderedMatch {
			t.Fatalf("%s: an 11/10 copy of the answer verified", integrand)
		}
	}
	for _, integrand := range []string{"(a+b*x)^(-1/3)/(1+x^2)", "sqrt(1+i*x)*sqrt(2+x)", "(1+i*x^2)^(1/3)"} {
		parsed, _ := parser.Parse(integrand)
		if _, ok := tryIntegrateLinearRadicalOverImaginaryUnit(parsed, "x"); ok {
			t.Fatalf("%s: route must decline (no i, two radicals, or a non-affine radicand)", integrand)
		}
	}
	for _, tc := range []struct {
		expr, rubi string
		params     []string
	}{
		{"tan(c+d*x)^3/(a+i*a*tan(c+d*x))^(1/3)", "-1/4*i*x/(2^(1/3)*a^(1/3))-1/4*log(cos(c+d*x))/(2^(1/3)*a^(1/3)*d)-3/4*log(2^(1/3)*a^(1/3)-(a+i*a*tan(c+d*x))^(1/3))/(2^(1/3)*a^(1/3)*d)-1/2*arctan((a^(1/3)+2^(2/3)*(a+i*a*tan(c+d*x))^(1/3))/(a^(1/3)*sqrt(3)))*sqrt(3)/(2^(1/3)*a^(1/3)*d)+21/10/(d*(a+i*a*tan(c+d*x))^(1/3))+3/5*tan(c+d*x)^2/(d*(a+i*a*tan(c+d*x))^(1/3))+3/10*(a+i*a*tan(c+d*x))^(2/3)/(a*d)", []string{"a", "c", "d"}},
		{"1/(a+i*a*tan(c+d*x))^(1/3)", "-1/4*x/(2^(1/3)*a^(1/3))+1/4*i*log(cos(c+d*x))/(2^(1/3)*a^(1/3)*d)+3/4*i*log(2^(1/3)*a^(1/3)-(a+i*a*tan(c+d*x))^(1/3))/(2^(1/3)*a^(1/3)*d)+1/2*i*arctan((a^(1/3)+2^(2/3)*(a+i*a*tan(c+d*x))^(1/3))/(a^(1/3)*sqrt(3)))*sqrt(3)/(2^(1/3)*a^(1/3)*d)+3/2*i/(d*(a+i*a*tan(c+d*x))^(1/3))", []string{"a", "c", "d"}},
		{"sqrt(c-i*c*tan(e+f*x))/(a+i*a*tan(e+f*x))^2", "3/16*i*atanh(sqrt(c-i*c*tan(e+f*x))/(sqrt(2)*sqrt(c)))*sqrt(c)/(a^2*f*sqrt(2))+1/4*i*sqrt(c-i*c*tan(e+f*x))/(a^2*f*(1+i*tan(e+f*x))^2)+3/16*i*sqrt(c-i*c*tan(e+f*x))/(a^2*f*(1+i*tan(e+f*x)))", []string{"a", "c", "e", "f"}},
		{"1/(sqrt(c-i*c*tan(e+f*x))*(a+i*a*tan(e+f*x)))", "3/4*i*atanh(sqrt(c-i*c*tan(e+f*x))/(sqrt(2)*sqrt(c)))/(a*f*sqrt(2)*sqrt(c))+(-3/4*i)/(a*f*sqrt(c-i*c*tan(e+f*x)))+1/2*i/(a*f*sqrt(c-i*c*tan(e+f*x))*(1+i*tan(e+f*x)))", []string{"a", "c", "e", "f"}},
	} {
		tc := tc
		t.Run(tc.expr, func(t *testing.T) {
			got, err := IntegrateStringWithParams(tc.expr, "x", tc.params)
			if err != nil || strings.TrimSpace(got) == "" || isNonElementaryOutputString(got) {
				t.Fatalf("%s: expected an elementary answer, got %q (err %v)", tc.expr, got, err)
			}
			if !RubiResultEquivalent(tc.expr, "x", got, tc.rubi) {
				t.Fatalf("%s: answer %q is not equivalent to RUBI's %q", tc.expr, got, tc.rubi)
			}
		})
	}
}
