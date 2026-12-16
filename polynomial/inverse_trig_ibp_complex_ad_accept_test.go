package polynomial

import (
	"strings"
	"testing"

	"ferratica/parser"
)

// TestInverseTrigIBPAcceptsComplexADCertificate pins the acceptance of the inverse-trig
// by-parts route when its symbolic check skips and its finite-difference check cannot bind a
// fifth parameter (RUBI 5.3.4, Ferratica-b15). ∫x^3*(a+b*arctan(c*x))/(d+e*x^2)^(3/2) dx =
// v*(a+b*arctan(c*x)) - b*∫v*c/(1+c^2*x^2) dx with v = (2*d+e*x^2)/(e^2*sqrt(d+e*x^2)), whose
// sub-integral carries sqrt(e) and sqrt(e - c^2*d). Both cases were Undecided on 7e0697663 (the
// arctan row printed "SKIP ... undecided" in the batch-15 log) although the route had the answer.
func TestInverseTrigIBPAcceptsComplexADCertificate(t *testing.T) {
	for _, integrand := range []string{
		"x^3*(a+b*arctan(c*x))/(d+e*x^2)^(3/2)",
		"x^3*(a+b*arccot(c*x))/(d+e*x^2)^(3/2)",
	} {
		t.Run(integrand, func(t *testing.T) {
			parsed, errs := parser.Parse(integrand)
			if len(errs) > 0 || parsed == nil {
				t.Fatalf("parse %q: %v", integrand, errs)
			}
			got, ok := tryIntegrateInverseTrigTimesAlgebraicIBP(parsed, "x")
			if !ok || strings.TrimSpace(got) == "" {
				t.Fatalf("the by-parts route declined %q", integrand)
			}
			if ver := verifyHypergeometricAnswerByComplexAD(integrand, got, "x"); !ver.Certifies() {
				t.Fatalf("answer for %q is not certified by complex AD: %s (%s)", integrand, got, ver.Details)
			}
			// Negative control: the certificate must refuse a wrong answer.
			tampered := "(11/10)*(" + got + ")"
			if ver := verifyHypergeometricAnswerByComplexAD(integrand, tampered, "x"); ver.Certifies() {
				t.Fatalf("complex AD certified a tampered answer for %q: %s", integrand, tampered)
			}
		})
	}
}
