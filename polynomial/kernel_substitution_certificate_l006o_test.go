package polynomial

import "testing"

// Ferratica-l006o: answers with a radical of a transcendental function are certified exactly
// by the kernel-substitution certificate. The integrands are written by hand, not by the repo's
// differentiator, so the certificate's own chain rule is checked against them.
func TestKernelSubstitutionCertificateCertifiesL006o(t *testing.T) {
	for _, tc := range []struct{ integrand, answer string }{
		// The six answers a random planted round left pending review (2026-12-28).
		{"1/(2*(1+(x-3)^2)*sqrt(atan(x-3)+3))", "sqrt(arctan(x - 3) + 3)"},
		{"sqrt(asin(x)) + x/(2*sqrt(1-x^2)*sqrt(asin(x)))", "x*sqrt(arcsin(x))"},
		{"1/(atan(x-3)+5)^(1/3) - (x+2)/(3*(1+(x-3)^2)*(atan(x-3)+5)^(4/3))", "((x + 2)*cbrt(arctan(x - 3) + 5)^2)/(arctan(x - 3) + 5)"},
		{"sec(x)^2*sqrt(atan(x^2+1)) + tan(x)*x/((1+(x^2+1)^2)*sqrt(atan(x^2+1)))", "tan(x)*sqrt(arctan(x^2 + 1))"},
		{"(1/(1+x^2) + 2/(2*x+7) + 1/(3*(1+(x+2)^2)*(atan(x+2)+2)^(2/3)))/(atan(x)+log(2*x+7)+(atan(x+2)+2)^(1/3))",
			"log(arctan(x) + log(2*x + 7) + cbrt(arctan(x + 2) + 2))"},
		{"(x/sqrt(x^2+5)*(x^2+4)^(1/3) + sqrt(x^2+5)*2*x/(3*(x^2+4)^(2/3)))/(1 + (x^2+5)*(x^2+4)^(2/3))",
			"arctan(sqrt(x^2 + 5)*cbrt(x^2 + 4))"},
		// Variations: the Pythagorean relations, a parameter, a log of a radical, the other inverse functions.
		{"(1+tan(x)^2)/(2*sqrt(tan(x)))", "sqrt(tan(x))"},
		{"(1-tanh(x)^2)/(2*sqrt(tanh(x)+2))", "sqrt(tanh(x) + 2)"},
		{"a/(2*(1+x^2)*sqrt(a*atan(x)+b))", "sqrt(a*arctan(x) + b)"},
		{"1/(2*(1+x^2)*(atan(x)+1))", "log(sqrt(arctan(x) + 1))"},
		{"-1/(3*sqrt(1-x^2)*(acos(x)+2)^(2/3))", "(arccos(x) + 2)^(1/3)"},
		{"1/(2*sqrt(1+x^2)*sqrt(asinh(x)))", "sqrt(arcsinh(x))"},
		{"1/(4*(1-x^2)*(atanh(x)+1)^(3/4))", "(arctanh(x) + 1)^(1/4)"},
		{"exp(x)/(2*sqrt(exp(x)+log(x))) + 1/(2*x*sqrt(exp(x)+log(x)))", "sqrt(exp(x) + log(x))"},
		{"1/(2*sqrt(x)*sqrt(x+1))", "log(sqrt(x) + sqrt(x+1))"},
	} {
		if _, ok := kernelSubstitutionCertificate(tc.integrand, tc.answer, "x"); !ok {
			t.Errorf("not certified: D(%s) = %s", tc.answer, tc.integrand)
		}
	}
}

// Nothing false is certified: wrong factors, constants of integration in x, identities that hold on
// one branch only, and functions outside the admitted list are declined. The last row is a true
// identity that the symbols cannot see (sin(2*x) and sin(x) are unrelated symbols): a decline, not a verdict.
func TestKernelSubstitutionCertificateDeclinesL006o(t *testing.T) {
	for _, tc := range []struct{ integrand, answer, why string }{
		{"1/((1+(x-3)^2)*sqrt(atan(x-3)+3))", "sqrt(arctan(x - 3) + 3)", "missing factor 1/2"},
		{"1/(2*(1+x^2)*sqrt(atan(x)+3))", "sqrt(arctan(x) + 3) + x", "off by x"},
		{"1/(2*(1+x^2)*sqrt(atan(x)+3))", "sqrt(arctan(x) + 4)", "another radicand"},
		{"1", "sqrt(x^2)", "sqrt(x^2) = x only on the right half plane"},
		{"1/(1+x^2)", "sqrt(arctan(x)^2)", "sqrt(u^2) = u only where Re u > 0"},
		{"1/(1+x^2)", "(arctan(x)^3)^(1/3)", "(u^3)^(1/3) = u only near the positive axis"},
		{"1/(2*sqrt(1+x^2))", "sqrt(arccosh(x))", "arccosh is not admitted"},
		{"x/abs(x)", "abs(x)", "abs is not admitted"},
		{"sin(x)^2", "sqrt(x)*0 + x/2 - sin(2*x)/4", "sin(2x) is another call than sin(x)"},
	} {
		if _, ok := kernelSubstitutionCertificate(tc.integrand, tc.answer, "x"); ok {
			t.Errorf("certified D(%s) = %s (%s)", tc.answer, tc.integrand, tc.why)
		}
	}
}

// End to end: answers that shipped pending review are now proved elementary. The first two are
// planted; then a Chebyshev binomial (a fourth root with sqrt(2) in its constants), a log-power
// answer with nested numeric radicals, and the exact core's answer for a radicand with an
// x-denominator, which used to ship unverified.
func TestKernelSubstitutionCertificateEndToEndL006o(t *testing.T) {
	for _, integrand := range []string{
		"1/(2*(1+(x-3)^2)*sqrt(atan(x-3)+3))",
		"sqrt(asin(x)) + x/(2*sqrt(1-x^2)*sqrt(asin(x)))",
		"1/(1+4*x^4)^(1/4)",
		"(2+x^4)^(1/4)/x",
		"(2+3/x^4)^(1/4)",
	} {
		out, err := IntegrateExpr(integrand, "x", nil)
		if err != nil || out == nil {
			t.Fatalf("%s: %v", integrand, err)
		}
		if out.Semantics != IntegrationSemanticProvedElementary || out.Certificate == nil || !out.Certificate.Verified {
			reason := ""
			if out.Certificate != nil {
				reason = out.Certificate.Reason
			}
			t.Errorf("%s: answer %q semantics %s, reason %q", integrand, out.Formatted, out.Semantics, reason)
		}
	}
}
