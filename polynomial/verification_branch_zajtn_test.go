package polynomial

import "testing"

// Ferratica-zajtn (code review 2026-11-22, finding 1): VerifyByDifferentiation certified
// primitives that are wrong on a real interval, because normalizeForVerification rewrote both
// sides with identities that hold only up to a locally constant term or factor
// (Corless-Jeffrey, The Unwinding Number, Theorem 5, p.31, and the Aslaksen tests, p.32).

// TestVerifyByDifferentiationRefusesBranchWrongPrimitives: each candidate differs from a true
// primitive on a real interval, so it must not be certified.
func TestVerifyByDifferentiationRefusesBranchWrongPrimitives(t *testing.T) {
	cases := []struct{ name, integrand, candidate string }{
		// ln(z^w) = w ln z + 2 pi i K(w ln z) (Thm 5(a)): K = -1 for x < 0.
		{"log of square", "log(x^2)/x", "log(x)^2"},
		{"log of cube", "log(x^3)/x", "(3/2)*log(x)^2"},
		{"log of fourth power", "log(x^4)/x", "2*log(x)^2"},
		// ln(z1/z2) = ln z1 - ln z2 + 2 pi i K (Thm 3, p.30): the integrand is 2 pi i for x < -1.
		{"log of quotient", "log((1-x)/(1+x)) - log(1-x) + log(1+x)", "1"},
		{"log of square, by parts", "log(x^2)", "2*x*log(x) - 2*x"},
		// acosh(x) = log(x + sqrt(x-1)*sqrt(x+1)): its derivative is 1/(sqrt(x-1)*sqrt(x+1)),
		// which is -1/sqrt(x^2-1) for x < -1.
		{"acosh", "1/sqrt(x^2-1)", "acosh(x)"},
		{"acosh scaled", "2/sqrt(4*x^2-1)", "acosh(2*x)"},
		// (z^v)^w = z^(vw) exp(2 pi i w K(v ln z)) (Thm 5(c)).
		{"cube root of cube", "(x^3)^(1/3)", "x^2/2"},
		{"fourth root of fourth power", "(x^4)^(1/4)", "x^2/2"},
		{"square root of square", "sqrt(x^2)", "x^2/2"},
		// sqrt(z^2) is not z (Aslaksen test 2, p.32).
		{"sqrt of sin squared", "sqrt(1-cos(x)^2)", "-cos(x)"},
		{"sqrt of cos squared", "sqrt(1-sin(x)^2)", "sin(x)"},
	}
	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			ver := VerifyByDifferentiation(tc.integrand, tc.candidate, "x")
			if ver.Certifies() {
				t.Fatalf("VerifyByDifferentiation(%q, %q) certifies a primitive that is wrong on a real interval: %s",
					tc.integrand, tc.candidate, ver.Details)
			}
		})
	}
}

// TestVerifyByDifferentiationStillCertifiesBranchCorrectPrimitives: the controls. Each candidate
// is a true primitive for every real x where the integrand is defined, and was certified before.
func TestVerifyByDifferentiationStillCertifiesBranchCorrectPrimitives(t *testing.T) {
	cases := []struct{ name, integrand, candidate string }{
		{"log of square, same atom", "log(x^2)/x", "(1/4)*log(x^2)^2"},
		{"log, same atom", "log(x)/x", "(1/2)*log(x)^2"},
		{"log of square, by parts", "log(x^2)", "x*log(x^2) - 2*x"},
		{"merged radical log", "1/sqrt(x^2-1)", "log(x + sqrt(x^2 - 1))"},
		{"acosh against its own derivative", "1/(sqrt(x-1)*sqrt(x+1))", "acosh(x)"},
		{"asinh", "1/sqrt(x^2+1)", "asinh(x)"},
		{"atanh", "1/(1-x^2)", "atanh(x)"},
		{"sqrt of exp", "sqrt(exp(2*x))", "exp(x)"},
		{"sqrt power", "sqrt(x)^3", "(2/5)*sqrt(x)^5"},
		{"polynomial", "x^2", "x^3/3"},
	}
	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			ver := VerifyByDifferentiation(tc.integrand, tc.candidate, "x")
			if !ver.Certifies() {
				t.Fatalf("VerifyByDifferentiation(%q, %q) no longer certifies a correct primitive: kind=%v %s",
					tc.integrand, tc.candidate, ver.Kind(), ver.Details)
			}
		})
	}
}

// TestVerifyByDifferentiationSamplesUnprovedBranchIdentities: correct primitives whose radicals the
// branch-safe certificate cannot decide (a perfect-power radicand, a radical of a trig function).
// They are not certified any more, and they are not refuted either: the principal-branch samples
// agree, so the record is a sample and the answer keeps shipping, labelled pending review.
func TestVerifyByDifferentiationSamplesUnprovedBranchIdentities(t *testing.T) {
	cases := []struct{ name, integrand, candidate string }{
		{"cube root kept", "(x^3)^(1/3)", "cbrt(x^3)/x*(1/2)*x^2"},
		{"sqrt of sin squared, kept", "cos(x)*sqrt(sin(x)^2)/sin(x)", "sqrt(sin(x)^2)"},
	}
	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			ver := VerifyByDifferentiation(tc.integrand, tc.candidate, "x")
			if ver.Refuted() || !ver.AcceptsUnskipped() {
				t.Fatalf("VerifyByDifferentiation(%q, %q) declines a correct primitive: kind=%v %s",
					tc.integrand, tc.candidate, ver.Kind(), ver.Details)
			}
			if ver.Certifies() {
				t.Logf("now certified (an improvement; move this row to the certified controls): %s", ver.Details)
			}
		})
	}
}

// TestVerifyByDifferentiationRefutesBranchWrongPrimitivesOnTheRealAxis: for a radical pair the audit
// must find the real-axis witness, not merely withhold the certificate.
func TestVerifyByDifferentiationRefutesBranchWrongPrimitivesOnTheRealAxis(t *testing.T) {
	cases := []struct{ name, integrand, candidate string }{
		{"log of square", "log(x^2)/x", "log(x)^2"},
		{"acosh", "1/sqrt(x^2-1)", "acosh(x)"},
		{"cube root of cube", "(x^3)^(1/3)", "x^2/2"},
		{"sqrt of sin squared", "sqrt(1-cos(x)^2)", "-cos(x)"},
	}
	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			if ver := VerifyByDifferentiation(tc.integrand, tc.candidate, "x"); !ver.Refuted() {
				t.Fatalf("VerifyByDifferentiation(%q, %q) is not refuted: kind=%v %s", tc.integrand, tc.candidate, ver.Kind(), ver.Details)
			}
		})
	}
}

// TestVerifyByDifferentiationArccosOnItsCutIsRefuted: this pair was pinned as a correct primitive in
// TestVerifyNumericRescue_FalseNegatives. It is correct for x > -1. For x < -1 the argument
// sqrt(x/(1+x)) is a real number above 1, on the cut of arccos, and with the cut read
// counter-clockwise (the project's convention for inverse trigonometric cuts) and sqrt(x) = i*sqrt(|x|)
// the derivative of the candidate differs from the integrand at every real-axis sample below -1
// (relative error 1.07 to 7.74 by verifyByComplexADAtRealAxis). Under the real-line rule
// (Ferratica-k0co7) that is a refutation.
func TestVerifyByDifferentiationArccosOnItsCutIsRefuted(t *testing.T) {
	ver := VerifyByDifferentiation("arccos(sqrt(x/(1+x)))", "x*arccos(sqrt(x/(1+x))) + sqrt(x) - arctan(sqrt(x))", "x")
	if ver.Certifies() {
		t.Fatalf("certified a primitive that is wrong for x < -1: %s", ver.Details)
	}
}
