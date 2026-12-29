package polynomial

import (
	"strings"
	"testing"

	"ferratica/ast"
	"ferratica/parser"
)

// Ferratica-x3lna and Ferratica-vxfvl: the real-axis numeric oracle.
//
// x3lna. A pass of the real-axis finite-difference oracle (verifyAntiderivativeNumericVerdictSampled:
// x drawn from (-2, 2), relative tolerance 1e-4) is a SAMPLE, never a proof, yet it was recorded with
// newVerified, so Certifies() was true and the outcome was labelled proved. VerifyByDifferentiation("1",
// "x+exp(100*(x-3))", "x") (derivative 1 + 100*e^(100(x-3)) = 101 at x = 3) and ("1", "x+x/10^12", "x")
// both returned a certificate. The pass is now VerdictNumericallyConsistent: Valid, so the answer keeps
// shipping, but never Certifies(), labelled pending review, and its Details never say "verified".
//
// vxfvl. The oracle rewrote log(g) as log|g| in the INTEGRAND and in every log of the candidate. That is
// sound only for a log in an additive position of the candidate whose coefficient is free of the
// variable (D(c*log|g|) = D(c*log g) when D c = 0). Elsewhere log g and log|g| differ by i*pi on g < 0,
// so the rewrite changed the function being compared: log(-1) was evaluated as log(1) = 0.

// x3lnaClaimsVerified reports whether a Details string claims a verification.
func x3lnaClaimsVerified(details string) bool {
	d := strings.ToLower(strings.TrimSpace(strings.TrimPrefix(strings.TrimSpace(details), "✓")))
	return strings.HasPrefix(d, "verified")
}

// A wrong primitive whose error is invisible at the oracle's sample positions or tolerance must not
// certify. Each integrand/answer pair below returned a certificate before the fix.
func TestNumericFiniteDifferencePassIsNotACertificateX3lna(t *testing.T) {
	cases := []struct{ name, integrand, wrong string }{
		{"reported: bump far from the sample range", "1", "x+exp(100*(x-3))"},
		{"reported: constant error below the tolerance", "1", "x+x/1000000000000"},
		{"tiny constant error 1e-9", "1", "x+x/1000000000"},
		{"bump at 5", "1", "x+exp(50*(x-5))"},
		{"bump on a quadratic", "2*x", "x^2+exp(60*(x-6))"},
		{"bump on a trig primitive", "cos(x)", "sin(x)+exp(100*(x-3))"},
	}
	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			ver := VerifyByDifferentiation(tc.integrand, tc.wrong, "x")
			if ver.Certifies() {
				t.Fatalf("a sampled numeric agreement certified %q as an antiderivative of %q: %q", tc.wrong, tc.integrand, ver.Details)
			}
			if x3lnaClaimsVerified(ver.Details) {
				t.Errorf("the Details claim a verification: %q", ver.Details)
			}
			if !ver.NumericallyConsistent() {
				t.Errorf("kind = %v, want numerically-consistent (%q)", ver.Kind(), ver.Details)
			}
			// It keeps shipping exactly as before, labelled pending review.
			if !ver.AcceptsUnskipped() || !ver.Unreviewed() || ver.Refuted() {
				t.Errorf("a numerically consistent record must ship unreviewed: unskipped=%v unreviewed=%v refuted=%v",
					ver.AcceptsUnskipped(), ver.Unreviewed(), ver.Refuted())
			}
			if successSemantics(ver) != IntegrationSemanticElementaryPendingReview {
				t.Errorf("semantics = %v, want pending review", successSemantics(ver))
			}
		})
	}
}

// Positive controls: the symbolic reduction is incomplete (Ferratica-eln7), the answer is
// correct, and the oracle confirms it. It must still ship, now as a numerically consistent record.
func TestNumericRescueConfirmsACorrectAnswerWithoutCertifyingX3lna(t *testing.T) {
	cases := []struct{ integrand, answer string }{
		{"1/sqrt(4-x^2)", "arcsin(x/2)"},
		{"1/sqrt(2-x^2)", "arcsin(2*x/sqrt(8))"},
		{"1/x", "log(abs(x))"},
	}
	for _, tc := range cases {
		t.Run(tc.integrand, func(t *testing.T) {
			ver := VerifyByDifferentiation(tc.integrand, tc.answer, "x")
			if !ver.NumericallyConsistent() {
				t.Fatalf("kind = %v for %q vs %q, want numerically-consistent: %q", ver.Kind(), tc.integrand, tc.answer, ver.Details)
			}
			if !ver.AcceptsUnskipped() || ver.Certifies() {
				t.Errorf("must ship (unskipped=%v) without certifying (certifies=%v)", ver.AcceptsUnskipped(), ver.Certifies())
			}
			if x3lnaClaimsVerified(ver.Details) || !strings.Contains(ver.Details, "not a certificate") {
				t.Errorf("Details must say it is not a certificate and must not claim verification: %q", ver.Details)
			}
		})
	}
}

// The dependent-trig block (the tower holds tangents of unrelated arguments, so the field comparison
// is skipped) also confirmed by the same real-axis sample.
func TestNumericDependentTrigPassIsNotACertificateX3lna(t *testing.T) {
	const integrand = "(1+tan(x)^2)*tan(x^2)+2*x*tan(x)*(1+tan(x^2)^2)"
	for _, answer := range []string{
		"tan(x)*tan(x^2)",                 // correct
		"tan(x)*tan(x^2)+x/1000000000000", // wrong by 1e-12, below the tolerance
	} {
		ver := VerifyByDifferentiation(integrand, answer, "x")
		if ver.Certifies() || x3lnaClaimsVerified(ver.Details) {
			t.Errorf("%q: a numeric sample certified: %q", answer, ver.Details)
		}
		if !ver.NumericallyConsistent() {
			t.Errorf("%q: kind = %v, want numerically-consistent (%q)", answer, ver.Kind(), ver.Details)
		}
	}
	// Control: a decisive disagreement is still a refutation.
	if ver := VerifyByDifferentiation(integrand, "tan(x)*tan(x^2)+x", "x"); !ver.Refuted() {
		t.Errorf("a wrong trig primitive must stay refuted, got %v (%q)", ver.Kind(), ver.Details)
	}
}

// Controls: the oracle still refutes a decisive disagreement, and an exact field verdict is untouched.
func TestNumericRescueKeepsRefutationAndExactVerdictsX3lna(t *testing.T) {
	for _, c := range [][2]string{{"1", "2*x"}, {"1/sqrt(4-x^2)", "arcsin(x/2)+x"}, {"1/x", "log(abs(x))+x"}} {
		if ver := VerifyByDifferentiation(c[0], c[1], "x"); !ver.Refuted() {
			t.Errorf("%q vs %q: want refuted, got %v (%q)", c[0], c[1], ver.Kind(), ver.Details)
		}
	}
	for _, c := range [][2]string{{"1/(x-3)", "log(x-3)"}, {"2*x/(x^2-1)", "log(x^2-1)"}, {"log(x)", "x*log(x)-x"}} {
		if ver := VerifyByDifferentiation(c[0], c[1], "x"); !ver.Certifies() {
			t.Errorf("%q vs %q: the exact field verdict must still certify, got %v (%q)", c[0], c[1], ver.Kind(), ver.Details)
		}
	}
}

// The five branch-safe numeric sites of preExactCandidateVerify (the hang guards of
// Ferratica-0965) return a numerically consistent record, not a verified one, and do not
// hard-decline a candidate they confirm.
func TestPreExactCandidateVerifyNumericSitesAreNotCertificatesX3lna(t *testing.T) {
	cases := []struct{ site, expr, formatted string }{
		{"degree>=3 radical tower", "1/(1+x^(1/3))", "3/2*x^(2/3) - 3*x^(1/3) + 3*log(1 + x^(1/3))"},
		{"parametric degree>=3 radical tower", "1/(a+x^(1/3))", "3*(x^(2/3)/2 - a*x^(1/3) + a^2*log(a + x^(1/3)))"},
		{"multi-radical compositum", "1/(sqrt(1+x)*sqrt(1-x))", "arcsin(x)"},
		{"fractional power of a transcendental", "cos(x)^(1/3)*sin(x)", "-3/4*cos(x)^(4/3)"},
		{"parametric fractional transcendental power", "(a^2-4*cos(x)^2)^(3/4)*sin(2*x)", "(a^2-4*cos(x)^2)^(7/4)/7"},
	}
	for _, tc := range cases {
		t.Run(tc.site, func(t *testing.T) {
			ver, declineHard := preExactCandidateVerify(tc.expr, tc.formatted, "x")
			if declineHard {
				t.Fatalf("a numerically confirmed candidate must not hard-decline")
			}
			if ver == nil || ver.Certifies() || x3lnaClaimsVerified(ver.Details) {
				t.Fatalf("the numeric site returned a certificate: %+v", ver)
			}
			if !ver.NumericallyConsistent() || !ver.AcceptsUnskipped() {
				t.Fatalf("kind = %v, want numerically-consistent: %q", ver.Kind(), ver.Details)
			}
		})
	}
}

// acceptPreExactCandidate classifies a numerically consistent record inconclusive: the exact field
// certificate of the shipped string comes first (3a); a route on the reviewed allowlist with a theorem
// text, and a route with a theorem text that is not, take steps (4) and (4b) exactly as they do for any
// inconclusive check (a sample is no weaker evidence than none); and a route with no theorem text ships the
// sampled record itself, pending review (4c). A wrong primitive is still turned away by the independent
// refuter.
func TestAcceptPreExactCandidateNumericallyConsistentX3lna(t *testing.T) {
	sampled := newNumericallyConsistent("numerically consistent by real-axis finite difference (not a certificate): stub")
	if got, _ := classifyPreExactVerification(sampled, false); got != preExactInconclusive {
		t.Fatalf("classifyPreExactVerification = %v, want inconclusive: a sample is not a verification", got)
	}
	// An exact field certificate applies: the record upgrades to a genuine verification.
	d := acceptPreExactCandidate(preExactAcceptance{Method: "test-route", Expr: "cos(x)/(1+sin(x))", Formatted: "log(1+sin(x))", Variable: "x", Ver: sampled})
	if !d.Accepted || !d.Verification.Certifies() {
		t.Fatalf("expected the exact field certificate of the shipped string, got accepted=%v %v (%s)", d.Accepted, d.Verification.Kind(), d.Reason)
	}
	// A single fourth root now receives an exact field certificate.
	const quarticRootIntegrand = "1/(1+x^(1/4))"
	const quarticRootPrimitive = "4/3*x^(3/4) - 2*x^(1/2) + 4*x^(1/4) - 4*log(1 + x^(1/4))"
	d = acceptPreExactCandidate(preExactAcceptance{Method: "test-route", Expr: quarticRootIntegrand, Formatted: quarticRootPrimitive, Variable: "x", Ver: sampled})
	if !d.Accepted || !d.Verification.Certifies() {
		t.Fatal("missing fourth-root certificate")
	}
	// An even fourth root with an independent square root and no function call is a genuine
	// sampled-only candidate for all three theorem policies: the radical tower certificate does not
	// model the pair, and the kernel-substitution certificate (Ferratica-l006o) is tried only
	// with a call (with 1/(1+x^(1/4)), the log of its answer would let it certify the pair).
	const mixedInput = "x^(1/4)+sqrt(x+1)"
	const mixedAnswer = "(4/5)*x^(5/4)+(2/3)*(x+1)^(3/2)"
	d = acceptPreExactCandidate(preExactAcceptance{Method: "test-route", Expr: mixedInput, Formatted: mixedAnswer, Variable: "x", Ver: sampled})
	if !d.Accepted {
		t.Fatalf("correct candidate declined: %s", d.Reason)
	}
	if d.Verification.Certifies() || !d.Verification.NumericallyConsistent() {
		t.Fatalf("expected the sampled record to ship uncertified, got %v (%s)", d.Verification.Kind(), d.Reason)
	}
	if successSemantics(d.Verification) != IntegrationSemanticElementaryPendingReview {
		t.Fatalf("semantics = %v, want pending review", successSemantics(d.Verification))
	}
	// A route with theorem text that is not on the allowlist: the default pending-review record (4b).
	const unreviewed = "test-route-not-allowlisted"
	if soundPreExactTheorems[unreviewed] {
		t.Fatalf("test premise: %s must not be allowlisted", unreviewed)
	}
	d = acceptPreExactCandidate(preExactAcceptance{Method: unreviewed, TheoremDetails: "t", Expr: mixedInput, Formatted: mixedAnswer, Variable: "x", Ver: sampled})
	if !d.Accepted || d.Verification.Certifies() || !d.Verification.Unreviewed() {
		t.Fatalf("an unreviewed route with theorem text must ship pending review, got accepted=%v %v (%s)", d.Accepted, d.Verification.Kind(), d.Reason)
	}
	// A reviewed route with theorem text: its theorem certificate, as for any inconclusive check.
	var reviewed string
	for method := range soundPreExactTheorems {
		if reviewed == "" || method < reviewed {
			reviewed = method
		}
	}
	d = acceptPreExactCandidate(preExactAcceptance{Method: reviewed, TheoremDetails: "t", Expr: mixedInput, Formatted: mixedAnswer, Variable: "x", Ver: sampled})
	if !d.Accepted || !strings.HasPrefix(d.Verification.Details, theoremCertificatePrefix) {
		t.Fatalf("a reviewed route must ship its theorem certificate, got accepted=%v %q (%s)", d.Accepted, d.Verification.Details, d.Reason)
	}
	// The same reviewed route on a candidate whose exact field certificate WOULD apply: step (3a) is
	// skipped for a sample on a reviewed theorem (it only doubled the cost; the sample never reached
	// (3a) when it was spelled verified), and the reviewed theorem certifies it.
	d = acceptPreExactCandidate(preExactAcceptance{Method: reviewed, TheoremDetails: "t", Expr: "cos(x)/(1+sin(x))", Formatted: "log(1+sin(x))", Variable: "x", Ver: sampled})
	if !d.Accepted || !d.Verification.Certifies() || !strings.HasPrefix(d.Verification.Details, theoremCertificatePrefix) {
		t.Fatalf("a sample on a reviewed theorem must ship the theorem certificate without the exact field build, got accepted=%v %q (%s)", d.Accepted, d.Verification.Details, d.Reason)
	}
	// A wrong primitive is declined by the independent refuter whatever the sampled record says, on every
	// one of those roads.
	for _, method := range []string{"test-route", unreviewed, reviewed} {
		d = acceptPreExactCandidate(preExactAcceptance{Method: method, TheoremDetails: "t", Expr: quarticRootIntegrand,
			Formatted: quarticRootPrimitive + " + x", Variable: "x", Ver: sampled})
		if d.Accepted {
			t.Fatalf("%s: a wrong primitive was accepted on a numerically consistent record: %s", method, d.Reason)
		}
	}
}

// A numerically consistent inner record is not inner evidence by itself: several outer routes turn
// inner evidence into an "exact transformation ... certified inner verification" record. The exact
// field certificate of the (image, inner answer) pair is.
func TestInnerOutcomeEvidenceRejectsNumericallyConsistentRecordX3lna(t *testing.T) {
	inner := func(formatted string) *IntegrationOutcome {
		return &IntegrationOutcome{
			Status:    IntegrationStatusSuccess,
			Formatted: formatted,
			Certificate: &IntegrationCertificate{
				Engine: "test", Method: "test",
				Verification: newNumericallyConsistent("numerically consistent by real-axis finite difference (not a certificate): stub"),
			},
		}
	}
	if ok, why := innerOutcomeEvidence(inner("(a+x)^5/5")); ok {
		t.Fatalf("a numerically consistent inner record counted as evidence: %s", why)
	}
	if ok, why := innerOutcomeEvidenceFor("(a+x)^4", "x", inner("(a+x)^5/5")); !ok || !strings.Contains(why, "certified exactly") {
		t.Fatalf("expected the exact certificate of the image pair, got ok=%v: %s", ok, why)
	}
	if ok, why := innerOutcomeEvidenceFor("(a+b*x)^4+c", "x", inner("(a+b*x)^5/(5*b)+c*x")); ok {
		t.Fatalf("a three-parameter numerically consistent inner answer counted as evidence without a certificate: %s", why)
	}
	if ok, why := innerOutcomeEvidenceFor("(a+x)^4", "x", inner("(a+x)^5/5+(a-3)*(a-101)*x")); ok {
		t.Fatalf("a wrong inner answer counted as evidence: %s", why)
	}
}

// The RUBI comparison harness has no label channel; it accepts a numerically consistent record by an
// explicit policy (rubiCertifiedOrSampled, shared with the two-tuple pass of Ferratica-ngb1i), so corpus counts do not move when a numeric pass
// stops being a certificate. Nothing else is accepted: a route recomputation, a pending-review record and a
// skip stay declined (TestRubiHarnessAcceptsOnlyACertificate).
func TestRubiHarnessPolicyAcceptsNumericallyConsistentX3lna(t *testing.T) {
	for _, tc := range []struct {
		name string
		ver  *VerificationResult
		want bool
	}{
		{"nil", nil, false},
		{"verified", newVerified("ok"), true},
		{"numerically consistent", newNumericallyConsistent("n"), true},
		{"instantiated", newInstantiated("i"), true},
		{"skipped", newSkipped("skipped: x"), false},
		{"route recomputation", newRouteRecomputation("r"), false},
		{"pending review", pendingReviewRecord("p"), false},
		{"inconclusive", newInconclusive(nil, "?"), false},
		{"refuted", newRefuted(nil, "no"), false},
	} {
		if got := rubiCertifiedOrSampled(tc.ver); got != tc.want {
			t.Errorf("%s: rubiCertifiedOrSampled = %v, want %v", tc.name, got, tc.want)
		}
	}
	restore := stubRubiVerifyCandidate(newNumericallyConsistent("n"))
	defer restore()
	for _, p := range []struct{ integrand, result string }{
		{"x", "x^2/2"}, {"cos(x)", "sin(x)"}, {"exp(x)*x", "exp(x)*(x - 1)"},
	} {
		if !rubiVerifiesIfCheap(p.integrand, p.result, "x") {
			t.Errorf("rubiVerifiesIfCheap must accept a numerically consistent record for %s", p.integrand)
		}
	}
}

// vxfvl. The integrand is never rewritten: a sample where it is a real-domain error is skipped.
func TestNumericOracleDoesNotRewriteIntegrandLogsVxfvl(t *testing.T) {
	cases := []struct{ name, integrand, wrong string }{
		{"reported: log of a negative constant", "log(-1)", "0"},
		{"reported: log(-x) against the log(x) primitive", "log(-x)", "x*log(x)-x"},
		{"log(-2) against x*log(2)", "log(-2)", "x*log(2)"},
		{"x*log(-1) against 0", "x*log(-1)", "0"},
		{"log of an everywhere-negative argument", "log(-x^2-1)", "x*log(x^2+1)-2*x+2*arctan(x)"},
	}
	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			if v := verifyAntiderivativeNumericVerdict(tc.integrand, tc.wrong, "x", nil); v == numericDerivativePass {
				t.Errorf("the oracle passed %q against %q: it compared a rewritten integrand", tc.wrong, tc.integrand)
			}
			ver := VerifyByDifferentiation(tc.integrand, tc.wrong, "x")
			if ver.AcceptsUnskipped() {
				t.Errorf("accepted: kind=%v %q", ver.Kind(), ver.Details)
			}
		})
	}
}

// Direct oracle pins: a log in an additive position with a variable-free coefficient is still read as
// log|g|, so the standard antiderivative convention keeps verifying; a log anywhere else is not.
func TestNumericOracleAdditiveLogConventionVxfvl(t *testing.T) {
	pass := []struct {
		name, integrand, answer string
		params                  []string
	}{
		{"1/(x-3), argument negative on the whole range", "1/(x-3)", "log(x-3)", nil},
		{"2x/(x^2-1), argument changes sign", "2*x/(x^2-1)", "log(x^2-1)", nil},
		{"constant coefficient", "3/(x-3)", "3*log(x-3)", nil},
		{"constant on the right", "3/(x-3)", "log(x-3)*3", nil},
		{"constant divisor", "1/(2*(x-3))", "log(x-3)/2", nil},
		{"parameter coefficient", "a/(x-3)", "a*log(x-3)", []string{"a"}},
		{"nested constant factors", "2*a/(x-3)", "2*a*log(x-3)", []string{"a"}},
		{"constant factors and divisor", "a/(2*(x-3))", "a*log(x-3)/2", []string{"a"}},
		{"unary minus", "-1/(x-3)", "-log(x-3)", nil},
		{"difference of logs", "1/(x-3)-1/(x-4)", "log(x-3)-log(x-4)", nil},
		{"log in a sum with a polynomial", "1/(x-3)+2*x", "x^2+log(x-3)", nil},
		{"ln spelling", "1/(x-3)", "ln(x-3)", nil},
		{"log(-x) integrand, answer defined where it is", "log(-x)", "x*log(-x)-x", nil},
		{"non-additive log is tested where it is real", "log(x)", "x*log(x)-x", nil},
	}
	for _, tc := range pass {
		t.Run("pass/"+tc.name, func(t *testing.T) {
			if v := verifyAntiderivativeNumericVerdict(tc.integrand, tc.answer, "x", tc.params); v != numericDerivativePass {
				t.Errorf("verdict = %v, want pass", v)
			}
		})
	}
	notPass := []struct{ name, integrand, answer string }{
		{"integrand log(-x) against a primitive of log(x)", "log(-x)", "x*log(x)-x"},
		{"log(-1) is not log(1)", "log(-1)", "0"},
		{"a log inside a product with the variable is not rewritten", "log(x-3)", "(x-3)*log(x-3)-x"},
		{"a log in a denominator is not rewritten", "1/log(-x)", "x/log(-x)"},
	}
	for _, tc := range notPass {
		t.Run("not-pass/"+tc.name, func(t *testing.T) {
			if v := verifyAntiderivativeNumericVerdict(tc.integrand, tc.answer, "x", nil); v == numericDerivativePass {
				t.Errorf("verdict = pass, want abstain or fail")
			}
		})
	}
	// A sign carrier multiplies a log by +-1, locally constant, so the log|.| convention applies inside it:
	// s*log|x| is a primitive of s/x and not of 1/x (it is wrong for x < 0). The oracle must be able to
	// evaluate the candidate on x < 0 to see that; it abstained, and a route trusting an exact image
	// certificate when the gate abstains shipped the Rioboo primitive of log(sin(x))/(1+sin(x)) that is wrong
	// on (pi/2, pi) (TestRiobooLosslessPartition_ReportedIntegralKeepsEveryTerm).
	if v := verifyAntiderivativeNumericVerdict("sqrt(x^2)/x/x", "sqrt(x^2)/x*log(x)", "x", nil); v != numericDerivativePass {
		t.Errorf("s*log|x| is a primitive of s/x: verdict = %v, want pass", v)
	}
	if v := verifyAntiderivativeNumericVerdict("1/x", "sqrt(x^2)/x*log(x)", "x", nil); v != numericDerivativeFail {
		t.Errorf("s*log|x| is not a primitive of 1/x (wrong for x < 0): verdict = %v, want fail", v)
	}
	// A wrong answer is still refuted where the log is real.
	if v := verifyAntiderivativeNumericVerdict("log(x)", "x*log(x)", "x", nil); v != numericDerivativeFail {
		t.Errorf("x*log(x) is not a primitive of log(x): verdict = %v, want fail", v)
	}
	if v := verifyAntiderivativeNumericVerdict("1/(x-3)", "2*log(x-3)", "x", nil); v != numericDerivativeFail {
		t.Errorf("2*log(x-3) is not a primitive of 1/(x-3): verdict = %v, want fail", v)
	}
}

// wrapAdditiveLogTermsInAbs without a local-constancy test wraps exactly the logs that are additive terms
// of the candidate with a coefficient free of the variable, and nothing else.
func TestWrapAdditiveLogTermsInAbsVxfvl(t *testing.T) {
	cases := []struct{ src, variable, want string }{
		{"log(x)", "x", "log(abs(x))"},
		{"ln(x-3)", "x", "ln(abs(x-3))"},
		{"2*log(x)", "x", "2*log(abs(x))"},
		{"log(x)*a", "x", "log(abs(x))*a"},
		{"log(x)/3", "x", "log(abs(x))/3"},
		{"a*log(x)/3", "x", "a*log(abs(x))/3"},
		{"2*a*log(x)", "x", "2*a*log(abs(x))"},
		{"-log(x)", "x", "-log(abs(x))"},
		{"log(x)-log(x+1)", "x", "log(abs(x))-log(abs(x+1))"},
		{"x*log(x)-x+log(x+1)", "x", "x*log(x)-x+log(abs(x+1))"},
		{"pi*log(x)", "x", "pi*log(abs(x))"},
		{"log(2)*log(x)", "x", "log(2)*log(abs(x))"},
		{"t*log(x)", "x", "t*log(abs(x))"},
		{"log(log(x))", "x", "log(abs(log(x)))"},
		// a coefficient that depends on the variable is not wrapped here, however it is spelled: the
		// oracle decides those per sample (TestWrapAdditiveLogTermsPerSampleCoefficientVxfvl)
		{"sqrt(x^2)/x*log(x)", "x", "sqrt(x^2)/x*log(x)"},
		{"-(sqrt(x^2)/x)*log(x)", "x", "-(sqrt(x^2)/x)*log(x)"},
		{"sqrt(sin(x)^2)/sin(x)*(log(x)+x*log(x))", "x", "sqrt(sin(x)^2)/sin(x)*(log(x)+x*log(x))"},
		{"sqrt(x^2)*log(x)", "x", "sqrt(x^2)*log(x)"},
		{"(x/x)*log(x)", "x", "(x/x)*log(x)"},
		// a constant factor around a sum: the coefficient c of every log in c*(log(g) + h) is c
		{"3*(log(x)+x)", "x", "3*(log(abs(x))+x)"},
		{"(log(x)+1)/2", "x", "(log(abs(x))+1)/2"},
		// not additive-with-a-constant-coefficient: untouched
		{"x*log(x)", "x", "x*log(x)"},
		{"log(x)*x", "x", "log(x)*x"},
		{"log(x)/x", "x", "log(x)/x"},
		{"x/log(x)", "x", "x/log(x)"},
		{"a/log(x)", "x", "a/log(x)"},
		{"log(x)^2", "x", "log(x)^2"},
		{"x^log(x)", "x", "x^log(x)"},
		{"exp(log(x))", "x", "exp(log(x))"},
		{"sin(log(x))", "x", "sin(log(x))"},
		{"log(x)*log(x)", "x", "log(x)*log(x)"},
		{"t*log(t)", "t", "t*log(t)"},
		// a constant term (argument and coefficient both free of x) has derivative 0 either way
		{"t*log(x)+t*log(t)", "x", "t*log(abs(x))+t*log(abs(t))"},
	}
	for _, tc := range cases {
		t.Run(tc.src+"/"+tc.variable, func(t *testing.T) {
			parsed, errs := parser.Parse(tc.src)
			if len(errs) > 0 || parsed == nil {
				t.Fatalf("parse %q: %v", tc.src, errs)
			}
			before := formatExpr(parsed)
			got := formatExpr(wrapAdditiveLogTermsInAbs(parsed, tc.variable, nil))
			wantAST, werrs := parser.Parse(tc.want)
			if len(werrs) > 0 || wantAST == nil {
				t.Fatalf("parse want %q: %v", tc.want, werrs)
			}
			if want := formatExpr(wantAST); got != want {
				t.Errorf("wrap(%q) = %q, want %q", tc.src, got, want)
			}
			if after := formatExpr(parsed); after != before {
				t.Errorf("the input was mutated: %q -> %q", before, after)
			}
		})
	}
	var none ast.Expr
	if wrapAdditiveLogTermsInAbs(none, "x", nil) != nil {
		t.Errorf("a nil expression stays nil")
	}
}

// With a local-constancy test, a log whose coefficient depends on the variable is wrapped exactly when
// the test accepts that coefficient, and the test is handed the whole coefficient c of c*log(g): the
// product of the factors over the divisors, nothing else.
func TestWrapAdditiveLogTermsPerSampleCoefficientVxfvl(t *testing.T) {
	cases := []struct {
		src                       string
		wantCoefficients          []string // as passed to the test, in order
		wantIfConstant, wantIfNot string
	}{
		{"x*log(x)", []string{"x"}, "x*log(abs(x))", "x*log(x)"},
		{"log(x)*x", []string{"x"}, "log(abs(x))*x", "log(x)*x"},
		{"log(x)/x", []string{"1/x"}, "log(abs(x))/x", "log(x)/x"},
		{"sqrt(x^2)/x*log(x)", []string{"sqrt(x^2)/x"}, "sqrt(x^2)/x*log(abs(x))", "sqrt(x^2)/x*log(x)"},
		{"2*x*log(x)/(x+1)", []string{"1/(x+1)*2*x"}, "2*x*log(abs(x))/(x+1)", "2*x*log(x)/(x+1)"},
		// the coefficient of a log inside a sum is the factor around the sum
		{"sqrt(x^2)/x*(log(x)+x*log(x))", []string{"sqrt(x^2)/x", "sqrt(x^2)/x*x"}, "sqrt(x^2)/x*(log(abs(x))+x*log(abs(x)))", "sqrt(x^2)/x*(log(x)+x*log(x))"},
		// a variable-free coefficient never consults the test
		{"3*log(x)", nil, "3*log(abs(x))", "3*log(abs(x))"},
	}
	for _, tc := range cases {
		t.Run(tc.src, func(t *testing.T) {
			parsed, errs := parser.Parse(tc.src)
			if len(errs) > 0 || parsed == nil {
				t.Fatalf("parse %q: %v", tc.src, errs)
			}
			canon := func(src string) string {
				e, errs := parser.Parse(src)
				if len(errs) > 0 || e == nil {
					t.Fatalf("parse %q: %v", src, errs)
				}
				return formatExpr(e)
			}
			var seen []string
			gotConstant := formatExpr(wrapAdditiveLogTermsInAbs(parsed, "x", func(c ast.Expr) bool {
				seen = append(seen, formatExpr(c))
				return true
			}))
			if gotConstant != canon(tc.wantIfConstant) {
				t.Errorf("accepting the coefficient: %q, want %q", gotConstant, canon(tc.wantIfConstant))
			}
			var want []string
			for _, c := range tc.wantCoefficients {
				want = append(want, canon(c))
			}
			if strings.Join(seen, "|") != strings.Join(want, "|") {
				t.Errorf("coefficients handed to the test: %v, want %v", seen, want)
			}
			gotRejected := formatExpr(wrapAdditiveLogTermsInAbs(parsed, "x", func(ast.Expr) bool { return false }))
			if gotRejected != canon(tc.wantIfNot) {
				t.Errorf("rejecting the coefficient: %q, want %q", gotRejected, canon(tc.wantIfNot))
			}
		})
	}
}

// coefficientLocallyConstantAt compares pi*|c'| with the threshold on the central difference at the
// sample: a constant in disguise passes, a coefficient with a real slope or a jump does not, and one that
// does not evaluate claims nothing.
func TestCoefficientLocallyConstantAtVxfvl(t *testing.T) {
	const h = 1e-5
	threshold := 0.1 * 1e-4 * 2
	cases := []struct {
		c    string
		x0   float64
		want bool
	}{
		{"x/x", -1.3, true},
		{"sqrt(x^2)/x", -1.3, true},
		{"sqrt(x^2)/x", 0.8, true},
		{"sqrt(x^2)/x", 3e-6, false}, // the sign jumps inside the difference quotient
		{"x", 0.8, false},
		{"2*x+1", -0.4, false},
		{"1/x", 0.7, false},
		{"x/1000000000", 0.7, true}, // pi*1e-9 is far below the threshold
		{"sin(x)^2+cos(x)^2", 0.9, true},
		{"sqrt(x)", -0.5, false}, // does not evaluate on the real axis: nothing is claimed
	}
	for _, tc := range cases {
		e, errs := parser.Parse(tc.c)
		if len(errs) > 0 || e == nil {
			t.Fatalf("parse %q: %v", tc.c, errs)
		}
		if got := coefficientLocallyConstantAt(e, map[string]float64{}, "x", tc.x0, h, threshold); got != tc.want {
			t.Errorf("c = %s at x0 = %v: %v, want %v", tc.c, tc.x0, got, tc.want)
		}
	}
}

// vxfvl, the identity D(c*log g) - D(c*log|g|) = i*pi*c' on g < 0, at the oracle. A coefficient that is
// locally constant keeps the log|.| reading; one with a slope does not, so the sample is skipped as a
// domain error and the candidate is not compared as a different function.
func TestNumericOracleCoefficientSlopeVxfvl(t *testing.T) {
	// c = (x-3) has slope 1: (x-3)*log(x-3) on (-2, 2) has x-3 < 0 everywhere. The wrapped reading
	// (x-3)*log|x-3| has derivative log|x-3| + 1 = log((x-3)^2)/2 + 1, which would Pass the real integrand;
	// the principal-branch derivative log(x-3) + 1 is that plus i*pi, so the candidate is not a primitive
	// of the real integrand and must not Pass through the wrap.
	if v := verifyAntiderivativeNumericVerdict("log((x-3)^2)/2+1", "(x-3)*log(x-3)", "x", nil); v == numericDerivativePass {
		t.Errorf("a coefficient with a slope was read as log|.|: verdict = pass")
	}
	// The same candidate written with the argument positive on the range is an ordinary Pass.
	if v := verifyAntiderivativeNumericVerdict("log(3-x)+1", "(x-3)*log(3-x)", "x", nil); v != numericDerivativePass {
		t.Errorf("(x-3)*log(3-x) is a primitive of log(3-x)+1 on x < 3: verdict = %v, want pass", v)
	}
	// x*log(x) against log(x)+1: genuinely compared where log(x) is real (x > 0) and skipped elsewhere.
	if v := verifyAntiderivativeNumericVerdict("log(x)+1", "x*log(x)", "x", nil); v != numericDerivativePass {
		t.Errorf("x*log(x) is a primitive of log(x)+1 for x > 0: verdict = %v, want pass", v)
	}
	if v := verifyAntiderivativeNumericVerdict("log(x)+2", "x*log(x)", "x", nil); v != numericDerivativeFail {
		t.Errorf("x*log(x) is not a primitive of log(x)+2: verdict = %v, want fail", v)
	}
	// A constant in disguise keeps the reading: (x/x)*log(x) is 1*log(x), wrong for x < 0 against -1/x
	// only if the candidate is evaluable there.
	if v := verifyAntiderivativeNumericVerdict("1/x", "(x/x)*log(x)", "x", nil); v != numericDerivativePass {
		t.Errorf("(x/x)*log(x) is a primitive of 1/x: verdict = %v, want pass", v)
	}
	if v := verifyAntiderivativeNumericVerdict("-1/x", "(x/x)*log(x)", "x", nil); v != numericDerivativeFail {
		t.Errorf("(x/x)*log(x) is not a primitive of -1/x: verdict = %v, want fail", v)
	}
}

// The disguised constant that motivated the per-sample test: the primitive of
// sqrt(sin(2x))/sqrt(cos(x) sin(x)^3) is a long coefficient, constant but not syntactically so, times a log
// whose argument is negative on the whole real line. Reading that log as log|.| is what lets the real
// oracle confirm it (TestTrigRadicalMultipleAngleFamily).
func TestNumericOracleConfirmsDisguisedConstantCoefficientVxfvl(t *testing.T) {
	const integrand = "sqrt(sin(2*x))/sqrt(cos(x)*sin(x)^3)"
	got, err := IntegrateString(integrand, "x", NoOpTracer{})
	if err != nil || isNonElementaryOutputString(got) || strings.TrimSpace(got) == "" {
		t.Fatalf("no primitive for %s: %q (%v)", integrand, got, err)
	}
	if !verifyAntiderivativeNumeric(integrand, got, "x", nil) {
		t.Errorf("the real oracle does not confirm the primitive of %s: %.300s", integrand, got)
	}
	// The same primitive with the sign flipped is refuted, not abstained on.
	if v := verifyAntiderivativeNumericVerdict(integrand, "-("+got+")", "x", nil); v != numericDerivativeFail {
		t.Errorf("the negated primitive of %s must be refuted: verdict = %v", integrand, v)
	}
}

// The dependent-trig oracle compares the two ASTs as parsed: it never rewrites a log, so an integrand
// that is a real-domain error at every sample is simply not verified.
func TestNumericTrigDifferenceVerifyDoesNotRewriteLogsVxfvl(t *testing.T) {
	parse := func(src string) ast.Expr {
		e, errs := parser.Parse(src)
		if len(errs) > 0 || e == nil {
			t.Fatalf("parse %q: %v", src, errs)
		}
		return e
	}
	if verified, refuted := numericTrigDifferenceVerify(parse("log(-1)"), parse("0"), "x"); verified || refuted {
		t.Errorf("log(-1) was compared as if it were real: verified=%v refuted=%v", verified, refuted)
	}
	if verified, _ := numericTrigDifferenceVerify(parse("cos(x)"), parse("sin(x)"), "x"); !verified {
		t.Errorf("control: sin is a primitive of cos")
	}
}

// The verdict's name and its place in the predicates: it ships (Valid, AcceptsUnskipped), is unreviewed,
// and is never a certificate.
func TestNumericallyConsistentVerdictPredicatesX3lna(t *testing.T) {
	rec := newNumericallyConsistent("numerically consistent by real-axis finite difference (not a certificate): stub")
	if rec.Kind() != VerdictNumericallyConsistent || rec.Kind().String() != "numerically-consistent" {
		t.Fatalf("kind = %v (%q)", rec.Kind(), rec.Kind().String())
	}
	if !rec.Valid || rec.Skipped {
		t.Errorf("legacy flags (Valid, Skipped) = (%v, %v), want (true, false)", rec.Valid, rec.Skipped)
	}
	if !rec.NumericallyConsistent() || rec.Certifies() || rec.Refuted() || rec.IsSkipped() {
		t.Errorf("predicates disagree with the verdict")
	}
	if !rec.AcceptsUnskipped() || !rec.AcceptsUncertified() || !rec.Unreviewed() {
		t.Errorf("it must ship (unskipped=%v uncertified=%v) and be unreviewed (%v)", rec.AcceptsUnskipped(), rec.AcceptsUncertified(), rec.Unreviewed())
	}
	var none *VerificationResult
	if none.NumericallyConsistent() {
		t.Errorf("a nil record is not numerically consistent")
	}
	if newVerified("x").NumericallyConsistent() || pendingReviewRecord("x").NumericallyConsistent() ||
		newRouteRecomputation("x").NumericallyConsistent() {
		t.Errorf("only the numerically consistent verdict answers NumericallyConsistent()")
	}
}

// The exponential-carrier split accepts an answer on whatever real differentiation accepts and used to
// stamp newVerified("checked against the original integrand (exact differentiation or complex AD)") on
// every one of them, so a finite-difference sample or a route recomputation was labelled proved. The
// outcome now carries the record that accepted the answer (Ferratica-x3lna): Certifies() only when
// that record does.
func TestExpCarrierSplitLabelFollowsTheRecordX3lna(t *testing.T) {
	stub := func(rec *VerificationResult) (restore func()) {
		prev := expCarrierVerify
		expCarrierVerify = func(string, string, string) *VerificationResult { return rec }
		return func() { expCarrierVerify = prev }
	}
	run := func(t *testing.T, expr string) *IntegrationOutcome {
		t.Helper()
		out, ok := expCarrierSplitFallbackOutcome(expr, "x", nil, nil, NoOpTracer{})
		if !ok || out == nil || out.Certificate == nil {
			t.Fatalf("%s: the split did not ship (ok=%v)", expr, ok)
		}
		return out
	}
	for _, expr := range []string{"sinh(x)^2/(1+x)^3", "cosh(x)/(2+x)^2", "x*sinh(x)^2/(1+x)^3"} {
		t.Run(expr, func(t *testing.T) {
			for _, tc := range []struct {
				name    string
				rec     *VerificationResult
				certify bool
			}{
				{"verified", newVerified("real differentiation"), true},
				{"numerically consistent", newNumericallyConsistent("numerically consistent by real-axis finite difference (not a certificate): stub"), false},
				{"route recomputation", newRouteRecomputation("route recomputation: stub"), false},
				{"pending review", pendingReviewRecord("pending review: stub"), false},
			} {
				restore := stub(tc.rec)
				out := run(t, expr)
				restore()
				if out.Certificate.Method != "exp-carrier-split" || out.Status != IntegrationStatusSuccess {
					t.Fatalf("%s: method %q status %v", tc.name, out.Certificate.Method, out.Status)
				}
				if out.Certificate.Verification != tc.rec {
					t.Errorf("%s: the outcome must carry the record that accepted the answer, got %+v", tc.name, out.Certificate.Verification)
				}
				if out.Certificate.Verified != tc.certify {
					t.Errorf("%s: Certificate.Verified = %v, want %v", tc.name, out.Certificate.Verified, tc.certify)
				}
				if got := semanticsArePendingReview(out.Semantics); got != !tc.certify {
					t.Errorf("%s: Semantics = %v; pending review expected exactly when the record does not certify", tc.name, out.Semantics)
				}
				// The answer is written with Shi/Chi or Ei, so a pending label claims no elementarity (Ferratica-ksb37).
				if out.Semantics == IntegrationSemanticElementaryPendingReview && containsNamedSpecialFunction(out.Formatted) {
					t.Errorf("%s: special-function answer %q labelled elementary", tc.name, out.Formatted)
				}
				if !tc.certify && strings.Contains(out.Certificate.Reason, "was checked against the original integrand") {
					t.Errorf("%s: the Reason claims a check the record does not carry: %q", tc.name, out.Certificate.Reason)
				}
			}
			// A rejected differentiation record is replaced by the complex-AD certificate, as before, and the
			// outcome carries THAT certificate, not the stub.
			restore := stub(newRefuted(nil, "stub"))
			out := run(t, expr)
			restore()
			if !out.Certificate.Verified || !out.Certificate.Verification.Certifies() ||
				!strings.Contains(out.Certificate.Verification.Details, "complex AD") {
				t.Errorf("a rejected record must give way to the complex-AD certificate, got %+v", out.Certificate.Verification)
			}
		})
	}
}

// The hyperbolic-to-exponential fallback labelled its outcome Verified: !subPending after nothing more
// than the real-axis derivative gate, so an exponential-tower answer that shipped without a certificate
// (skipped, or a sample) was reported as proved. The label now follows the sub-outcome's own
// certificate (Ferratica-x3lna, Ferratica-b6rkh); whether the answer ships is unchanged.
//
// The integrand must be one the exact core errors on, or the fallback is not reached: here the
// builder refuses exp(x/3) next to exp(x/2). cosh(x)*cosh(2*x)*cosh(3*x) served until the field
// rewrite covered every argument of a function and the core integrated it itself
// (Ferratica-ouwe9).
func TestHyperbolicExpFallbackLabelFollowsTheSubOutcomeX3lna(t *testing.T) {
	const integrand = "cosh(x)*cosh(x/2)*sinh(x/3)"
	const primitive = "3/22*cosh(11/6*x)-3/14*cosh(7/6*x)+3/10*cosh(5/6*x)-3/2*cosh(1/6*x)"
	if !verifyAntiderivativeNumeric(integrand, primitive, "x", nil) {
		t.Fatalf("test premise: %s must pass the numeric gate", primitive)
	}
	sub := func(c *IntegrationCertificate, sem IntegrationSemanticStatus) *IntegrationOutcome {
		return &IntegrationOutcome{Status: IntegrationStatusSuccess, Formatted: primitive, Certificate: c, Semantics: sem}
	}
	stub := func(o *IntegrationOutcome) (restore func()) {
		prev := hyperbolicExpFallbackIntegrate
		hyperbolicExpFallbackIntegrate = func(string, string, *IntegrateOptions, ...Tracer) (*IntegrationOutcome, error) {
			return o, nil
		}
		return func() { hyperbolicExpFallbackIntegrate = prev }
	}
	cases := []struct {
		name         string
		sub          *IntegrationOutcome
		wantVerified bool
	}{
		{"certified sub-outcome", sub(&IntegrationCertificate{Verified: true, Verification: newVerified("in-field")}, IntegrationSemanticProvedElementary), true},
		{"pending-review sub-outcome", sub(&IntegrationCertificate{Verification: pendingReviewRecord("pending")}, IntegrationSemanticElementaryPendingReview), false},
		{"skipped sub-outcome", sub(&IntegrationCertificate{Verification: newSkipped("skipped: why")}, IntegrationSemanticProvedElementary), false},
		{"numerically consistent sub-outcome", sub(&IntegrationCertificate{Verification: newNumericallyConsistent("sampled")}, IntegrationSemanticProvedElementary), false},
		{"sub-outcome without a certificate", sub(nil, IntegrationSemanticProvedElementary), false},
	}
	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			restore := stub(tc.sub)
			out, err := IntegrateExpr(integrand, "x", &IntegrateOptions{Verify: true, AllowSplit: true, AllowHeuristics: true})
			restore()
			if err != nil || out == nil || out.Certificate == nil {
				t.Fatalf("outcome %v err %v", out, err)
			}
			if out.Certificate.Method != "hyperbolic-to-exponential-expansion" {
				t.Fatalf("the fallback did not run: method %q", out.Certificate.Method)
			}
			// The answer ships in every case, as before.
			if out.Status != IntegrationStatusSuccess || out.Formatted != primitive {
				t.Errorf("the answer must ship unchanged: status %v formatted %q", out.Status, out.Formatted)
			}
			if out.Certificate.Verified != tc.wantVerified {
				t.Errorf("Certificate.Verified = %v, want %v", out.Certificate.Verified, tc.wantVerified)
			}
			if got := out.Semantics == IntegrationSemanticElementaryPendingReview; got != !tc.wantVerified {
				t.Errorf("Semantics = %v; pending review expected exactly when the sub-outcome is not certified", out.Semantics)
			}
		})
	}
	// The numeric gate still decides whether the answer ships: a sub-answer that fails it is not taken.
	restore := stub(&IntegrationOutcome{Status: IntegrationStatusSuccess, Formatted: "x", Certificate: &IntegrationCertificate{Verified: true, Verification: newVerified("in-field")}})
	out, err := IntegrateExpr(integrand, "x", &IntegrateOptions{Verify: true, AllowSplit: true, AllowHeuristics: true})
	restore()
	if err == nil && out != nil && out.Certificate != nil && out.Certificate.Method == "hyperbolic-to-exponential-expansion" {
		t.Errorf("a wrong sub-answer shipped through the fallback: %q", out.Formatted)
	}
}
