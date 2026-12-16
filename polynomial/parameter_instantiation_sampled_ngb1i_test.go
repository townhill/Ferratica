package polynomial

import (
	"strings"
	"testing"
	"time"
)

// Regression tests for Ferratica-ngb1i.
//
// instantiateParametersAndVerify checks a parametric candidate by substituting the parameters with
// two FIXED prime tuples, (3, 5, 7, ...) and (101, 59, 83, ...), and differentiating exactly at each.
// A double pass used to be newVerified("verified exactly at 2 independent random parameter
// instantiations ..."), which made Certificate.Verified true and the outcome proved_elementary. Two
// evaluation points prove a polynomial identity in the parameters only under a degree bound the code
// does not have, and in two or more parameters no two points ever suffice: a nonzero affine form
// vanishes on the line through them. The pass is now VerdictInstantiated: it ships (Valid), it never
// Certifies(), and the outcome is labelled pending review unless the exact field certificate of the
// shipped string is obtained.
//
// The wrong primitives below are built for the CURRENT tuples (parameters sorted alphabetically, so
// a -> 3 / 101, b -> 5 / 59, c -> 7 / 83). If the tuples change, the error terms must be rebuilt so
// that they still vanish at both; the invariant under test is that no such pair ever certifies.

// The valid identity: the sampled pass ships but is not a certificate, and says what it is.
func TestParameterInstantiationValidIdentityIsSampledNotCertified(t *testing.T) {
	ver, applicable := verifyByParameterInstantiation("(a+b*x)^4", "(a+b*x)^5/(5*b)", "x")
	if !applicable || ver == nil {
		t.Fatalf("instantiation not applicable to a two-parameter identity")
	}
	if !ver.Instantiated() || ver.Kind() != VerdictInstantiated {
		t.Fatalf("kind = %v, want instantiated (details %q)", ver.Kind(), ver.Details)
	}
	if ver.Certifies() {
		t.Fatalf("a two-tuple pass must not certify: %q", ver.Details)
	}
	if !ver.AcceptsUnskipped() || !ver.Unreviewed() || !ver.Valid || ver.Skipped {
		t.Fatalf("the record must ship pending review: unskipped=%v unreviewed=%v valid=%v skipped=%v",
			ver.AcceptsUnskipped(), ver.Unreviewed(), ver.Valid, ver.Skipped)
	}
	for _, banned := range []string{"exactly", "random", "cannot hold"} {
		if strings.Contains(ver.Details, banned) {
			t.Errorf("details claim %q: %q", banned, ver.Details)
		}
	}
}

// An error that fails at a tuple stays Inconclusive (declines, is not Refuted): existing behaviour.
func TestParameterInstantiationFailureAtATupleIsInconclusive(t *testing.T) {
	ver, applicable := verifyByParameterInstantiation("(a+x)^4", "(a+x)^5/5+(a-5)*(a-7)*x", "x")
	if !applicable || ver == nil {
		t.Fatalf("instantiation not applicable")
	}
	if ver.Kind() != VerdictInconclusive || ver.Refuted() || ver.AcceptsUncertified() {
		t.Fatalf("kind = %v, want inconclusive (details %q)", ver.Kind(), ver.Details)
	}
}

// Wrong primitives whose error term vanishes at BOTH fixed tuples pass the sample. None of them may
// certify through any entry point: the helper, the guarded differentiation (its radical trigger and
// its high-power trigger) and the string-candidate guard.
func TestParameterInstantiationErrorVanishingAtBothTuplesNeverCertifies(t *testing.T) {
	cases := []struct {
		name, integrand, wrong string
	}{
		// one parameter, degree-2 error (a-3)(a-101)
		{"one parameter, quadratic error", "(a+x)^4", "(a+x)^5/5+(a-3)*(a-101)*x"},
		// two parameters, DEGREE-1 error on the line through (3,5) and (101,59): 49b - 27a = 164
		{"two parameters, linear error", "(a+b*x)^4", "(a+b*x)^5/(5*b)+(49*b-27*a-164)*x"},
		// three parameters, linear error on the plane through (3,5,7) and (101,59,83): 38a - 49c = -229
		{"three parameters, linear error", "(a+b*x)^4+c", "(a+b*x)^5/(5*b)+c*x+(38*a-49*c+229)*x"},
		// the radical trigger (containsParametricRadical), no power >= 4 anywhere
		{"radical trigger", "sqrt(a+x)", "2/3*(a+x)^(3/2)+(a-3)*(a-101)*x"},
		// degree 4, also zero at the final veto's fixed bindings 2.3 and -1.3
		{"degree-4 error evading the fixed-binding veto", "(a+x)^4", "(a+x)^5/5+(a-3)*(a-101)*(10*a-23)*(10*a+13)*x"},
	}
	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			ver, applicable := verifyByParameterInstantiation(tc.integrand, tc.wrong, "x")
			if !applicable || ver == nil {
				t.Fatalf("instantiation not applicable")
			}
			if !ver.Instantiated() {
				t.Fatalf("the error term was built to vanish at both tuples; kind = %v (details %q): rebuild the case for the current tuples", ver.Kind(), ver.Details)
			}
			if ver.Certifies() {
				t.Fatalf("a wrong primitive certified by the two-tuple sample: %q", ver.Details)
			}
			for name, guarded := range map[string]func(string, string, string) *VerificationResult{
				"verifyByDifferentiationGuarded": verifyByDifferentiationGuarded,
				"verifySymbolicCandidateGuarded": verifySymbolicCandidateGuarded,
			} {
				if g := guarded(tc.integrand, tc.wrong, "x"); g.Certifies() {
					t.Errorf("%s certified a wrong primitive: %q", name, g.Details)
				}
			}
			// The full symbolic check, where it runs, does not certify the pair either.
			if full := VerifyByDifferentiation(tc.integrand, tc.wrong, "x"); full.Certifies() {
				t.Errorf("VerifyByDifferentiation certified a wrong primitive: %q", full.Details)
			}
		})
	}
}

// A costly radical tower of the variable makes every tuple inconclusive: the helper is not
// applicable, and the guarded verifier falls through to its documented skip, which does not certify.
func TestParameterInstantiationCostlyTowerFallsThrough(t *testing.T) {
	integrand, candidate := "sqrt(a+x)+sqrt(x)", "2/3*(a+x)^(3/2)+2/3*x^(3/2)"
	if ver, applicable := verifyByParameterInstantiation(integrand, candidate, "x"); applicable {
		t.Fatalf("expected the costly-tower guard to make instantiation inapplicable, got %v (%q)", ver.Kind(), ver.Details)
	}
	g := verifyByDifferentiationGuarded(integrand, candidate, "x")
	if g.Certifies() {
		t.Fatalf("the fall-through must not certify: %v %q", g.Kind(), g.Details)
	}
	if !g.IsSkipped() {
		t.Fatalf("expected the parametric-radical skip on fall-through, got %v %q", g.Kind(), g.Details)
	}
}

// An inner tuple check may pass by VerifyByDifferentiation's real-axis numeric rescue. The outer
// record must not say "exactly" and must not certify.
func TestParameterInstantiationNumericRescueInsideIsNotExact(t *testing.T) {
	ver := verifyByDifferentiationGuarded("1/sqrt(4-x^2)+(a+x)^4/a^4", "arcsin(x/2)+(a+x)^5/(5*a^4)", "x")
	if ver.Certifies() {
		t.Fatalf("certified through the instantiation path: %q", ver.Details)
	}
	if ver.Instantiated() && strings.Contains(ver.Details, "exactly") {
		t.Fatalf("the sampled record claims exactness: %q", ver.Details)
	}
}

// The RUBI comparison harness accepts a sample (the two-tuple pass here, and the finite-difference pass of
// Ferratica-x3lna alike) by an explicit, documented policy; nothing else does. Pin the policy's
// exact extent.
func TestRubiSampledOrCertifiedPolicy(t *testing.T) {
	cases := []struct {
		name string
		ver  *VerificationResult
		want bool
	}{
		{"nil", nil, false},
		{"verified", newVerified("ok"), true},
		{"instantiated", newInstantiated(instantiatedPassDetails), true},
		{"numerically consistent", newNumericallyConsistent("n"), true},
		{"skipped", newSkipped("skipped: x"), false},
		{"route recomputation", newRouteRecomputation("r"), false},
		{"pending review", pendingReviewRecord("p"), false},
		{"inconclusive", newInconclusive(nil, instantiatedFailDetails), false},
		{"refuted", newRefuted(nil, "no"), false},
	}
	for _, tc := range cases {
		if got := rubiCertifiedOrSampled(tc.ver); got != tc.want {
			t.Errorf("%s: rubiCertifiedOrSampled = %v, want %v", tc.name, got, tc.want)
		}
	}
}

// acceptPreExactCandidate on a sampled record: step (3a) obtains the exact field certificate of the
// shipped string where one applies (a verified certificate), and otherwise step (3b) ships the sampled
// record pending review. A wrong primitive is still turned away by the independent refuter.
func TestAcceptPreExactCandidateSampledRecord(t *testing.T) {
	sampled := newInstantiated(instantiatedPassDetails)
	// One parameter, polynomial: the radical-free transcendental certificate applies.
	d := acceptPreExactCandidate(preExactAcceptance{Method: "test-route", Expr: "(a+x)^4", Formatted: "(a+x)^5/5", Variable: "x", Ver: sampled})
	if !d.Accepted {
		t.Fatalf("correct candidate declined: %s", d.Reason)
	}
	if !d.Verification.Certifies() {
		t.Fatalf("expected the exact field certificate of the shipped string, got %v (%s)", d.Verification.Kind(), d.Reason)
	}
	// Three parameters: both exact certificates decline (at most two parameters), so the sampled
	// record ships as it is, not certifying.
	d = acceptPreExactCandidate(preExactAcceptance{Method: "test-route", Expr: "(a+b*x)^4+c", Formatted: "(a+b*x)^5/(5*b)+c*x", Variable: "x", Ver: sampled})
	if !d.Accepted {
		t.Fatalf("correct three-parameter candidate declined: %s", d.Reason)
	}
	if d.Verification.Certifies() || !d.Verification.Instantiated() {
		t.Fatalf("expected the sampled record to ship uncertified, got %v (%s)", d.Verification.Kind(), d.Reason)
	}
	if successSemantics(d.Verification) != IntegrationSemanticElementaryPendingReview {
		t.Fatalf("semantics = %v, want pending review", successSemantics(d.Verification))
	}
	// The wrong primitive with the two-tuple-vanishing error is caught by the refuter at step (2).
	d = acceptPreExactCandidate(preExactAcceptance{Method: "test-route", Expr: "(a+x)^4", Formatted: "(a+x)^5/5+(a-3)*(a-101)*x", Variable: "x", Ver: sampled})
	if d.Accepted {
		t.Fatalf("a wrong primitive was accepted on a sampled record: %s", d.Reason)
	}
}

// Inner evidence for a wrapper route: a sampled inner record is not evidence by itself (several outer
// routes stamp "certified inner verification" on it), but the exact field certificate of the
// (image, inner answer) pair still is; where no certificate applies the wrapper declines.
func TestInnerOutcomeEvidenceRejectsSampledRecord(t *testing.T) {
	inner := func(formatted string) *IntegrationOutcome {
		return &IntegrationOutcome{
			Status:    IntegrationStatusSuccess,
			Formatted: formatted,
			Certificate: &IntegrationCertificate{
				Engine: "test", Method: "test",
				Verification: newInstantiated(instantiatedPassDetails),
			},
		}
	}
	if ok, why := innerOutcomeEvidence(inner("(a+x)^5/5")); ok {
		t.Fatalf("a sampled inner record counted as evidence: %s", why)
	}
	if ok, why := innerOutcomeEvidenceFor("(a+x)^4", "x", inner("(a+x)^5/5")); !ok || !strings.Contains(why, "certified exactly") {
		t.Fatalf("expected the exact certificate of the image pair, got ok=%v: %s", ok, why)
	}
	if ok, why := innerOutcomeEvidenceFor("(a+b*x)^4+c", "x", inner("(a+b*x)^5/(5*b)+c*x")); ok {
		t.Fatalf("a three-parameter sampled inner answer counted as evidence without a certificate: %s", why)
	}
	// The wrong primitive is not certified either (a refuted or undecided pair is no evidence).
	if ok, why := innerOutcomeEvidenceFor("(a+x)^4", "x", inner("(a+x)^5/5+(a-3)*(a-101)*x")); ok {
		t.Fatalf("a wrong inner answer counted as evidence: %s", why)
	}
}

// Through the public pipeline: Certificate.Verified is exactly Certifies(), and an outcome that rests
// on the sampled record is labelled pending review, never proved_elementary. The answers keep shipping.
func TestInstantiatedRecordNeverShipsAsProvedElementary(t *testing.T) {
	cases := []struct {
		integrand string
		params    []string
		// wantVerified pins the cases whose shipped string the exact field certificates cover (at most
		// two parameters, no hyperbolic call): before ngb1i these shipped on the sampled record, which
		// had REPLACED the exact core's certificate; now the certificate of the shipped string is exact.
		wantVerified bool
	}{
		{"exp(x)*(a+x)^4", []string{"a"}, true},
		{"log(x)*(a+b*x)^4", []string{"a", "b"}, true},
		{"x*log(a+b*x)^4", []string{"a", "b"}, true},
		{"(a+b*x)^4*exp(c*x)", []string{"a", "b", "c"}, false},
		{"sinh(a+b*x)^4", []string{"a", "b"}, false},
		{"1/(x*(a+b*x)^7)", []string{"a", "b"}, true},
	}
	for _, tc := range cases {
		tc := tc
		t.Run(tc.integrand, func(t *testing.T) {
			opts := DefaultIntegrateOptions()
			opts.Params = tc.params
			opts.Verify = true
			done := make(chan *IntegrationOutcome, 1)
			go func() {
				o, _ := IntegrateExpr(tc.integrand, "x", opts)
				done <- o
			}()
			var o *IntegrationOutcome
			select {
			case o = <-done:
			case <-time.After(parallelLoadTimeout(120 * time.Second)):
				t.Fatalf("did not terminate")
			}
			if o == nil || o.Status != IntegrationStatusSuccess || strings.TrimSpace(o.Formatted) == "" {
				t.Fatalf("expected a shipped answer, got %+v", o)
			}
			cert := o.Certificate
			if cert == nil {
				t.Fatalf("no certificate")
			}
			t.Logf("engine=%s verified=%v kind=%v semantics=%s details=%q", cert.Engine, cert.Verified, cert.Verification.Kind(), o.Semantics, cert.Verification.Details)
			if cert.Verified != cert.Verification.Certifies() {
				t.Errorf("Certificate.Verified=%v but Certifies()=%v (%v)", cert.Verified, cert.Verification.Certifies(), cert.Verification.Kind())
			}
			if cert.Verification.Instantiated() {
				if cert.Verified || o.Semantics != IntegrationSemanticElementaryPendingReview {
					t.Errorf("a sampled record shipped as verified=%v semantics=%s", cert.Verified, o.Semantics)
				}
			}
			if o.Semantics == IntegrationSemanticProvedElementary && !cert.Verified {
				t.Errorf("proved_elementary without a certificate (%v)", cert.Verification.Kind())
			}
			if tc.wantVerified && !cert.Verified {
				t.Errorf("expected an exact field certificate of the shipped string, got %v: %q", cert.Verification.Kind(), cert.Verification.Details)
			}
		})
	}
}
