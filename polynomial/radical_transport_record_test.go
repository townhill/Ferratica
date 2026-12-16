package polynomial

import (
	"errors"
	"strings"
	"testing"
)

// Ferratica-ea3f: after radical transport the outcome's RECORD (Verification, Verified,
// Status, Semantics) must describe the answer that is returned, not the pre-transport string.
//
// IntegrateExpr("1/(x*sqrt(-2+3*x)*sqrt(3+5*x))") returned the correct answer
//
//	1/sqrt(6)*arctan(((-x - 12)/(2*sqrt(-2 + 3*x)*sqrt(3 + 5*x)))/sqrt(6))
//
// (principal-branch complex AD agrees to 1e-11 everywhere) with Status unsupported, a Verification
// "refuted: ... on component sqrt(15*x^2 - x - 6) = -sqrt(-2 + 3*x)*sqrt(3 + 5*x)" and a Reason
// claiming an exact certificate. The refutation is CORRECT for the string it was computed on --
// the merged answer in sqrt(15*x^2 - x - 6) differentiates to minus the integrand on that
// component -- but transportOutcomeRadicals had since replaced that string by a different one and
// only appended a note. Same for x/(sqrt(-2+3*x)*sqrt(3+5*x)), whose stale record was a skip.

// ea3fSynthMergedAnswer and ea3fSynthTransportedAnswer are the pre- and post-transport answers for
// ea3fSynthIntegrand, as the pipeline produces them.
const (
	ea3fSynthIntegrand        = "1/(x*sqrt(-2+3*x)*sqrt(3+5*x))"
	ea3fSynthMergedAnswer     = "1/sqrt(6)*arctan(((-x - 12)/(2*sqrt(15*x^2 - x - 6)))/sqrt(6))"
	ea3fSynthTransportedAns   = "1/sqrt(6)*arctan(((-x - 12)/(2*sqrt(-2 + 3*x)*sqrt(3 + 5*x)))/sqrt(6))"
	ea3fSynthRefutationDetail = "refuted: D(integral) != integrand on component sqrt(15*x^2 - x - 6) = -sqrt(-2 + 3*x)*sqrt(3 + 5*x); witness x = -6.3 + 0.1*i, relative error 2.000e+00"
	ea3fSynthSkipDetail       = "skipped: algebraic sqrt/log display form after exact reduction"
)

// ea3fRefutedOutcome is the stale outcome integrateExprUntransported hands to the transport.
func ea3fRefutedOutcome() *IntegrationOutcome {
	return &IntegrationOutcome{
		Expr:      ea3fSynthIntegrand,
		Variable:  "x",
		Formatted: ea3fSynthMergedAnswer,
		Status:    IntegrationStatusUnsupported,
		Semantics: IntegrationSemanticUnsupported,
		Certificate: &IntegrationCertificate{
			Engine: "exact-core",
			Method: "algebraic",
			Reason: "exact core result",
			Verification: &VerificationResult{
				Valid:   false,
				Error:   errors.New("D(integral) != integrand"),
				Details: ea3fSynthRefutationDetail,
			},
		},
	}
}

func ea3fSkippedOutcome() *IntegrationOutcome {
	o := ea3fRefutedOutcome()
	o.Certificate.Verification = &VerificationResult{Valid: true, Skipped: true, Details: ea3fSynthSkipDetail}
	return o
}

// ea3fAssertExactRecord checks the invariants of a fresh exact record.
func ea3fAssertExactRecord(t *testing.T, o *IntegrationOutcome) {
	t.Helper()
	if o.Certificate == nil || o.Certificate.Verification == nil {
		t.Fatalf("no certificate/verification: %+v", o.Certificate)
	}
	v := o.Certificate.Verification
	if !v.Valid || v.IsSkipped() || v.Skipped || v.Error != nil {
		t.Fatalf("verification is not a fresh valid record: %+v", v)
	}
	if !strings.HasPrefix(v.Details, "✓ verified exactly:") {
		t.Errorf("Details = %q, want prefix %q", v.Details, "✓ verified exactly:")
	}
	if strings.Contains(v.Details, "skipped:") || strings.Contains(v.Details, "refuted:") {
		t.Errorf("Details must not carry the old record's vocabulary: %q", v.Details)
	}
	if !o.Certificate.Verified {
		t.Errorf("Certificate.Verified = false, want true")
	}
	if !strings.Contains(o.Certificate.Reason, radicalTransportExactNote) {
		t.Errorf("Reason lost the exact transport note: %q", o.Certificate.Reason)
	}
}

// (i) exact transport over a stale refutation: Success, a fresh valid record, and the refutation
// of the OLD string is kept in Reason (not Details).
func TestRecordTransportedAnswerExactReplacesStaleRefutation(t *testing.T) {
	o := ea3fRefutedOutcome()
	recordTransportedAnswer(o, ea3fSynthMergedAnswer, ea3fSynthTransportedAns, true)

	if o.Formatted != ea3fSynthTransportedAns {
		t.Errorf("Formatted = %q, want the transported answer", o.Formatted)
	}
	if o.Status != IntegrationStatusSuccess {
		t.Errorf("Status = %v, want success", o.Status)
	}
	if o.Semantics != IntegrationSemanticProvedElementary {
		t.Errorf("Semantics = %v, want proved_elementary", o.Semantics)
	}
	ea3fAssertExactRecord(t, o)
	r := o.Certificate.Reason
	for _, want := range []string{"pre-transport form", ea3fSynthMergedAnswer, "was refuted", "sqrt(15*x^2 - x - 6) = -sqrt(-2 + 3*x)*sqrt(3 + 5*x)", "branch defect the transport repairs"} {
		if !strings.Contains(r, want) {
			t.Errorf("Reason lacks %q: %q", want, r)
		}
	}
	if !strings.HasPrefix(r, "exact core result; ") {
		t.Errorf("the original Reason must be kept in front: %q", r)
	}
	if o.Certificate.Engine != "exact-core" || o.Certificate.Method != "algebraic" {
		t.Errorf("an existing certificate's Engine/Method must not be rewritten: %q/%q", o.Certificate.Engine, o.Certificate.Method)
	}
}

// (ii) exact transport over a stale skip: Success, the skip recorded in Reason.
func TestRecordTransportedAnswerExactReplacesStaleSkip(t *testing.T) {
	o := ea3fSkippedOutcome()
	recordTransportedAnswer(o, ea3fSynthMergedAnswer, ea3fSynthTransportedAns, true)

	if o.Status != IntegrationStatusSuccess || o.Semantics != IntegrationSemanticProvedElementary {
		t.Errorf("Status/Semantics = %v/%v, want success/proved_elementary", o.Status, o.Semantics)
	}
	ea3fAssertExactRecord(t, o)
	r := o.Certificate.Reason
	if !strings.Contains(r, "pre-transport check was skipped") || !strings.Contains(r, "algebraic sqrt/log display form") {
		t.Errorf("Reason must record the stale skip: %q", r)
	}
	if strings.Contains(r, "refuted") {
		t.Errorf("a skip must not be reported as a refutation: %q", r)
	}
}

// (iii) NOT exact over a stale refutation: the refutation concerns a different string, so it is
// retired to Reason and the record becomes an explicit skip. No status upgrade.
func TestRecordTransportedAnswerNumericOnlyRetiresStaleRefutation(t *testing.T) {
	o := ea3fRefutedOutcome()
	recordTransportedAnswer(o, ea3fSynthMergedAnswer, ea3fSynthTransportedAns, false)

	if o.Formatted != ea3fSynthTransportedAns {
		t.Errorf("Formatted = %q, want the transported answer", o.Formatted)
	}
	v := o.Certificate.Verification
	if v == nil || !v.IsSkipped() || !v.Skipped {
		t.Fatalf("record must be an explicit skip, got %+v", v)
	}
	if strings.Contains(v.Details, "refuted:") || v.Error != nil {
		t.Errorf("the skip must not look like a refutation: %+v", v)
	}
	if o.Status != IntegrationStatusUnsupported || o.Semantics != IntegrationSemanticUnsupported {
		t.Errorf("a numeric-only transport must not upgrade: Status/Semantics = %v/%v", o.Status, o.Semantics)
	}
	if o.Certificate.Verified {
		t.Errorf("Verified must stay false without an exact certificate")
	}
	r := o.Certificate.Reason
	for _, want := range []string{radicalTransportNumericNote, "was refuted", ea3fSynthMergedAnswer, "sqrt(15*x^2 - x - 6)"} {
		if !strings.Contains(r, want) {
			t.Errorf("Reason lacks %q: %q", want, r)
		}
	}
	if strings.Contains(r, radicalTransportExactNote) {
		t.Errorf("a numeric-only transport must not claim the exact note: %q", r)
	}
}

// (iv) NOT exact over a valid prior: the record and the Success status are left alone.
func TestRecordTransportedAnswerNumericOnlyKeepsValidPrior(t *testing.T) {
	o := ea3fRefutedOutcome()
	prior := &VerificationResult{Valid: true, Details: "✓ verified: D(integral) = integrand"}
	o.Certificate.Verification = prior
	o.Certificate.Verified = true
	o.Status = IntegrationStatusSuccess
	o.Semantics = IntegrationSemanticProvedElementary

	recordTransportedAnswer(o, ea3fSynthMergedAnswer, ea3fSynthTransportedAns, false)

	if o.Certificate.Verification != prior || prior.Details != "✓ verified: D(integral) = integrand" || !prior.Valid {
		t.Errorf("a valid prior record must be kept as it was, got %+v", o.Certificate.Verification)
	}
	if o.Status != IntegrationStatusSuccess || o.Semantics != IntegrationSemanticProvedElementary {
		t.Errorf("Status/Semantics = %v/%v, want unchanged success/proved_elementary", o.Status, o.Semantics)
	}
	if !strings.Contains(o.Certificate.Reason, radicalTransportNumericNote) {
		t.Errorf("Reason lost the numeric note: %q", o.Certificate.Reason)
	}
}

// (iii') NOT exact over a prior skip: kept as is, status unchanged, only the numeric note added.
func TestRecordTransportedAnswerNumericOnlyKeepsPriorSkip(t *testing.T) {
	o := ea3fSkippedOutcome()
	prior := o.Certificate.Verification
	recordTransportedAnswer(o, ea3fSynthMergedAnswer, ea3fSynthTransportedAns, false)

	if o.Certificate.Verification != prior || prior.Details != ea3fSynthSkipDetail {
		t.Errorf("a prior skip must be kept as it was, got %+v", o.Certificate.Verification)
	}
	if o.Status != IntegrationStatusUnsupported {
		t.Errorf("Status = %v, want unsupported", o.Status)
	}
	if want := "exact core result; " + radicalTransportNumericNote; o.Certificate.Reason != want {
		t.Errorf("Reason = %q, want exactly the existing numeric note appended: %q", o.Certificate.Reason, want)
	}
}

// (v) exact transport does not touch a Status that is a statement about the integral rather than
// about this string; the record itself is still the exact one.
func TestRecordTransportedAnswerExactLeavesOtherStatusesAlone(t *testing.T) {
	for _, tc := range []struct {
		status IntegrationStatus
		sem    IntegrationSemanticStatus
	}{
		{IntegrationStatusPartial, IntegrationSemanticPartialResidual},
		{IntegrationStatusNonElementary, IntegrationSemanticProvedNonElementary},
	} {
		o := ea3fRefutedOutcome()
		o.Status, o.Semantics = tc.status, tc.sem
		recordTransportedAnswer(o, ea3fSynthMergedAnswer, ea3fSynthTransportedAns, true)
		if o.Status != tc.status || o.Semantics != tc.sem {
			t.Errorf("%v: Status/Semantics = %v/%v, want untouched %v/%v", tc.status, o.Status, o.Semantics, tc.status, tc.sem)
		}
		ea3fAssertExactRecord(t, o)
	}
}

// (vi) exact transport of an outcome with no certificate creates one.
func TestRecordTransportedAnswerExactCreatesCertificate(t *testing.T) {
	o := &IntegrationOutcome{
		Expr: ea3fSynthIntegrand, Variable: "x", Formatted: ea3fSynthMergedAnswer,
		Status: IntegrationStatusUnsupported, Semantics: IntegrationSemanticUnsupported,
	}
	recordTransportedAnswer(o, ea3fSynthMergedAnswer, ea3fSynthTransportedAns, true)
	if o.Certificate == nil {
		t.Fatal("no certificate was created")
	}
	if o.Certificate.Engine != "radical-branch-transport" || o.Certificate.Method != "radical-branch-transport" {
		t.Errorf("Engine/Method = %q/%q, want radical-branch-transport", o.Certificate.Engine, o.Certificate.Method)
	}
	ea3fAssertExactRecord(t, o)
	if o.Status != IntegrationStatusSuccess || o.Semantics != IntegrationSemanticProvedElementary {
		t.Errorf("Status/Semantics = %v/%v, want success/proved_elementary", o.Status, o.Semantics)
	}

	// Without a certificate and without an exact proof there is nothing to record.
	n := &IntegrationOutcome{Formatted: ea3fSynthMergedAnswer, Status: IntegrationStatusUnsupported}
	recordTransportedAnswer(n, ea3fSynthMergedAnswer, ea3fSynthTransportedAns, false)
	if n.Certificate != nil || n.Status != IntegrationStatusUnsupported || n.Formatted != ea3fSynthTransportedAns {
		t.Errorf("a numeric-only transport of a certificate-less outcome must only swap the answer: %+v", n)
	}

	// nil outcome is a no-op.
	recordTransportedAnswer(nil, "a", "b", true)
}

// Semantics is re-derived after Status, so a special-function answer is labelled as one, and an
// already-successful outcome stays successful with its prior verification remembered.
func TestRecordTransportedAnswerSemanticsAndPriorSuccess(t *testing.T) {
	o := ea3fRefutedOutcome()
	recordTransportedAnswer(o, ea3fSynthMergedAnswer, "Ei(sqrt(x))", true)
	if o.Status != IntegrationStatusSuccess || o.Semantics != IntegrationSemanticCertifiedSpecialFunction {
		t.Errorf("Status/Semantics = %v/%v, want success/certified_special_function", o.Status, o.Semantics)
	}

	p := ea3fRefutedOutcome()
	p.Status, p.Semantics = IntegrationStatusSuccess, IntegrationSemanticProvedElementary
	p.Certificate.Verification = &VerificationResult{Valid: true, Details: "✓ verified by the classical Euler substitutions"}
	recordTransportedAnswer(p, ea3fSynthMergedAnswer, ea3fSynthTransportedAns, true)
	if p.Status != IntegrationStatusSuccess {
		t.Errorf("Status = %v, want success", p.Status)
	}
	ea3fAssertExactRecord(t, p)
	if !strings.Contains(p.Certificate.Reason, "pre-transport form was verified (✓ verified by the classical Euler substitutions)") {
		t.Errorf("the replaced valid record must be remembered in Reason: %q", p.Certificate.Reason)
	}
}

// The fresh Details must stay clear of the markers other code reads out of Details.
func TestRadicalTransportExactDetailsVocabulary(t *testing.T) {
	v := &VerificationResult{Valid: true, Details: radicalTransportExactDetails}
	if v.IsSkipped() {
		t.Errorf("the exact record reads as a skip: %q", radicalTransportExactDetails)
	}
	if strings.Contains(radicalTransportExactDetails, "refuted:") {
		t.Errorf("the exact record reads as a refutation: %q", radicalTransportExactDetails)
	}
	for _, details := range []string{radicalTransportNumericOnlyDetails, radicalTransportRootSumNumericOnlyDetails} {
		skip := &VerificationResult{Valid: true, Skipped: true, Details: details}
		if !skip.IsSkipped() || strings.Contains(details, "refuted:") {
			t.Errorf("the numeric-only record must be an unmistakable skip: %q", details)
		}
	}
}

// End to end through transportOutcomeRadicals on the synthetic merged-answer outcome: the real
// transport must produce the transported answer, certify it exactly, and repair the record.
func TestTransportOutcomeRadicalsRepairsStaleRefutation(t *testing.T) {
	o := ea3fRefutedOutcome()
	transportOutcomeRadicals(o, ea3fSynthIntegrand, "x")

	if strings.Contains(o.Formatted, "15*x^2") || !strings.Contains(o.Formatted, "sqrt(-2 + 3*x)") || !strings.Contains(o.Formatted, "sqrt(3 + 5*x)") {
		t.Fatalf("answer was not transported to the integrand's own radicals: %q", o.Formatted)
	}
	if o.Status != IntegrationStatusSuccess || o.Semantics != IntegrationSemanticProvedElementary {
		t.Errorf("Status/Semantics = %v/%v, want success/proved_elementary", o.Status, o.Semantics)
	}
	ea3fAssertExactRecord(t, o)
	for _, want := range []string{"pre-transport form", "was refuted", "sqrt(15*x^2 - x - 6)"} {
		if !strings.Contains(o.Certificate.Reason, want) {
			t.Errorf("Reason lacks %q: %q", want, o.Certificate.Reason)
		}
	}

	// An outcome the transport has nothing to do for is left exactly as it was.
	u := &IntegrationOutcome{
		Expr: "1/(1+x^2)", Variable: "x", Formatted: "atan(x)", Status: IntegrationStatusSuccess,
		Certificate: &IntegrationCertificate{Verified: true, Verification: &VerificationResult{Valid: true, Details: "✓ verified: D(integral) = integrand"}, Reason: "r"},
	}
	transportOutcomeRadicals(u, "1/(1+x^2)", "x")
	if u.Formatted != "atan(x)" || u.Certificate.Reason != "r" || u.Certificate.Verification.Details != "✓ verified: D(integral) = integrand" {
		t.Errorf("an outcome without transported radicals must be untouched: %+v / %+v", u, u.Certificate)
	}
	transportOutcomeRadicals(nil, "x", "x")
}

// ea3fADPoints straddle the real axis and every branch point of the family below.
var ea3fADPoints = []complex128{
	complex(-6.3, 0.1), complex(-6.3, -0.1), complex(-3.1, 0.1), complex(-3.1, -0.1),
	complex(-2, 0.3), complex(-0.55, 0.1), complex(-0.55, -0.1), complex(0.35, 0.1), complex(0.35, -0.1),
	complex(1.3, 0.1), complex(1.3, -0.1), complex(4.7, 0.1), complex(4.7, -0.1), complex(0.2, 1.5),
}

// The family of integrands whose answer the transport rewrites. baselineSuccess marks the member
// that was already Success before the fix and must stay so.
var ea3fFamily = []struct {
	integrand       string
	baselineSuccess bool
}{
	{"1/(x*sqrt(-2+3*x)*sqrt(3+5*x))", false},
	{"x/(sqrt(-2+3*x)*sqrt(3+5*x))", false},
	{"1/(x*sqrt(-3+2*x)*sqrt(5+x))", false},
	{"1/(x*sqrt(-1+2*x)*sqrt(1+3*x))", false},
	{"1/(x*sqrt(2+3*x)*sqrt(-1+5*x))", false},
	{"x/(sqrt(-1+2*x)*sqrt(1+3*x))", false},
	{"1/(sqrt(-2+3*x)*sqrt(3+5*x))", false},
	{"x^2/(sqrt(-2+3*x)*sqrt(3+5*x))", false},
	{"1/(x^2*sqrt(-2+3*x)*sqrt(3+5*x))", true},
	{"sqrt(-2+3*x)*sqrt(3+5*x)/x", false},
	{"1/(x*sqrt(1+x)*sqrt(2+x))", false},
	{"1/((1+x)*sqrt(-1+2*x)*sqrt(3+x))", false},
}

// ea3fRootSumMembers are the family members whose pipeline answer is a RENDERED ROOT SUM
// (Sigma_{z: P(z) = 0} c*log(v)). Complex AD of the parser does not apply to that notation, so they
// are checked by the root-sum core of the rendered verifier (rsRenderedAgreement, bv3j) at the same
// points. Their radicals are transported termwise (Ferratica-mx1l), which is numeric-only:
// the outcome must stay Unsupported and carry the root-sum note, never an exact one.
var ea3fRootSumMembers = map[string]bool{
	"1/(x*sqrt(-1+2*x)*sqrt(1+3*x))": true,
}

// Whenever the final Reason carries the exact transport note, the outcome must say so: Success, a
// valid non-skipped non-refuted verification, Verified. And for EVERY member the returned formula
// must differentiate to the integrand under principal-branch complex AD on both sides of the real
// axis and of every branch point, independently of any record.
func TestTransportedAnswerRecordMatchesCertificateFamily(t *testing.T) {
	exactMembers, rootSumMembers := 0, 0
	for _, tc := range ea3fFamily {
		tc := tc
		t.Run(tc.integrand, func(t *testing.T) {
			out, err := IntegrateExpr(tc.integrand, "x", nil)
			if err != nil || out == nil {
				t.Fatalf("IntegrateExpr: %v / %v", out, err)
			}
			cert := out.Certificate
			if cert == nil {
				t.Fatalf("no certificate: %+v", out)
			}
			exactNote := strings.Contains(cert.Reason, radicalTransportExactNote)
			if exactNote {
				exactMembers++
				if out.Status != IntegrationStatusSuccess {
					t.Errorf("Status = %v, want success; Reason=%q Verification=%+v", out.Status, cert.Reason, cert.Verification)
				}
				if out.Semantics != IntegrationSemanticProvedElementary && out.Semantics != IntegrationSemanticCertifiedSpecialFunction {
					t.Errorf("Semantics = %v, want proved_elementary or certified_special_function", out.Semantics)
				}
				v := cert.Verification
				if v == nil || !v.Valid || v.IsSkipped() || strings.HasPrefix(strings.TrimSpace(v.Details), "refuted:") {
					t.Errorf("Verification is not a valid exact record: %+v", v)
				} else if !strings.HasPrefix(v.Details, "✓ verified") {
					t.Errorf("Details = %q, want a verified record", v.Details)
				}
				if !cert.Verified {
					t.Errorf("Certificate.Verified = false, want true")
				}
			}
			if tc.baselineSuccess && out.Status != IntegrationStatusSuccess {
				t.Errorf("a member that was Success before the fix is now %v (Verification=%+v)", out.Status, cert.Verification)
			}

			if ea3fRootSumMembers[tc.integrand] && !answerHasRootSum(out.Formatted) {
				t.Errorf("this member is pinned as a rendered root sum, got %q: the root-sum checks below would be vacuous", out.Formatted)
			}
			if answerHasRootSum(out.Formatted) {
				rootSumMembers++
				// The rendered root sum is checked by the root-sum core at the same points: no
				// confirmed or unsettled disagreement, and at least three quarters of the points
				// evaluated (the bar of the parser path below).
				res, err := rsRenderedAgreement(tc.integrand, out.Formatted, "x", []map[string]complex128{nil}, ea3fADPoints)
				if err != nil || len(res) != 1 {
					t.Fatalf("root-sum agreement: %v (answer %q)", err, out.Formatted)
				}
				if res[0].mismatch || res[0].ambiguous > 0 || res[0].agree*4 < len(ea3fADPoints)*3 {
					t.Errorf("answer %q does not differentiate to the integrand at the family points: %+v", out.Formatted, res[0])
				}
				// Transported: no radical is left that the integrand does not contain.
				if f := rootSumForeignRadicals(t, out.Formatted, tc.integrand, "x"); len(f) != 0 {
					t.Errorf("answer %q still has radicals the integrand does not contain: %v", out.Formatted, f)
				}
				// Numeric-only: still unsupported, the root-sum note and no exact one.
				if exactNote || out.Status != IntegrationStatusUnsupported || cert.Verified {
					t.Errorf("a transported root sum must stay numeric-only: Status=%v Verified=%v exactNote=%v", out.Status, cert.Verified, exactNote)
				}
				if !strings.Contains(cert.Reason, radicalTransportRootSumNumericNote) {
					t.Errorf("Reason lacks the root-sum transport note: %q", cert.Reason)
				}
				return
			}
			v, err := verifyByComplexADAt(out.Formatted, tc.integrand, "x", nil, ea3fADPoints)
			if err != nil {
				t.Fatalf("complex AD: %v (answer %q)", err, out.Formatted)
			}
			if v.checked*4 < len(ea3fADPoints)*3 {
				t.Errorf("only %d of %d points evaluated (excluded %v); answer %q", v.checked, len(ea3fADPoints), v.excluded, out.Formatted)
			}
			if v.worst > 1e-8 {
				t.Errorf("answer %q differentiates to the integrand only to %.3g (checked %d points)", out.Formatted, v.worst, v.checked)
			}
		})
	}
	if exactMembers < 8 {
		t.Errorf("only %d of %d family members carry the exact transport note; the pins above would be vacuous", exactMembers, len(ea3fFamily))
	}
	if rootSumMembers < len(ea3fRootSumMembers) {
		t.Errorf("only %d family members were root sums; the root-sum pins above would be vacuous", rootSumMembers)
	}
}

// The reported witness itself: the stale refutation is gone, but the Reason still tells how the
// answer got here.
func TestTransportedAnswerRecordReportedCases(t *testing.T) {
	out, err := IntegrateExpr("1/(x*sqrt(-2+3*x)*sqrt(3+5*x))", "x", nil)
	if err != nil || out == nil || out.Certificate == nil {
		t.Fatalf("IntegrateExpr: %+v / %v", out, err)
	}
	if out.Status != IntegrationStatusSuccess || out.Semantics != IntegrationSemanticProvedElementary {
		t.Errorf("Status/Semantics = %v/%v, want success/proved_elementary", out.Status, out.Semantics)
	}
	ea3fAssertExactRecord(t, out)
	if !strings.Contains(out.Certificate.Reason, "was refuted") {
		t.Errorf("Reason must still record that the pre-transport form was refuted: %q", out.Certificate.Reason)
	}

	out, err = IntegrateExpr("x/(sqrt(-2+3*x)*sqrt(3+5*x))", "x", nil)
	if err != nil || out == nil || out.Certificate == nil {
		t.Fatalf("IntegrateExpr: %+v / %v", out, err)
	}
	if out.Status != IntegrationStatusSuccess {
		t.Errorf("Status = %v, want success", out.Status)
	}
	ea3fAssertExactRecord(t, out)
	if !strings.Contains(out.Certificate.Reason, "pre-transport check was skipped") {
		t.Errorf("Reason must still record that the pre-transport check was skipped: %q", out.Certificate.Reason)
	}
}

// The seven stale records a census of RUBI 1.1.1.3 (all 1385 numeric cases, 2026-10-02) found on
// main: every one an exactly-certified transported answer reported unsupported, two with a stale
// "refuted:" record (lines 831, 846) and five with a stale skip. Line 846 is
// TestTransportedAnswerRecordReportedCases above; the other six are pinned here, each required to
// carry the exact transport note, to report it, and to differentiate to the integrand off the axis.
func TestTransportedAnswerRecordRubiCensusCases(t *testing.T) {
	for _, integrand := range []string{
		"sqrt(1+x)/(-1+x)^(5/2)",          // line 831, stale refutation
		"x^2/(sqrt(-1+x)*sqrt(1+x))",      // line 835, stale skip
		"1/(sqrt(-1+x)*sqrt(1+x))",        // line 837, stale skip
		"x^2*sqrt(-1+x)*sqrt(1+x)",        // line 840, stale skip
		"1/(sqrt(1+2*x)*sqrt(3+2*x))",     // line 845, stale skip
		"x^3*(2+3*x)^(3/2)*(1+4*x)^(1/2)", // line 849, stale skip
	} {
		integrand := integrand
		t.Run(integrand, func(t *testing.T) {
			out, err := IntegrateExpr(integrand, "x", nil)
			if err != nil || out == nil || out.Certificate == nil {
				t.Fatalf("IntegrateExpr: %+v / %v", out, err)
			}
			if out.Status != IntegrationStatusSuccess || out.Semantics != IntegrationSemanticProvedElementary {
				t.Errorf("Status/Semantics = %v/%v, want success/proved_elementary", out.Status, out.Semantics)
			}
			ea3fAssertExactRecord(t, out)
			v, err := verifyByComplexADAt(out.Formatted, integrand, "x", nil, ea3fADPoints)
			if err != nil {
				t.Fatalf("complex AD: %v (answer %q)", err, out.Formatted)
			}
			if v.checked*4 < len(ea3fADPoints)*3 || v.worst > 1e-8 {
				t.Errorf("answer %q: checked %d of %d points, worst %.3g", out.Formatted, v.checked, len(ea3fADPoints), v.worst)
			}
		})
	}
}
