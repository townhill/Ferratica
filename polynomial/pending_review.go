package polynomial

import "strings"

// Three-valued labelling of pre-exact answers (Ferratica-6mvdk).
//
// THE DEFECT. Step (4b) of acceptPreExactCandidate (preexact_acceptance.go, the CLAUDE.md section 7
// override Ferratica-4wco) lets an UNREVIEWED route ship its legacy theorem text when every
// check was inconclusive. The record it builds is Valid, so that every caller that accepts a Valid
// record keeps shipping the answer, but every outcome that computed Certificate.Verified from it (and
// newServicePreExactTheoremSuccess, which hard-coded true) reported Verified=true and
// Semantics=proved_elementary although nothing was checked. LambertW(x)*exp(x) used to ship a wrong
// answer labelled verified this way.
//
// THE LABELS. An accepted pre-exact answer is exactly one of
//
//   - verified: a genuine check passed, an exact field certificate decided it, or a REVIEWED
//     (allowlisted) theorem certificate carries it (step (4a)). Certificate.Verified = true,
//     Semantics proved_elementary (or certified_special_function);
//   - pending review: step (4b). VerificationResult.PendingReview, Valid stays true (coverage is
//     unchanged: the answer ships exactly as before), Certificate.Verified = false, Semantics
//     IntegrationSemanticElementaryPendingReview;
//   - not accepted: the candidate declines and the walk continues.
//
// VerificationResult.Certifies is the single definition of "verified" for a record.
//
// CONSUMERS. A route built on a sub-integration must keep accepting a pending-review sub-result
// wherever it accepted a verified one (coverage unchanged), and must label its OWN result pending
// review when any sub-result it relied on was: a transport of an unverified formula is an unverified
// formula (route_inner_evidence.go). outcomeIsPendingReview reads the label; outcomeVerifiedOrPendingReview
// is the acceptance test that replaces a bare Certificate.Verified read; successSemantics is the one
// place that turns the label into a Semantics value.

// outcomeHasPendingRecord reports whether o's certificate carries a pending-review record: a
// pending-review acceptance (VerdictPendingReview) or a recomputation of the package's own route
// (VerdictRouteRecomputation, Ferratica-m3xp8), both of which ship without checking the
// candidate (VerificationResult.Unreviewed). It reads the record ONLY, never o.Semantics:
// classifyIntegrationOutcomeSemantics derives the label from it, and a Semantics left over from before
// a record was replaced (the radical transport swaps in an exact certificate) must not keep an answer
// pending.
func outcomeHasPendingRecord(o *IntegrationOutcome) bool {
	return o != nil && o.Certificate != nil && o.Certificate.Verification.Unreviewed()
}

// outcomeIsPendingReview reports whether o is a pending-review answer: its certificate carries a
// pending-review record, or its Semantics already says so (an outcome that inherits its label from a
// sub-result carries no record of its own, because a record would make it acceptable inner evidence
// for outer routes that never accepted it before).
func outcomeIsPendingReview(o *IntegrationOutcome) bool {
	if o == nil {
		return false
	}
	return semanticsArePendingReview(o.Semantics) || outcomeHasPendingRecord(o)
}

// semanticsArePendingReview reports either pending-review label: an elementary answer or one written with
// special functions (Ferratica-ksb37).
func semanticsArePendingReview(s IntegrationSemanticStatus) bool {
	return s == IntegrationSemanticElementaryPendingReview || s == IntegrationSemanticSpecialFunctionPendingReview
}

// pendingReviewSemanticsFor is the pending-review label of an answer printed as formatted.
func pendingReviewSemanticsFor(formatted string) IntegrationSemanticStatus {
	if containsNamedSpecialFunction(strings.TrimSpace(formatted)) {
		return IntegrationSemanticSpecialFunctionPendingReview
	}
	return IntegrationSemanticElementaryPendingReview
}

// outcomeVerifiedOrPendingReview is the acceptance test of a consumer that used to read
// Certificate.Verified: before the label split a pending-review answer was Verified=true, so a
// consumer accepting verified sub-results must still accept it (the label propagates through
// outcomeIsPendingReview, it does not change what ships).
func outcomeVerifiedOrPendingReview(o *IntegrationOutcome) bool {
	if o == nil || o.Certificate == nil {
		return false
	}
	return o.Certificate.Verified || outcomeIsPendingReview(o)
}

// anyOutcomePendingReview reports whether any of the outcomes is a pending-review answer.
func anyOutcomePendingReview(outcomes ...*IntegrationOutcome) bool {
	for _, o := range outcomes {
		if outcomeIsPendingReview(o) {
			return true
		}
	}
	return false
}

// successSemantics is the Semantics of an accepted elementary answer whose record is ver: pending
// review when the record is, otherwise proved_elementary. A nil record (verification not requested)
// keeps the historical proved_elementary label; it never was, and still is not, pending review.
func successSemantics(ver *VerificationResult) IntegrationSemanticStatus {
	if ver.Unreviewed() {
		return IntegrationSemanticElementaryPendingReview
	}
	return IntegrationSemanticProvedElementary
}

// pendingSemantics is successSemantics for a consumer that has only the boolean.
func pendingSemantics(pending bool) IntegrationSemanticStatus {
	if pending {
		return IntegrationSemanticElementaryPendingReview
	}
	return IntegrationSemanticProvedElementary
}

// pendingReviewRecord builds the record of an answer that is pending review because a sub-result it
// relies on is: Valid (it ships, coverage unchanged), PendingReview (nothing was verified),
// never Skipped and never starting with "refuted:" (VerdictPendingReview is set explicitly; the
// Details text is never read as a verdict for a record that carries one).
func pendingReviewRecord(details string) *VerificationResult {
	return &VerificationResult{Valid: true, PendingReview: true, Verdict: VerdictPendingReview, Details: details}
}
