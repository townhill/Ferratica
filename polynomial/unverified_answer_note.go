package polynomial

import "strings"

const (
	unverifiedPendingReviewNote = "Note: unverified (pending review): no check of this answer passed."
	unverifiedGenericNote       = "Note: unverified: the verifier skipped this answer or could not certify it."
)

// UnverifiedAnswerNote returns the one-line note a front end prints after an indefinite-integration
// answer that was not verified, or "" when the answer needs none.
//
// Verification is part of acceptance (CLAUDE.md): a formula that no check certified must not read
// like a proved one. The public text carries only the formula, so an elementary_pending_review
// answer, or an unsupported/timeout/partial outcome that still carries a formula, printed exactly
// like a proved_elementary one. The note is a separate line, not part of the formula text, so the
// text that tests, the RUBI harness and routes parse stays byte-identical.
//
// The note is "" when no answer is printed (the text already says Undecided or Non-elementary) and
// when the outcome is a verified Success (proved_elementary or certified_special_function) that is
// not pending review. See Ferratica-njlip.
func UnverifiedAnswerNote(outcome *IntegrationOutcome) string {
	if outcome == nil {
		return ""
	}
	text := publicIntegrationText(outcome)
	if strings.TrimSpace(text) == "" || IsNoElementaryAnswerOutput(text) {
		return ""
	}
	if outcomeIsPendingReview(outcome) {
		return unverifiedPendingReviewNote
	}
	if outcome.Status == IntegrationStatusSuccess &&
		(outcome.Semantics == IntegrationSemanticProvedElementary || outcome.Semantics == IntegrationSemanticCertifiedSpecialFunction) {
		return ""
	}
	return unverifiedGenericNote
}
