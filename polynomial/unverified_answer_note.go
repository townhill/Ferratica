package polynomial

import "strings"

const (
	unverifiedPendingReviewNote = "Note: unverified (pending review): no check of this answer passed."
	unverifiedGenericNote       = "Note: unverified: the verifier skipped this answer or could not certify it."
)

// answerCheck is what a front end may say about how an indefinite-integration answer was checked.
// classifyAnswerCheck is the one predicate behind UnverifiedAnswerNote and AnswerVerified, so the
// note a front end prints and the flag it reports cannot disagree.
type answerCheck int

const (
	// answerCheckNoAnswer: no formula is printed (the text is a verdict, Undecided or
	// Non-elementary, or empty), so there is nothing to verify and no note.
	answerCheckNoAnswer answerCheck = iota
	// answerCheckVerified: a formula that is printed without a note.
	answerCheckVerified
	// answerCheckPendingReview: a formula that shipped although nothing verified it.
	answerCheckPendingReview
	// answerCheckUnverified: any other formula (an unsupported, timeout or partial outcome that
	// still carries one, or a non-elementary label on a formula).
	answerCheckUnverified
)

// classifyAnswerCheck classifies an outcome's printed answer. A formula is verified only when the
// outcome is a Success labelled proved_elementary or certified_special_function and is not pending
// review (outcomeIsPendingReview reads the verification record as well as the label).
func classifyAnswerCheck(outcome *IntegrationOutcome) answerCheck {
	if outcome == nil {
		return answerCheckNoAnswer
	}
	text := publicIntegrationText(outcome)
	if strings.TrimSpace(text) == "" || IsNoElementaryAnswerOutput(text) {
		return answerCheckNoAnswer
	}
	if outcomeIsPendingReview(outcome) {
		return answerCheckPendingReview
	}
	if outcome.Status == IntegrationStatusSuccess &&
		(outcome.Semantics == IntegrationSemanticProvedElementary || outcome.Semantics == IntegrationSemanticCertifiedSpecialFunction) {
		return answerCheckVerified
	}
	return answerCheckUnverified
}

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
	switch classifyAnswerCheck(outcome) {
	case answerCheckPendingReview:
		return unverifiedPendingReviewNote
	case answerCheckUnverified:
		return unverifiedGenericNote
	}
	return ""
}

// AnswerVerified reports whether the outcome's printed answer is a formula that front ends show
// without an unverified note: exactly when UnverifiedAnswerNote returns "" for an outcome whose
// public text is an antiderivative. It is false for a nil outcome and for every verdict (Undecided,
// Non-elementary), which carry no note but are not verified answers. `integrate --output json`
// reports it as "verified".
func AnswerVerified(outcome *IntegrationOutcome) bool {
	return classifyAnswerCheck(outcome) == answerCheckVerified
}

// OutcomeVerificationVerdict returns the string form (VerificationVerdict.String) of the verdict of
// the outcome's verification record, and false when the outcome carries no record (a nil outcome,
// certificate or Certificate.Verification).
func OutcomeVerificationVerdict(outcome *IntegrationOutcome) (string, bool) {
	if outcome == nil || outcome.Certificate == nil || outcome.Certificate.Verification == nil {
		return "", false
	}
	return outcome.Certificate.Verification.Kind().String(), true
}
