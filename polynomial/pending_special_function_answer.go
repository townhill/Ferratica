package polynomial

import "strings"

// Pending-review answers written with special functions (Ferratica-ksb37).
//
// An accepted answer that no check confirmed ships pending review (pending_review.go). Its label was
// elementary_pending_review whatever the answer contained, so sqrt(x)+sqrt(x^3+1), whose integral is
// not elementary (sqrt(x^3+1) is on a curve of genus 1), was answered with x*Hypergeometric2F1(-1/2,
// 1/3, 4/3, -x^3) + (2/3)*x*sqrt(x) and labelled as if an elementary antiderivative had been found.
//
// At the end of a top-level request, such an answer gets the branch-aware complex-AD check that the
// special-function routes use for their own answers (verifyHypergeometricAnswerByComplexAD: forward-mode
// complex AD on the principal branches, Corless-Jeffrey 1996). A pass makes it
// certified_special_function. A decisive refutation withholds it, as the final refutation veto does. An
// inconclusive check leaves it pending review, now as special_function_pending_review, which claims
// nothing about elementarity.

// certifyPendingSpecialFunctionAnswer applies the rule above to the final outcome of a top-level request.
func certifyPendingSpecialFunctionAnswer(expr, variable string, opts *IntegrateOptions, outcome *IntegrationOutcome) *IntegrationOutcome {
	if (opts != nil && opts.nestedWork) || routeFramesOnStack(integrateExprPipelineFuncName) != 0 {
		return outcome
	}
	if !isPendingSpecialFunctionAnswer(outcome) {
		return outcome
	}
	record := verifyHypergeometricAnswerByComplexAD(expr, strings.TrimSpace(outcome.Formatted), variable)
	if record.Refuted() {
		return withholdRefutedPendingAnswer(expr, variable, opts, outcome, record)
	}
	relabelled := *outcome
	if record.Certifies() {
		certificate := *outcome.Certificate
		certificate.Verified = record.Certifies()
		certificate.Verification = record
		certificate.Reason = "branch-aware complex AD of the printed special-function answer against the integrand (" +
			strings.TrimSpace(record.Details) + "); the route's own record was pending review"
		relabelled.Certificate = &certificate
		relabelled.Status = classifyIntegrationOutcome(&relabelled)
		relabelled.Semantics = classifyIntegrationOutcomeSemantics(&relabelled)
		return &relabelled
	}
	relabelled.Semantics = IntegrationSemanticSpecialFunctionPendingReview
	return &relabelled
}

// isPendingSpecialFunctionAnswer reports a successful answer, pending review, written with a special function.
func isPendingSpecialFunctionAnswer(outcome *IntegrationOutcome) bool {
	return outcome != nil && outcome.Certificate != nil && outcome.Status == IntegrationStatusSuccess &&
		!outcome.Certificate.Verified && outcomeIsPendingReview(outcome) &&
		containsNamedSpecialFunction(strings.TrimSpace(outcome.Formatted))
}

// withholdRefutedPendingAnswer hands the refutation to the final veto, which withholds the answer (or repairs its
// sign carrier), so that a refuted answer is reported the one way every other refuted answer is. The veto reads
// it from a route work of its own: the caller's options are not changed.
func withholdRefutedPendingAnswer(expr, variable string, opts *IntegrateOptions, outcome *IntegrationOutcome, record *VerificationResult) *IntegrationOutcome {
	vetoOpts := IntegrateOptions{}
	if opts != nil {
		vetoOpts = *opts
	}
	vetoOpts.routeWork = newIntegrationRouteWork()
	formatted := strings.TrimSpace(outcome.Formatted)
	vetoOpts.routeWork.recordRefutation(expr, formatted, "branch-aware complex AD of the special-function answer: "+strings.TrimSpace(record.Details))
	return vetoRefutedFinalOutcome(expr, variable, &vetoOpts, outcome)
}
