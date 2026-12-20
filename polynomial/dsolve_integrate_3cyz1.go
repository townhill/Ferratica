package polynomial

import (
	"fmt"
	"strings"
)

// dsolveIntegrate is the integrator as dsolve uses it (Ferratica-3cyz1).
//
// The solvers called integrateStringSentinel and used its text as an antiderivative. For an
// outcome without one that text is the sentinel "Non-elementary integral", which then flowed into
// the solution formula: dsolve "y'=abs(y)" reported the candidate
// (Non - (t + Non + elementary))/elementary. A verdict is not a formula. The outcome decides here:
// an answer is returned only for an outcome that carries an antiderivative, and every other
// outcome (proved non-elementary, undecided, partial, timeout) is an error, which the solvers
// already turn into a formal integral or a decline.
func dsolveIntegrate(expr, variable string) (string, error) {
	outcome, err := integrateStringOutcome(expr, variable, nil, AlgebraicLogDisplayExplicit)
	if err != nil {
		return "", err
	}
	if !dsolveOutcomeHasAntiderivative(outcome) {
		return "", fmt.Errorf("no closed-form antiderivative of %s with respect to %s was found", expr, variable)
	}
	return outcome.Formatted, nil
}

// dsolveOutcomeHasAntiderivative reports whether the outcome's text is an antiderivative. The
// status alone does not say so (a non-success status can carry a verified answer), so the
// semantics are read too; the sentinel text is refused whatever the status.
func dsolveOutcomeHasAntiderivative(outcome *IntegrationOutcome) bool {
	if outcome == nil {
		return false
	}
	text := strings.TrimSpace(outcome.Formatted)
	if text == "" || isNonElementaryOutputString(text) {
		return false
	}
	if outcome.Status == IntegrationStatusSuccess {
		return true
	}
	switch outcome.Semantics {
	case IntegrationSemanticProvedElementary, IntegrationSemanticElementaryPendingReview,
		IntegrationSemanticCertifiedSpecialFunction:
		return outcome.Status != IntegrationStatusNonElementary && outcome.Status != IntegrationStatusTimeout
	}
	return false
}
