package polynomial

import (
	"fmt"
	"math/big"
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
//
// An exponential polynomial is integrated in its ring when the integrator would answer in half
// angles, or would be slow: int(sin(60*t)*cos(59*t)) expands both factors in tan(t/2).
func dsolveIntegrate(expr, variable string) (string, error) {
	parsed, parseErr := parseStandaloneExpr(expr)
	inRing := func() (string, bool) {
		return dsolveUCParticular([]*big.Rat{new(big.Rat), big.NewRat(1, 1)}, expr, variable)
	}
	if parseErr == nil && circularMultiple(parsed, variable) >= halfAngleRingMultiple {
		if text, ok := inRing(); ok {
			return text, nil
		}
	}
	outcome, err := integrateStringOutcome(expr, variable, nil, AlgebraicLogDisplayExplicit)
	if err != nil {
		return "", err
	}
	if !dsolveOutcomeHasAntiderivative(outcome) {
		return "", fmt.Errorf("no closed-form antiderivative of %s with respect to %s was found", expr, variable)
	}
	if parseErr == nil {
		if integral, err := parseStandaloneExpr(outcome.Formatted); err == nil {
			if half, quotients := halfAnglesBroughtIn(parsed, integral); quotients || len(half) > 0 {
				if text, ok := inRing(); ok {
					return text, nil
				}
				if text, err := fullAngleForm(integral, half); err == nil && len(text) <= len(outcome.Formatted) {
					return text, nil
				}
			}
		}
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
		IntegrationSemanticCertifiedSpecialFunction, IntegrationSemanticSpecialFunctionPendingReview:
		return outcome.Status != IntegrationStatusNonElementary && outcome.Status != IntegrationStatusTimeout
	}
	return false
}
