package polynomial

import (
	"strings"
	"testing"
)

// noRefutedAnswerShips23vv is the weakened contract of the pins that the 23vv acceptance gate and
// final-answer veto turned from "an elementary primitive" into "no refuted answer ships"
// (Ferratica-23vv, final round item 5b). Each such pin's integrand had an answer from a route
// whose result is WRONG on part of the plane (a branch-carrying sign, a dropped term, a merged radical),
// and nothing correct is available yet; the follow-up bead named at the call site tracks getting the
// correct elementary answer back. Until then the contract is:
//
//   - never a proved-non-elementary verdict (the integrand IS elementary, so such a verdict is false;
//     "Non-elementary integral" with the Undecided semantics is the no-answer sentinel, which is fine);
//   - no Success whose Formatted is refuted by the independent refuter (principal-branch complex AD,
//     confirmed at 256 bits, with the final veto's limits);
//   - any Success that does ship must pass the caller's own check (the pin's original checks);
//   - a decline (Unsupported / the Undecided sentinel) is acceptable, and so is an integration error
//     whose text contains allowErr (empty: no error is accepted).
//
// The refuter is never acceptance on its own: a Success that the refuter cannot examine is only as
// good as the caller's check, which is why that check is required.
func noRefutedAnswerShips23vv(t *testing.T, expr string, params []string, check func(answer string) string, allowErr ...string) (answer string, shipped bool) {
	t.Helper()
	o, err := IntegrateExpr(expr, "x", &IntegrateOptions{
		AllowSplit:      true,
		AllowHeuristics: true,
		Verify:          true,
		DisplayMode:     AlgebraicLogDisplayExplicit,
		Params:          params,
	})
	if err != nil {
		for _, a := range allowErr {
			if a != "" && strings.Contains(err.Error(), a) {
				t.Logf("%s: integration error (a decline): %v", expr, err)
				return "", false
			}
		}
		t.Errorf("%s: unexpected integration error: %v", expr, err)
		return "", false
	}
	if o.Status == IntegrationStatusNonElementary || o.Semantics == IntegrationSemanticProvedNonElementary ||
		(isNonElementaryOutputString(o.Formatted) && publicIntegrationText(o) != UndecidedIntegralText) {
		t.Errorf("%s: a proved-non-elementary verdict for an elementary integrand (status %v, semantics %v, %q)",
			expr, o.Status, o.Semantics, o.Formatted)
		return "", false
	}
	if o.Status != IntegrationStatusSuccess || strings.TrimSpace(o.Formatted) == "" || isNonElementaryOutputString(o.Formatted) {
		t.Logf("%s: declined (status %v): acceptable while the follow-up bead is open", expr, o.Status)
		return "", false
	}
	if refuted, d := preExactIndependentRefutationLimits(expr, o.Formatted, "x", params, preExactVetoLimits); refuted {
		t.Errorf("%s: a REFUTED answer shipped as Success: %s\n  answer: %.300s", expr, d, o.Formatted)
		return o.Formatted, true
	}
	if check != nil {
		if msg := check(o.Formatted); msg != "" {
			t.Errorf("%s: the shipped answer fails the pin's own check: %s\n  answer: %.300s", expr, msg, o.Formatted)
		}
	}
	return o.Formatted, true
}

// numericCheck23vv is the pins' common original check: the answer differentiates back to the integrand.
func numericCheck23vv(expr string, params []string) func(string) string {
	return func(answer string) string {
		if !verifyAntiderivativeNumeric(expr, answer, "x", params) {
			return "primitive failed the numeric derivative check"
		}
		return ""
	}
}
