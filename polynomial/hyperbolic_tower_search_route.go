package polynomial

import (
	"strings"

	"ferratica/parser"
)

// The tower search over the hyperbolic rewrite as a route of its own (Ferratica-ouwe9,
// review 4).
//
// tryParallelRischOverHyperbolicRewrite finds the elementary integral of a function of a hyperbolic
// call that the exact core does not decide, such as D[sin(tanh(x))*x^2] or
// (1 - tanh(x)^2)*exp(x/2)*cos(tanh(x)) + exp(x/2)*sin(tanh(x))/2, in under a second. It first ran
// inside the string pipeline, straight after the core. There it also ran on sums the pipeline's
// additive decomposition answers term by term in 0.1 s, and its phases (the mixed phase 3 has no
// deadline, phase 4 a meter that did not stop it) ran to the request's time limit first:
// D[cos(tanh(3*x)^2)] - 1/x^2 timed out at 40 s, and D[sin(tanh(x)) + tan(sinh(x))] stopped at the
// CLI's 20 s limit with no answer. Here it runs once every other route of the outermost request has
// declined, so a search that does not finish costs only requests that had no answer anyway.
//
// The field is built from the integrand as the core builds it (integrateStringAfterCore), and the
// answer is accepted as the core accepted it there: its own check by differentiation against the
// integrand, a skip included but never a refutation; certifyHyperbolicAnswer then checks a sampled
// record as printed.

// hyperbolicTowerSearchFallbackOutcome returns the tower search's answer to expr, or false.
func hyperbolicTowerSearchFallbackOutcome(expr, variable string, failed *IntegrationOutcome, opts *IntegrateOptions) (*IntegrationOutcome, bool) {
	// The image another route integrates is not the outermost request: the double-angle rewrite's image of
	// cos(sinh(x))*cosh(x) + ... + x*tan(x) was searched for seconds before the integrand itself was.
	if opts == nil || !opts.AllowHeuristics || opts.isNestedIntegrationRequest() || routeFramesOnStack(innerOutcomeFuncName) != 0 ||
		outcomeProvesNonElementary(failed) || opts.integrationDeadlineExpired() {
		return nil, false
	}
	parsed, errs := parser.Parse(expr)
	if len(errs) > 0 || parsed == nil || !exprHasFunctionOfHyperbolicCall(parsed, variable) {
		return nil, false
	}
	params := opts.Params
	if len(params) == 0 {
		params = extractSymbolicParams(parsed, variable)
	}
	builder := NewFieldBuilder(variable)
	if len(params) > 0 {
		builder = NewFieldBuilderWithParams(variable, params)
	}
	builder.UseWeierstrassForTan = tanMixedWithOtherTrig(parsed)
	if exprHasNumericRadicalCoefficient(parsed, variable) {
		builder.SetPromoteNumericRadicalsToConstantField(true)
	}
	if exprHasParametricRadicalCoefficient(parsed, variable) {
		builder.SetPromoteParametricRadicalsToConstantField(true)
	}
	rf, err := builder.BuildNormalized(parsed)
	if err != nil || rf == nil {
		return nil, false
	}
	res, ok := tryParallelRischOverHyperbolicRewrite(parsed, variable, builder, rf, opts.integrationDeadline(), coreOpen)
	if !ok || res == nil {
		return nil, false
	}
	formatted, ok := formatParallelRischPipelineResult(res, variable)
	formatted = strings.TrimSpace(formatted)
	if !ok || formatted == "" || parallelRischCandidateHasInternalConstant(formatted) {
		res.discard()
		return nil, false
	}
	ver := VerifyByDifferentiation(expr, formatted, variable)
	if !ver.AcceptsUncertified() {
		res.discard()
		return nil, false
	}
	return &IntegrationOutcome{
		Expr:      expr,
		Variable:  variable,
		Formatted: formatted,
		Status:    IntegrationStatusSuccess,
		Semantics: successSemantics(ver),
		Certificate: &IntegrationCertificate{
			Engine:       "parallel-risch",
			Method:       "tower search over the hyperbolic rewrite",
			Verified:     ver.Certifies(),
			Verification: ver,
		},
		UsedHeuristics: true,
	}, true
}
