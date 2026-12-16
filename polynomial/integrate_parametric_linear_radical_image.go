package polynomial

import (
	"strings"

	"ferratica/ast"
)

// integrateParametricLinearRadicalImage integrates the IMAGE of a monomial substitution when it
// is a rational function of u and of rational powers, with denominators of lcm q >= 3, of ONE
// affine radicand alpha + beta*u whose coefficients carry a symbolic parameter
// (Ferratica-m8s48).
//
// WHY. tryIntegratePowerPullbackSubstitution hands its image u^k*F(u) only to solvers it can name,
// and the solver for one affine radical, tryIntegrateSingleAffineRadicalRational, is numeric-only.
// With symbolic a, b the image of x^11*(a+b*x^3)^(1/3)/(c+d*x^3) under u = x^3,
// u^3*(a+b*u)^(1/3)/(3*(c+d*u)), was therefore declined, and the integrand ended at the
// post-core AppellF1 route: a special-function answer for an ELEMENTARY integral. Its siblings
// x^8*... and x^5*... were answered by the subfield descent in t = 1/(a+b*x^3)^(1/3), with
// coefficients such as 28*d^28*c^2*b^2*a^28.
//
// WHAT. The image lies on y^q = alpha + beta*u, a rational curve: K(u, y) = K(y) with
// u = (y^q - alpha)/beta (Trager App. A, printed p.289), so it is always elementary, and the
// algebraic core integrates it through its linear-radical chart
// (algebraic.parameterizeLinearRadicalGenusZero, Ferratica-ms5r2). This function only
// RECOGNIZES the family, exactly, and delegates that one decided family to the pipeline. It is not
// the open-ended recursion the caller warns against: an image outside the family is declined
// here, before any inner call.
//
// RECOGNITION, all exact:
//   - every radical of the image with a variable-dependent radicand is a power of ONE radicand
//     (collectLinearRadicandGroups finds exactly one key), and no other function of u occurs
//     (hasNonMatchingRadicalCallOfVar);
//   - the radicand is affine in u over K = Q(params) with a nonzero slope (matchSymbolicAffine,
//     which builds it in the field and certifies the slope nonzero) and at least one coefficient
//     carries a parameter (the numeric case has its own solver and its own established output);
//   - q >= 3 (a square root has its own, older routes);
//   - with the radical replaced by a fresh symbol the image is a rational function: it builds
//     with no extension.
//
// ACCEPTANCE. The inner outcome counts only with evidence (innerOutcomeEvidenceFor: a Success
// with a genuine verification or an exact certificate), or when it is a root-sum answer that the
// 256-bit root-sum verifier CONFIRMS on the image (verifyRenderedRootSumNumeric == Match; it reads
// the printed cube root since Ferratica-0w004). The core's parametric root-sum answers
// carry a skipped verification record, so without the second clause every member of the family
// would be declined. Anything else is a decline, never a verdict about the integral.
func integrateParametricLinearRadicalImage(image ast.Expr, variable string) (string, bool) {
	if image == nil || variable == "" {
		return "", false
	}
	groups := map[string]*linearRadicandGroup{}
	collectLinearRadicandGroups(image, variable, groups)
	if len(groups) != 1 {
		return "", false
	}
	var key string
	var group *linearRadicandGroup
	for k, g := range groups {
		key, group = k, g
	}
	if group == nil || group.q < 3 || hasNonMatchingRadicalCallOfVar(image, variable, key) {
		return "", false
	}
	aff, ok := matchSymbolicAffine(group.base, variable)
	if !ok {
		return "", false
	}
	if !coefficientStringHasSymbolicParameter(aff.a, variable) && !coefficientStringHasSymbolicParameter(aff.b, variable) {
		return "", false
	}
	// Rational apart from the one radical: replace it by a fresh symbol and build.
	wVar := freshVariableName("__wLinearImage", image)
	rewritten, ok := rewriteLinearRadicandAST(image, variable, key, group.q, wVar)
	if !ok || rewritten == nil {
		return "", false
	}
	builder := NewFieldBuilder(variable)
	if rf, err := builder.BuildNormalized(rewritten); err != nil || rf == nil || builder.Field == nil || len(builder.Field.Extensions) != 0 {
		return "", false
	}

	imageText := strings.TrimSpace(formatExpr(rewriteNeutralElements(image)))
	if imageText == "" {
		return "", false
	}
	outcome, err := integrateInnerOutcome(imageText, variable, nil)
	if err != nil || outcome == nil {
		return "", false
	}
	formatted := strings.TrimSpace(outcome.Formatted)
	if formatted == "" || isNonElementaryOutputString(formatted) || strings.Contains(strings.ToLower(formatted), "non-elementary") {
		return "", false
	}
	if ok, why := innerOutcomeEvidenceFor(imageText, variable, outcome); !ok {
		if !answerHasRootSum(formatted) || verifyRenderedRootSumNumeric(imageText, formatted, variable) != renderedMatch {
			reportInnerEvidenceDecline("power-pullback-substitution", why, imageText)
			return "", false
		}
	}
	return normalizeRedundantSymbolParens(normalizeKeptPatternResult(formatted)), true
}
