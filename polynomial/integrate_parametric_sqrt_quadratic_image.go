package polynomial

import (
	"math/big"
	"strings"

	"ferratica/ast"
)

// integrateParametricSqrtQuadraticImage integrates the IMAGE of a monomial substitution when it is
// a rational function of u and sqrt(g(u)), g a quadratic in u whose coefficients live in
// Q(params) and carry a symbolic parameter (Ferratica-5aztz).
//
// WHY. tryIntegratePowerPullbackSubstitution hands its image F(u) only to solvers it can name, and
// the solver for sqrt(quadratic), tryIntegrateRationalOfSqrtQuadraticImpl, is numeric-only: its
// Euler charts are built from rational coefficients (quadraticRationalCoeffs). With symbolic
// c, d the image of x^3/((a+b*x^8)*sqrt(c+d*x^8)) under u = x^4,
// 1/(4*(a+b*u^2)*sqrt(c+d*u^2)), was therefore declined in microseconds, and the integrand fell
// through to the exact core on the ORIGINAL curve y^2 = c+d*x^8 (genus 3), whose residue-polynomial
// interpolation overran its coefficient-work budget, then to the odd/even reduction on y^2 = c+d*w^4
// (genus 1) which overran it again, and only then to a second odd/even reduction that reached the
// conic: 4m51s for one case and ~10 minutes under load, against 19 ms for the image on its own.
//
// WHAT. The image lies on the conic y^2 = g(u), a curve of genus 0 (Hurwitz, Stichtenoth Thm 3.4.13,
// for squarefree g of degree 2), so it is a rational function of a parameter and elementary over the
// algebraic closure of Q(params). The pipeline integrates it; read off the certificate, the images
// of the three RUBI rows are answered by the pre-exact route even-quadratic-differential-descent
// (tryIntegrateEvenQuadraticDifferential: the even differential R(u^2) du/y, y^2 = c+d*u^2, descends
// by t = u/y with u^2 = c*t^2/(1-d*t^2) and du/y = dt/(1-d*t^2), no square roots of parameters).
// That route's own scope, a centered radicand, is the boundary of the centered guardrail below.
// This function only RECOGNIZES the family, exactly, and delegates that one decided family to the
// pipeline. It is not the open-ended recursion the caller warns against: an image outside the family
// is declined here, before any inner call.
//
// RECOGNITION, all exact, read off the differential field the image builds in:
//   - exactly ONE extension, algebraic, of degree 2 with minimal polynomial y^2 - g(u): no second
//     radical and no exp, log or trigonometric function of u;
//   - the minimal polynomial has polynomial coefficients (a rational radicand such as
//     (a*u+b)/u is a different curve with its own routes);
//   - g has degree exactly 2 in u and a NONZERO discriminant b^2 - 4*a*c as a polynomial in the
//     parameters, so g is squarefree and the curve is a conic rather than the degenerate
//     g = a*(u-r)^2, where y/(u-r) is a constant: y^2 - g factors and sqrt(g) adjoins only a constant;
//   - g has NO linear term (a centered conic): a documented section 7 performance guardrail, see
//     parametricSqrtQuadraticImageInFamily;
//   - the image carries a symbolic parameter: a parameter-free image is the numeric solver's family
//     and it already decides it.
//
// The caller (tryIntegratePowerPullbackSubstitution) additionally offers an image only at the
// LARGEST valid n, a second section 7 guardrail with its measurement beside the call.
//
// REQUEST LIMITS (Codex P2 on PR #165). The delegated integration is a stage of the PARENT request,
// not a fresh one: it keeps the parent's absolute deadline (IntegrateOptions.TimeLimit) and runs on
// the parent's structural work (inheritRequestLimits). A parent whose window has closed, or whose
// work budget cannot take one more sub-integration (integrationRouteWork.chargeSubintegration, the
// charge integrateStringWithStructuralWork makes for the same kind of recursion), does not start
// it: the route declines, which is "not handled", never a verdict. A nil parent (a caller holding no
// request) delegates as before, unbounded.
//
// ACCEPTANCE. As for integrateParametricLinearRadicalImage: the inner outcome counts only with
// evidence (innerOutcomeEvidenceFor: a Success with a genuine verification or an exact
// certificate), or when it is a root-sum answer that the 256-bit root-sum verifier CONFIRMS on the
// image. Anything else is a decline, never a verdict about the integral.
//
// BRANCHES. The caller back-substitutes u = x^n, a polynomial map, so every principal radical of
// the answer composes exactly: sqrt(g(x^n)) is the principal root of the composed radicand, the
// chain rule needs no branch hypothesis, and the inner verification of F' = image on u transports
// to dF(x^n)/dx = x^m * image(x^n) at every point (Corless-Jeffrey, The Unwinding Number, Thm 1).
func integrateParametricSqrtQuadraticImage(image ast.Expr, variable string, parent *IntegrateOptions) (string, bool) {
	if image == nil || variable == "" {
		return "", false
	}
	if !parametricSqrtQuadraticImageInFamily(image, variable) {
		return "", false
	}

	imageText := strings.TrimSpace(formatExpr(rewriteNeutralElements(image)))
	if imageText == "" {
		return "", false
	}
	// Charged only for an image of the family, so a decline outside it costs the parent nothing.
	if parent != nil && (parent.integrationDeadlineExpired() || !parent.routeWorkContext().chargeSubintegration(image)) {
		return "", false
	}
	outcome, err := integrateInnerOutcomeWith(imageText, variable, nil, inheritRequestLimits(parent))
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

// parametricSqrtQuadraticImageInFamily is the exact recognizer of
// integrateParametricSqrtQuadraticImage: it makes no inner call.
func parametricSqrtQuadraticImageInFamily(image ast.Expr, variable string) bool {
	// A parameter-free image is the numeric Euler solver's family.
	used := map[string]bool{}
	collectSymbolNames(image, used)
	hasParameter := false
	for name := range used {
		if name != variable {
			hasParameter = true
			break
		}
	}
	if !hasParameter {
		return false
	}

	builder := NewFieldBuilder(variable)
	rf, err := builder.BuildNormalized(image)
	if err != nil || rf == nil || builder.Field == nil || len(builder.Field.Extensions) != 1 {
		return false
	}
	ext := builder.Field.Extensions[0]
	if ext == nil || ext.Type != ExtensionAlgebraic || ext.MinimalPoly == nil || ext.Var == "" {
		return false
	}
	// y^2 - g with polynomial coefficients: a rational radicand is a different curve.
	minimal, ok := ext.MinimalPoly.ToPolyMVOK()
	if !ok || minimal == nil {
		return false
	}
	coeffs, deg, ok := polyMVCoeffsByVar(minimal, ext.Var)
	if !ok || deg != 2 || len(coeffs) != 3 || coeffs[2] == nil || !coeffs[2].IsOne() {
		return false
	}
	if coeffs[1] != nil && !coeffs[1].IsZero() {
		return false
	}
	if coeffs[0] == nil {
		return false
	}
	radicand := coeffs[0].Neg()

	// g = a*u^2 + b*u + c over Q(params), degree exactly 2 in u.
	g, gdeg, ok := polyMVCoeffsByVar(radicand, variable)
	if !ok || gdeg != 2 || len(g) != 3 || g[2] == nil || g[2].IsZero() {
		return false
	}
	for _, c := range g {
		if c == nil {
			return false
		}
	}
	// CLAUDE.md section 7 override (performance guardrail): only CENTERED conics, g = a*u^2 + c with
	// no linear term. Measured over the 164 RUBI parametric integrands that reach this solver,
	// WITHOUT this guard: of the 62 with a linear term (RUBI's trinomials a+b*u+c*u^2) 25 exceeded
	// 40 s, and of 9 that the older routes had answered (falsely) "Non-elementary" in 1-2 s, three
	// took 89-125 s and six ran past 10 minutes. With it, every answer this solver changed took at
	// most 0.75 s. The cost is in the pipeline's symbolic sqrt-quadratic route, which builds
	// u^k*sqrt(a+b*u+c*u^2) with three parameters by dense polynomial multiplication
	// (canonicalizeSingleSqrtAlgebraic -> FieldBuilder.Build -> RationalFunc.Add), not in this
	// recognizer (under 1 ms). WHAT IS INCOMPLETE: a non-centered conic is declined here although it
	// is just as much genus 0. WHAT THE CORRECT VERSION DOES: complete the square, u = v - b/(2a), an
	// exact affine substitution, so the radicand is centered in v with the two parameters a and
	// c - b^2/(4a), and integrate the image per power of v. Tracked in the follow-up bead.
	if !g[1].IsZero() {
		return false
	}
	// Nonzero discriminant as a polynomial in the parameters: g squarefree, a genuine conic.
	four := NewPolyConst(big.NewRat(4, 1))
	discriminant := g[1].Mul(g[1]).Sub(four.Mul(g[2]).Mul(g[0]))
	if discriminant == nil || discriminant.IsZero() {
		return false
	}
	return true
}
