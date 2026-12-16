package polynomial

import (
	"math/big"
	"strings"

	"ferratica/ast"
)

// integrateTrigCarrierAlgebraicImage integrates the exact algebraic image produced by a
// sine, cosine, or tangent carrier substitution.  Two complete genus-zero reductions are
// attempted before the general algebraic tower:
//
//  1. R(u,sqrt(q(u))) is integrated by the complete Euler parametrization of the conic
//     y^2=q(u), where q has degree two.
//  2. A denominator containing a sum of quadratic radicals is multiplied by its algebraic
//     conjugate.  If the result separates additively into single-quadratic fields, linearity
//     reduces every summand to (1).
//
// Both steps are identities in the selected algebraic function field.  Every Euler result
// is certified by tryIntegrateRationalOfSqrtQuadraticImpl; that certificate is propagated
// to the caller so a huge recombined presentation need not be differentiated again. Thus
// this is a field-theoretic reduction rather than a table of trigonometric patterns.
// Source images: Bronstein/Chapter 5/page_188.png--page_194.png and
// Trager/images/Appendix/page_286.png--page_292.png.
func integrateTrigCarrierAlgebraicImage(image, variable string, work *integrationRouteWork, allowGeneral bool) (primitive string, ok, certified bool) {
	// Prefer a compact standard decomposition before expanding an equivalent conic
	// into separated Euler-chart terms. The classifier proves that each admitted
	// form lies in one quadratic genus-zero field K(u,sqrt(q_2)); Bronstein's finite
	// quadratic-field reduction is complete there. This is route ordering by field
	// structure, not by elapsed time or by the spelling of one integrand.
	if compact, compactOK := compactTrigCarrierConicPrimitive(image, variable, work); compactOK {
		return compact, true, true
	}
	primitive, ok, certified = integrateTrigCarrierAlgebraicImageRaw(image, variable, work, allowGeneral)
	if ok && certified && len(primitive) >= carrierCompactRescueMinLen {
		// The genus-zero reductions certify a valid primitive, but a separated or
		// forced-Euler presentation can be an enormous Möbius-chart tower for an image
		// whose combined form has a compact standard primitive (e.g. the u=sin image of
		// ∫sec/√(sec⁴−1), a 3-term separation of 1/(u·√(2−u²)), Euler-integrates to a
		// ~1000-char sum that back-substitutes to a real-branch-broken trig monster and
		// hangs RubiResultEquivalent). Prefer the compact standard primitive whenever it
		// exists and provably matches the image on the real branch — same field, strictly
		// cleaner. Numeric verification is conservative: the legitimate cases where the
		// real evaluator cannot sample the certified branch simply keep the Euler form.
		//
		// Performance guardrail (§7): only ENORMOUS certified presentations are worth a
		// second integration pass — a compact certified primitive is already fine, and
		// re-integrating an unbounded-radical image (e.g. sqrt(u²−5)) is itself expensive.
		// The rescue changes no mathematics; it only chooses between verified-equivalent
		// presentations of the same field.
		if cleaner, okC := preferCompactStandardPrimitive(image, variable, primitive, work); okC {
			return cleaner, true, true
		}
	}
	return primitive, ok, certified
}

// carrierCompactRescueMinLen gates the compact-standard rescue: below it, the certified
// carrier primitive is already small enough that a cheaper equivalent is not worth a
// second (possibly expensive) integration pass. Chosen well above ordinary carrier
// outputs (a few hundred chars) and below the pathological Möbius/separated towers
// (~1000+ chars) that motivate the rescue.
const carrierCompactRescueMinLen = 512

const (
	carrierCompactRescueMaxNodes = 128
	carrierCompactRescueMaxTerms = 64
)

func integrateTrigCarrierAlgebraicImageRaw(image, variable string, work *integrationRouteWork, allowGeneral bool) (primitive string, ok, certified bool) {
	forms := trigCarrierAlgebraicForms(image, variable)
	hasQuadraticCompositum := false
	for _, form := range forms {
		parsed, err := parseStandaloneExpr(form)
		if err != nil || parsed == nil {
			continue
		}
		// Building a single-extension model for a form that visibly contains several
		// square roots only recreates the compositum swell this reduction is intended to
		// avoid.  Conjugate-separate it first; the single-root pieces are then legitimate
		// inputs to the Euler solver.
		sqrtCount := countSqrtCalls(parsed)
		hasQuadraticCompositum = hasQuadraticCompositum || sqrtCount > 1
		// Exact monomial descents and single-generator radical rationalization
		// precede a quadratic-field construction only for a genuine single-generator
		// presentation.  A multi-sqrt compositum must be conjugate-separated first;
		// running monomial matchers over it recreates the norm swell being avoided.
		if sqrtCount <= 1 {
			// A quadratic carrier field K(u, sqrt(q)), deg(q) <= 2, already has a
			// direct Hermite/partial-fraction decomposition. Try it before choosing an
			// Euler chart: repeated or irreducible quadratic poles are substantially
			// smaller in the original field, while an Euler substitution can turn them
			// into a high-degree rational integral and recursively consume the carrier
			// structural work allowance. Both routes are exact descriptions of the same genus-zero
			// function field; Euler remains the complete fallback when the bounded
			// direct decomposition does not support the pole structure.
			if primitive, ok := tryIntegrateSqrtQuadraticLastResort(parsed, variable); ok {
				return primitive, true, true
			}
			// Give the canonical quadratic field model precedence over broader power
			// pullbacks: those pullbacks are exact, but can replace a small conic
			// primitive by a much larger rationalized one whose post-verification has
			// severe coefficient swell.
			if primitive, ok := tryIntegrateRationalOfSqrtQuadraticImpl(parsed, variable, true, work, true); ok {
				return primitive, true, true
			}
			if primitive, ok := tryIntegratePowerPullbackSubstitutionIn(parsed, variable, requestOfWork(work)); ok {
				return primitive, true, true
			}
			if primitive, ok := tryIntegrateLogPowerRationalSubstitution(parsed, variable); ok {
				return primitive, true, true
			}
			if primitive, ok := tryIntegrateSingleAffineRadicalRational(parsed, variable); ok {
				return primitive, true, true
			}
		}
		if primitive, ok := integrateSeparatedQuadraticCarrierTerms(parsed, variable, work); ok {
			return primitive, true, true
		}
	}
	if hasQuadraticCompositum {
		return "", false, false
	}
	// The pass-one (allowGeneral=false) restriction exists to keep the general
	// integrator's Euler/residue machinery from consuming structural work on swollen RADICAL
	// presentations before an equivalent conic presentation is tried. A RADICAL-FREE
	// image (e.g. u²·log(u), the u=sin image of cos·log(sin)·sin² —
	// Ferratica-6hw7) has no genus-zero reduction at all, so deferring it to
	// pass two only lets a branch-fragile radical-mode presentation of the SAME integral
	// win first; such images are general-eligible immediately.
	if !allowGeneral && !carrierImageRadicalFree(image) {
		return "", false, false
	}

	// The general algebraic integrator remains the complete fallback for higher-degree
	// radicals and non-separable composita.
	primitive, ok = integrateStringWithStructuralWork(image, variable, work)
	return primitive, ok, false
}

// preferCompactStandardPrimitive returns the standard-pipeline antiderivative of a
// single-quadratic-radical carrier image when it is elementary, verifies against the
// image, and is strictly more compact than the forced-Euler conic primitive.
//
// Forced Euler certifies a valid primitive, but in a Möbius chart whose back-substitution
// can be far larger and real-branch-fragile than the standard simple-pole/atanh form for
// the same image. Concretely ∫du/(u·√(2−u²)) — the u=sin image of ∫sec/√(sec⁴−1) — comes
// back from Euler as a (√(2−u²)−1)/(u−1) tower that back-substitutes to a ~1300-char trig
// primitive whose log arguments go negative across the whole principal interval, so it
// fails the real numeric derivative check and hangs RubiResultEquivalent; the standard
// route gives the compact −log((2√2·√(2−u²)+4)/u)/√2. Both are antiderivatives in the same
// K(u,√q) field, so preferring the compact verified one is strictly cleaner and never
// changes the mathematics. Forced Euler remains the fallback for the swell-avoidance cases
// it was introduced for (standard route declines, is non-elementary, or is not smaller).
func preferCompactStandardPrimitive(image, variable, eulerPrimitive string, work *integrationRouteWork) (string, bool) {
	std, ok := compactTrigCarrierConicPrimitive(image, variable, work)
	if !ok {
		return "", false
	}
	std = strings.TrimSpace(std)
	if std == "" || strings.Contains(std, "Non-elementary") || containsNamedSpecialFunction(std) {
		return "", false
	}
	if len(std) >= len(eulerPrimitive) {
		return "", false
	}
	// Numeric (not symbolic) verification: it is fast — no compositum GCD to blow up — and
	// conservative, since an image whose real branch the evaluator cannot sample simply
	// declines here and retains the certified Euler form. Carrier images are parameter-free
	// (the route gates on exprHasSymbolsOtherThan), so nil params is exact.
	if !verifyAntiderivativeNumeric(image, std, variable, nil) {
		return "", false
	}
	return std, true
}

func compactTrigCarrierConicPrimitive(image, variable string, work *integrationRouteWork) (string, bool) {
	for _, form := range trigCarrierAlgebraicForms(image, variable) {
		if !carrierCompactRescueStructurallySmallConic(form, variable) {
			continue
		}
		// Stay in the certified quadratic field before considering a recursive
		// integration request. This direct Hermite/partial-fraction decomposition is
		// complete for the admitted single-conic model and preserves compact
		// primitives such as integral du/(u*sqrt(2-u^2)).
		if parsed, err := parseStandaloneExpr(form); err == nil && parsed != nil {
			if direct, ok := tryIntegrateSqrtQuadraticLastResort(parsed, variable); ok &&
				verifyAntiderivativeNumeric(image, direct, variable, nil) {
				return direct, true
			}
		}
		std, ok := integrateStringWithStructuralWorkExact(form, variable, work)
		if !ok || strings.TrimSpace(std) == "" {
			continue
		}
		if !verifyAntiderivativeNumeric(image, std, variable, nil) {
			continue
		}
		return std, true
	}
	return "", false
}

// carrierCompactRescueStructurallySmallConic proves that image lies in a fixed finite
// arithmetic envelope before entering exact conic reduction. The field extractor certifies
// exactly one quadratic extension y^2=q_2(u) over Q(u); the remaining bounds cap expression and
// coefficient sparsity. This is a representation-independent family gate, not an integrand
// matcher. Source: Bronstein Ch. 5 pp. 188-194; Trager Appendix pp. 286-292.
func carrierCompactRescueStructurallySmallConic(image, variable string) bool {
	parsed, err := parseStandaloneExpr(image)
	if err != nil || parsed == nil || astNodeCount(parsed) > carrierCompactRescueMaxNodes ||
		exprHasSymbolsOtherThan(parsed, variable) {
		return false
	}
	rf, _, _, _, _, ok := sqrtQuadraticGeneralDataAnySign(parsed, variable)
	return ok && rf != nil && rationalFuncTermCount(rf) <= carrierCompactRescueMaxTerms
}

// carrierImageRadicalFree reports whether the carrier image carries no radical at all —
// neither a sqrt/cbrt call nor a fractional power (the normalizers spell radicals both
// ways, e.g. (1−u²)^(1/2)).
func carrierImageRadicalFree(image string) bool {
	parsed, err := parseStandaloneExpr(image)
	if err != nil || parsed == nil {
		return false
	}
	return countSqrtCalls(parsed) == 0 && !exprContainsFractionalPower(parsed)
}

func trigCarrierAlgebraicForms(image, variable string) []string {
	parsed, parseErr := parseStandaloneExpr(image)
	if parseErr == nil && parsed != nil && len(splitStandaloneAdditiveTerms(parsed)) > 1 {
		return []string{strings.TrimSpace(image)}
	}
	seen := make(map[string]struct{})
	forms := make([]string, 0, 4)
	appendForm := func(form string) {
		form = strings.TrimSpace(form)
		if form == "" {
			return
		}
		if _, ok := seen[form]; ok {
			return
		}
		seen[form] = struct{}{}
		forms = append(forms, form)
	}
	// Conjugate rationalization is the exact route for a compositum of quadratic
	// radicals.  It is counterproductive for a single higher-degree radical: there
	// the direct w^q=a+b*x rationalization is complete and avoids norm swell.
	if parsed != nil && countSqrtCalls(parsed) > 1 {
		if rationalized, err := RationalizeString(image, variable); err == nil {
			appendForm(rationalized)
		}
	}
	appendForm(image)
	return forms
}

// integrateSeparatedQuadraticCarrierTerms applies linearity after exact conjugate
// rationalization.  Expansion is deliberately confined to the transformed carrier image;
// it exposes A(u)*sqrt(q1(u))/D(u) + B(u)*sqrt(q2(u))/D(u) without expanding any returned
// logarithms or inverse-trigonometric functions.
func integrateSeparatedQuadraticCarrierTerms(expr ast.Expr, variable string, work *integrationRouteWork) (string, bool) {
	expanded, err := expandStandaloneExprAST(expr)
	if err != nil || expanded == nil {
		return "", false
	}
	expanded = distributeCarrierAdditiveNumerator(expanded)
	terms := splitStandaloneAdditiveTerms(expanded)
	if len(terms) < 2 {
		return "", false
	}

	primitives := make([]string, 0, len(terms))
	for _, term := range terms {
		term = rewriteNeutralElements(factorExactCommonAdditiveDenominator(term))
		if combined, changed := combineCarrierSqrtQuotient(term); changed {
			term = combined
		}
		// Normalize a RATIONAL radicand to a polynomial one unconditionally. This was
		// previously reachable only when combineCarrierSqrtQuotient had just fired, but the
		// two rewrites are independent: combine handles a sqrt(A)/sqrt(B) pair, while this
		// handles sqrt(N/D) — and a term can need the second without the first.
		//
		// A rational radicand is precisely what the quadratic-field routes below cannot model,
		// so leaving it unnormalized makes every one of them decline and drops the term into
		// the generic last-resort re-entry. The u=tan chart of
		// (-3+cos(2*x))/(cos(x)^4*sqrt(4-cot(x)^2)) is exactly this shape: its terms carry
		// sqrt(4-1/u^2), each route declines, and the fallback grinds in the algebraic
		// parameterization — the >10-minute hang (Ferratica-e5ue / -d16i). With the
		// radicand normalized to the polynomial sqrt(4*u^4-u^2) the same term integrates
		// immediately. normalizeSqrtRationalRadicands only rewrites when there is something to
		// gain (non-constant denominator or an extractable square factor), so this is a no-op
		// for terms that already have polynomial radicands.
		if normalized, normalizedChanged := normalizeSqrtRationalRadicands(term, variable); normalizedChanged {
			term = normalized
		}
		termText := strings.TrimSpace(formatExpr(term))
		if termText == "" {
			return "", false
		}
		if simplified, err := SimplifyString(termText, variable); err == nil && strings.TrimSpace(simplified) != "" {
			if simplifiedAST, parseErr := parseStandaloneExpr(simplified); parseErr == nil && simplifiedAST != nil {
				term = simplifiedAST
				termText = strings.TrimSpace(simplified)
			}
		}
		// A negative-definite quadratic has no real Euler chart, so reduce it
		// directly in K(u,sqrt(Q)). For the ordinary real conic cases preserve the
		// established Euler-first route: it is materially cheaper under parallel
		// load and already provides the canonical real branch presentation.
		// A primitive that still mentions an internal tower generator (y1, t2, ...) is NOT a
		// usable answer: those symbols exist only inside the field builder, so the assembled
		// result cannot be evaluated, differentiated or verified by any caller. Before this
		// check the leak was assembled into the final sum and the route then self-certified it
		// as verified, so IntegrateString returned a silently WRONG primitive
		// (Ferratica-f4yx: -cos(3x)*sqrt(4cos^2x-1)/(4cos^2x) came back carrying
		// "+ ... *y1"). Treat a leaking result as a route failure so the next route — and
		// ultimately the self-verifying re-entry below — gets its turn.
		accept := func(p string, k bool) (string, bool) {
			if !k || strings.TrimSpace(p) == "" || containsExposedInternalVar(p, variable) {
				return "", false
			}
			return p, true
		}
		primitive, ok := "", false
		if isFormalNegativeDefiniteQuadraticTerm(term, variable) {
			primitive, ok = accept(tryIntegrateSqrtQuadraticLastResort(term, variable))
		}
		if !ok {
			primitive, ok = accept(tryIntegrateRationalOfSqrtQuadraticImpl(term, variable, true, work, true))
		}
		if !ok {
			primitive, ok = accept(tryIntegrateTwoAffinePowerMobius(term, variable, false))
		}
		if !ok {
			primitive, ok = accept(tryIntegrateSingleAffineRadicalRational(term, variable))
		}
		if !ok {
			primitive, ok = accept(tryIntegrateTwoLinearRadicandQuotient(term, variable))
		}
		if !ok {
			primitive, ok = accept(tryIntegrateLogPowerRationalSubstitution(term, variable))
		}
		if !ok {
			primitive, ok = accept(tryIntegratePowerPullbackSubstitutionIn(term, variable, requestOfWork(work)))
		}
		if !ok {
			// Linearity has strictly reduced the additive term count. Re-enter the
			// ordinary structured service for this smaller differential so its exact
			// algebraic/power theorem routes remain available; nestedWork suppresses
			// the outer carrier search, hence this descent cannot cycle back here.
			primitive, ok = accept(integrateStringWithStructuralWork(termText, variable, work))
			if ok {
				verification := VerifyByDifferentiation(termText, primitive, variable)
				ok = verification.AcceptsUnskipped()
			}
		}
		if !ok || strings.TrimSpace(primitive) == "" {
			return "", false
		}
		primitives = append(primitives, "("+primitive+")")
	}
	return strings.Join(primitives, " + "), true
}

// combineCarrierSqrtQuotient performs the local-chart identity
//
//	sqrt(A)/sqrt(B) = sqrt(A/B)
//
// on one numerator/denominator pair in a multiplicative carrier term. Carrier
// normalization already selects a local square-root branch, and the completed
// primitive is checked against the original trigonometric differential after
// back-substitution. Combining the pair exposes cancellation in A/B before field
// construction and avoids manufacturing two dependent quadratic generators.
func combineCarrierSqrtQuotient(expr ast.Expr) (ast.Expr, bool) {
	numerators, denominators := collectProductQuotientFactors(expr)
	numIndex, denIndex := -1, -1
	var numBase, denBase ast.Expr
	numNegative := false
	for i, factor := range numerators {
		unsigned, negative := stripExactUnarySign(factor)
		base, exponent, ok := rationalPowerFactor(unsigned)
		if ok && exponent != nil && exponent.Cmp(big.NewRat(1, 2)) == 0 {
			numIndex, numBase, numNegative = i, base, negative
			break
		}
	}
	for i, factor := range denominators {
		unsigned, negative := stripExactUnarySign(factor)
		base, exponent, ok := rationalPowerFactor(unsigned)
		if ok && !negative && exponent != nil && exponent.Cmp(big.NewRat(1, 2)) == 0 {
			denIndex, denBase = i, base
			break
		}
	}
	if numIndex < 0 || denIndex < 0 || numBase == nil || denBase == nil {
		return expr, false
	}
	newNumerators := make([]ast.Expr, 0, len(numerators))
	for i, factor := range numerators {
		if i != numIndex {
			newNumerators = append(newNumerators, factor)
		}
	}
	if numNegative {
		newNumerators = append(newNumerators, ast.NewNumberLiteral(big.NewRat(-1, 1)))
	}
	newNumerators = append(newNumerators, ast.NewCall("sqrt", ast.NewDiv(
		cloneExprAST(numBase), cloneExprAST(denBase),
	)))
	newDenominators := make([]ast.Expr, 0, len(denominators)-1)
	for i, factor := range denominators {
		if i != denIndex {
			newDenominators = append(newDenominators, factor)
		}
	}
	return buildRemainingExpr(newNumerators, newDenominators), true
}

func isFormalNegativeDefiniteQuadraticTerm(expr ast.Expr, variable string) bool {
	_, _, a, b, c, ok := sqrtQuadraticGeneralDataAnySign(expr, variable)
	if !ok || a == nil || b == nil || c == nil || a.Sign() >= 0 {
		return false
	}
	disc := new(big.Rat).Sub(
		new(big.Rat).Mul(b, b),
		new(big.Rat).Mul(big.NewRat(4, 1), new(big.Rat).Mul(a, c)),
	)
	return disc.Sign() < 0
}

func distributeCarrierAdditiveNumerator(expr ast.Expr) ast.Expr {
	switch n := expr.(type) {
	case *ast.UnaryExpr:
		return &ast.UnaryExpr{Op: n.Op, Expr: distributeCarrierAdditiveNumerator(n.Expr)}
	case *ast.BinaryExpr:
		if n.Op == ast.BinaryAdd || n.Op == ast.BinarySub {
			return &ast.BinaryExpr{
				Op:    n.Op,
				Left:  distributeCarrierAdditiveNumerator(n.Left),
				Right: distributeCarrierAdditiveNumerator(n.Right),
			}
		}
		if n.Op != ast.BinaryDiv {
			return expr
		}
		terms := splitStandaloneAdditiveTerms(n.Left)
		if len(terms) < 2 {
			return expr
		}
		// Exact linearity in the carrier field:
		// (a_1+...+a_n)/d = sum_i a_i/d. Applying it recursively to
		// every top-level summand strictly decreases each numerator's
		// additive term count before any algebraic field is constructed.
		pieces := make([]ast.Expr, 0, len(terms))
		for _, term := range terms {
			pieces = append(pieces, distributeCarrierAdditiveNumerator(
				ast.NewDiv(cloneExprAST(term), cloneExprAST(n.Right)),
			))
		}
		return joinStandaloneAdditiveTerms(pieces)
	default:
		return expr
	}
}
