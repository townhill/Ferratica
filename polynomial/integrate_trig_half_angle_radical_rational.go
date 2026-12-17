package polynomial

import (
	"fmt"
	"math/big"
	"strings"

	"ferratica/ast"
)

// tryIntegrateTrigHalfAngleRadicalRational integrates a rational function of T(theta) times an
// ODD half-integer power of the half-angle radicand R = alpha*(1 + eps*T(theta)), by the
// substitution v = C(theta)/sqrt(R), which makes the integrand RATIONAL in v
// (Ferratica-mdz9k).
//
// WHY. The RUBI 4.1.3 families
//
//	(A+B sin)/((c+d sin) sqrt(a+a sin)),   (A+B sin) sqrt(a+a sin)/(c+d sin)^2,
//	(a+a sin)^(5/2) (A+B sin)/(c+d sin)^3, (A+B sin)/((a+a sin)^(3/2) (c+d sin)^2)
//
// are elementary, but the exact core meets them as a tower over Q(A,B,a,c,d,f) and declines on a
// coefficient-work budget in the Rothstein-Trager residue resultant: an undecided decline, not a
// proof. RUBI's answers are atanh(cos(theta) sqrt(a) sqrt(d) / (sqrt(c+d) sqrt(a+a sin theta)))
// forms, i.e. an inverse hyperbolic function of exactly this v.
//
// THEOREM (the half-angle substitution). Let theta = alpha0 + f x with slope f = dtheta/dx a
// nonzero constant (free of x; it may be a parameter), T in {sin, cos}, C the complementary
// function, sigma = +1 for T = sin and -1 for T = cos, so that D(T(theta)) = sigma f C(theta) and
// D(C(theta)) = -sigma f T(theta). Let R = alpha + beta T(theta) with constants alpha != 0 and
// beta = eps alpha, eps in {+1, -1}. Put w = R^(1/2) (principal) and v = C(theta)/w. Using ONLY
// w^2 = R, C^2 = 1 - T^2 and eps^2 = 1 (so every identity below holds on EVERY branch):
//
//	v^2 = C^2/R = (1 - T^2)/(alpha (1 + eps T)) = (1 - eps T)/alpha,
//	hence T = eps (1 - alpha v^2) and R = alpha (2 - alpha v^2);
//	D(v) = -sigma f [ alpha T + (beta/2)(T^2 + 1) ] / w^3
//	     = -sigma f (eps alpha/2) (T + eps)^2 / w^3
//	     = -sigma f (eps alpha/2) (R/alpha)^2 / w^3 = -sigma eps f w / (2 alpha),
//
// so w = (-2 alpha sigma eps / f) D(v) (1/(sigma eps) = sigma eps). Let the integrand be
//
//	F = K g(T(theta)) R^(N/2),   N = 2n + 1 odd (n possibly negative),
//
// with K free of x and g a rational function of T alone with constant coefficients. Principal
// powers satisfy z^(k/2) = (z^(1/2))^k for integer k, so R^(N/2) = w^N = R^n w exactly, and
//
//	F = (-2 alpha sigma eps / f) K g(eps (1 - alpha v^2)) (alpha (2 - alpha v^2))^n D(v).
//
// By the chain rule for a rational function of v with constant coefficients (Bronstein, Symbolic
// Integration I, section 3.2, Lemma 3.2.2: D(P(v)) = P'(v) D(v), extended to quotients and to
// logarithms of them), integral F dx = H(v), where H is ANY antiderivative in X of the RATIONAL
// function
//
//	h(X) = (-2 alpha sigma eps / f) K g(eps (1 - alpha X^2)) (alpha (2 - alpha X^2))^n.
//
// Each logarithm, arctangent or inverse hyperbolic function in H(X) has a branch cut that v
// crosses; the jump is locally constant (Corless-Jeffrey 1996), so H(v) still differentiates to
// H'(v) D(v) wherever H is analytic at v, which is the content of the identity above. The
// substitution is a CHANGE OF VARIABLE for an antiderivative, not for a definite integral, so no
// monotonicity of v on an interval is needed.
//
// SOURCES. The chain rule and the constant-coefficient hypothesis: Bronstein, Symbolic Integration
// I, section 3.2 (Lemma 3.2.2). The inner integral is a rational function of X over Q(params): the
// transcendental base case of the same book (Ch. 2 Hermite reduction, Ch. 2 Rothstein-Trager),
// carried out by integrateInnerOutcome. Branch correctness of the principal powers:
// Corless-Jeffrey, "The Unwinding Number" (1996), eq. (5) and Theorems 1-5.
//
// HYPOTHESES AND WHERE EACH IS CHECKED (every decision is exact; no floating point):
//   - all calls to sin/cos/csc/sec share ONE argument theta (formatExpr string equality), and sin
//     and cos do not both occur (csc counts as sin, sec as cos), so C never occurs and the
//     integrand is a function of T(theta) and radicals of R only: scanHalfAngleFamily;
//   - f = dtheta/dx (DifferentiateString) parses, is free of x, and is not provably 0
//     (radicalStringIsZero, an exact test in Q(symbols)): halfAngleSlope;
//   - the radical factors (sqrt(.), or base^q with q a non-integer rational whose denominator is
//     2) have, after T(theta) -> t, bases that are polynomials of degree exactly 1 in t with
//     coefficients free of x (affineCoeffStringsFromExpr, an exact build in Q(params)), the same
//     (alpha, beta) up to an EXACT zero test of the coefficient differences, alpha != 0, and
//     beta - alpha = 0 (eps = +1) or beta + alpha = 0 (eps = -1), each decided by
//     radicalStringIsZero: halfAngleRadicand. Anything else (a + b sin with b != +-a is an
//     elliptic integral) is declined, never a verdict;
//   - the radical exponents sum to N/2 with N odd: halfAngleClassify. N even means R^(N/2) is
//     rational in T and another route owns it;
//   - every other x-dependent factor becomes, after T -> t (and csc, sec -> 1/t), a rational
//     function of t with constant coefficients and integer exponents, with no call and no x:
//     halfAngleRationalInT. Factors free of x form K and are carried verbatim;
//   - SECONDARY RADICALS (extension, Ferratica-mdz9k): a radical factor S^q (sqrt(S), or q a
//     non-integer rational of any denominator, |num|, den <= 64) whose base is NOT of the primary
//     shape (denominator-2 exponent on an affine alpha + beta t with beta = +-alpha, alpha != 0) is
//     kept inside g as (S(t))^q, provided S, after T -> t, is a rational function of t with
//     constant coefficients and no x (halfAngleRationalInT on the replaced base). Exactly ONE
//     primary radicand must remain; N is summed over the primary factors only. Two different
//     primary-shaped bases (sqrt(a+a sin)*sqrt(c-c sin)) are declined: halfAngleRadicand compares
//     them exactly. A radical of the primary radicand with an exponent of denominator other than
//     2 is secondary too.
//
// SECONDARY RADICALS AND THE BRANCH. The image is then ALGEBRAIC in X: g(eps(1 - alpha X^2)) contains
// (S(eps(1 - alpha X^2)))^q. The theorem is unchanged because the substitution is an identity of
// VALUES, not of branches: at X = v the complex number S(eps(1 - alpha v^2)) equals S(T(theta))
// exactly (T = eps(1 - alpha v^2) uses only w^2 = R, C^2 = 1 - T^2, eps^2 = 1), so its PRINCIPAL
// power (S)^q, a function of that one value, is the same number on both sides. D(v) is unaffected
// by S. What the inner integration must supply is an antiderivative H(X) of the algebraic h, and the
// chain rule applies wherever H is analytic at v. Whether the inner answer is analytic along the
// path (a branch cut of H crossing the image of x) is not assumed: the evidence tiers below decide
// it (exact certificate, otherwise the both-sign numeric Match on the integrand).
//
// ACCEPTANCE. The inner answer to the (rational or algebraic) image counts as an EXACT proof only through
// innerOutcomeEvidenceFor (a Success with a genuine verification record, or a pair certified by
// the field certificates); then *exactProof = true and the substitution v is a theorem. If the
// inner answer printed a formula without that evidence, the back-substituted answer is returned
// only when verifyRenderedAnswerNumeric(integrand, answer) is renderedMatch, with
// *exactProof = false (numeric evidence is not a proof). Otherwise the route declines.
//
// HYPERBOLIC CASE (Ferratica-60co3). T in {sinh, cosh} with R = alpha*(1 + eps*T), eps = +-i
// for sinh and +-1 for cosh, is the same substitution with C^2 = T^2 + mu in place of C^2 = 1 - T^2;
// the theorem is in integrate_hyperbolic_half_angle_radical_rational.go. The scanner
// (scanHalfAngleFamily), the classifier, the radicand test and the image integration below are
// shared; only halfAngleImageParts (T, R and the Jacobian factor) depends on the family.
//
// The route is NOT wired into the integration dispatch by this file.
func tryIntegrateTrigHalfAngleRadicalRational(expr ast.Expr, variable string, exactProof *bool) (string, bool) {
	if out, ok := halfAngleRadicalRationalOnce(expr, variable, exactProof); ok {
		return out, true
	}
	return halfAngleRadicalRationalByLinearity(expr, variable, exactProof)
}

// halfAngleRadicalRationalByLinearity splits the first numerator factor that is a SUM of x-dependent
// terms (e.g. A + C*cos(theta)^2) and integrates each term with the route, summing the answers
// (linearity of the integral). The whole image of (A+C*cos^2)/(cos^(3/2)*sqrt(a+a*cos)) is a
// parametric conic the core answers only with an unreadable root sum, while each term's image
// integrates to a readable arctan form (Ferratica-mdz9k). Every term must succeed; the sum is
// exact when every term was.
func halfAngleRadicalRationalByLinearity(expr ast.Expr, variable string, exactProof *bool) (string, bool) {
	return halfAngleRadicalRationalByLinearityFamily(expr, variable, exactProof, halfAngleCircularFamily)
}

// halfAngleRadicalRationalByLinearityFamily is halfAngleRadicalRationalByLinearity for the given
// family (circular or hyperbolic).
func halfAngleRadicalRationalByLinearityFamily(expr ast.Expr, variable string, exactProof *bool, fam halfAngleFamily) (string, bool) {
	if exactProof != nil {
		*exactProof = false
	}
	if expr == nil {
		return "", false
	}
	nums, dens, sign := collectMulFactors(cloneExprAST(expr))
	split := -1
	var terms []ast.Expr
	for i, f := range nums {
		if !exprDependsOnVariable(f, variable) {
			continue
		}
		if ts := additiveTermsWithSigns(f); len(ts) >= 2 && len(ts) <= 6 {
			split, terms = i, ts
			break
		}
	}
	if split < 0 {
		return "", false
	}
	allExact := true
	var answers []string
	for _, term := range terms {
		factors := make([]ast.Expr, 0, len(nums))
		for i, f := range nums {
			if i == split {
				factors = append(factors, term)
			} else {
				factors = append(factors, cloneExprAST(f))
			}
		}
		var piece ast.Expr = multiplyExprs(factors)
		if len(dens) > 0 {
			piece = ast.NewDiv(piece, multiplyExprs(dens))
		}
		if sign < 0 {
			piece = ast.NewMul(ast.NewNumberLiteral(big.NewRat(-1, 1)), piece)
		}
		if !exprDependsOnVariable(piece, variable) {
			return "", false
		}
		exact := false
		out, ok := halfAngleRadicalRationalOnceFamily(piece, variable, &exact, fam)
		if !ok {
			return "", false
		}
		if !exact {
			allExact = false
		}
		answers = append(answers, "("+out+")")
	}
	if exactProof != nil {
		*exactProof = allExact
	}
	return strings.Join(answers, " + "), true
}

// halfAngleRadicalRationalOnce is the route on the integrand as a whole.
func halfAngleRadicalRationalOnce(expr ast.Expr, variable string, exactProof *bool) (string, bool) {
	return halfAngleRadicalRationalOnceFamily(expr, variable, exactProof, halfAngleCircularFamily)
}

// halfAngleRadicalRationalOnceFamily is halfAngleRadicalRationalOnce for the given family: the
// circular one (T = sin or cos) or the hyperbolic one (T = sinh or cosh,
// integrate_hyperbolic_half_angle_radical_rational.go). Only the scanner's names, the radicand's
// unit eps and the image's T, R and Jacobian factor (halfAngleImageParts) depend on it.
func halfAngleRadicalRationalOnceFamily(expr ast.Expr, variable string, exactProof *bool, fam halfAngleFamily) (string, bool) {
	if exactProof != nil {
		*exactProof = false
	}
	if expr == nil || variable == "" {
		return "", false
	}
	root := cloneExprAST(expr)

	// T, theta and the family constants.
	scan, ok := scanHalfAngleFamily(root, variable, fam)
	if !ok {
		return "", false
	}
	thetaText := formatExpr(scan.theta)
	slopeAST, ok := halfAngleSlope(thetaText, variable)
	if !ok {
		return "", false
	}

	tName := freshVariableName("__ht", root)
	parts, ok := halfAngleClassify(root, variable, scan, thetaText, tName)
	if !ok {
		return "", false
	}
	alphaText, eps, ok := halfAngleRadicand(parts.radicals, tName, scan.imaginaryEps())
	if !ok {
		return "", false
	}
	alphaAST, err := parseStandaloneExpr(alphaText)
	if err != nil || alphaAST == nil {
		return "", false
	}

	// The image h(X) in a fresh variable.
	uName := freshVariableName("u", root)
	uSym := ast.NewVariable(uName)
	uSquared := ast.NewPower(uSym, ast.NewNumberLiteral(big.NewRat(2, 1)))
	// T and R in X, and the Jacobian factor, by family; R^n with N = 2n + 1.
	tRepl, rImage, scaleAST := halfAngleImageParts(scan, eps, alphaAST, slopeAST, uSquared)
	gSub := substituteSymbolAST(parts.g, tName, tRepl)
	nHalf := new(big.Int).Sub(parts.oddN, big.NewInt(1))
	nHalf.Rsh(nHalf, 1) // (N-1)/2, N odd: exact for negative N as well (arithmetic shift of an even number)
	var image ast.Expr = ast.NewMul(scaleAST, parts.k)
	image = ast.NewMul(image, gSub)
	if nHalf.Sign() != 0 {
		image = ast.NewMul(image, ast.NewPower(rImage, ast.NewNumberLiteral(new(big.Rat).SetInt(nHalf))))
	}
	if scan.imaginaryEps() {
		image = foldAST(halfAngleFoldImaginaryFactors(image))
	}
	imageText := strings.TrimSpace(formatExpr(image))
	if imageText == "" {
		return "", false
	}

	params := collectFreeParams(image, uName)
	anti, exact, why, ok := halfAngleIntegrateImage(scan.method, imageText, uName, params, !parts.gHasRadical)
	if !ok {
		return "", false
	}
	// v = C(theta) / sqrt(R), with the integrand's OWN radicand and argument.
	vAST := ast.NewDiv(
		ast.NewCall(scan.complement, cloneExprAST(scan.theta)),
		ast.NewCall("sqrt", cloneExprAST(parts.radicand)),
	)
	antiAST, perr := parseStandaloneExpr(anti)
	if perr != nil || antiAST == nil {
		return "", false
	}
	// This route transports ELEMENTARY inner answers. A special-function antiderivative of an
	// algebraic image (Hypergeometric2F1 for (1+sin)^(1/3)*sqrt(1+sin), an incomplete beta integral)
	// is a correct answer for the image but is not this route's to ship: the post-core routes own it.
	if !astCallsWithin(antiAST, halfAngleElementaryCalls...) {
		reportInnerEvidenceDecline(scan.method, "inner answer is not elementary", imageText)
		return "", false
	}
	if scan.hyperbolic {
		antiAST = halfAngleTidyImaginaryUnit(antiAST)
	}
	answerAST := substituteSymbolAST(antiAST, uName, vAST)
	answer := strings.TrimSpace(formatExpr(answerAST))
	if answer == "" {
		return "", false
	}
	if exact {
		if exactProof != nil {
			*exactProof = true
		}
		return answer, true
	}
	integrandText := strings.TrimSpace(formatExpr(expr))
	if verifyRenderedAnswerNumeric(integrandText, answer, variable) == renderedMatch {
		return answer, true
	}
	reportInnerEvidenceDecline(scan.method, why, imageText)
	return "", false
}

// halfAngleElementaryCalls are the calls an inner answer may contain: radicals, logarithms, the
// inverse circular and hyperbolic functions, and the absolute value.
var halfAngleElementaryCalls = []string{
	"sqrt", "log", "ln", "exp", "abs",
	"atan", "arctan", "atanh", "arctanh", "asin", "arcsin", "acos", "arccos",
	"asinh", "arcsinh", "acosh", "arccosh",
}

// halfAngleIntegrateImage integrates the rational image h(X) and reports whether the answer is
// EXACTLY certified (innerOutcomeEvidenceFor, or the field certificates of the pre-exact gate), with
// the reason when it is not. Two tiers, each returning only an answer the parser can read back
// (a root-sum cannot be transported):
//
//  1. the full pipeline on the image (integrateInnerOutcome);
//  2. when that prints no readable formula, the even-rational split: h is a rational function of
//     X^2 over Q(params), so its partial fractions in z = X^2 need only LINEAR poles over the
//     parameter field, and each repeated quadratic (p - q X^2)^k integrates by Hermite recurrence
//     with no algebraic constant in the coefficient arithmetic (integrateEvenRationalSplit). The
//     core's Rothstein-Trager step over the parameter field meets the PRODUCT of the two quadratic
//     denominators (2 - aX^2) and (c + d eps - d eps a X^2) as one degree-4 polynomial and answers
//     with an unreadable root-sum of a quartic; the split never forms that product.
//
// Neither tier's answer is trusted for its own sake: tier 2 is certified here by the same exact
// field certificates, and an uncertified one is left to the caller's numeric gate.
func halfAngleIntegrateImage(method, imageText, uName string, params []string, rationalImage bool) (anti string, exact bool, why string, ok bool) {
	readable := func(s string) bool {
		s = strings.TrimSpace(s)
		if s == "" || isNonElementaryOutputString(s) || strings.Contains(strings.ToLower(s), "non-elementary") {
			return false
		}
		parsed, err := parseStandaloneExpr(s)
		return err == nil && parsed != nil
	}
	outcome, err := integrateInnerOutcome(imageText, uName, params)
	if err == nil && outcome != nil && readable(outcome.Formatted) {
		exact, why = innerOutcomeEvidenceFor(imageText, uName, outcome)
		return strings.TrimSpace(outcome.Formatted), exact, why, true
	}
	reportInnerEvidenceDecline(method, "full pipeline printed no readable formula", imageText)
	if !rationalImage {
		// Tier 2 is a rational-function method: an image with a secondary radical is not its input.
		return "", false, "", false
	}
	imageAST, perr := parseStandaloneExpr(imageText)
	if perr != nil || imageAST == nil {
		return "", false, "", false
	}
	split, splitOK := integrateEvenRationalSplit(imageAST, uName)
	if !splitOK || !readable(split) {
		return "", false, "", false
	}
	split = strings.TrimSpace(split)
	if cert, certOK := preExactTranscendentalFieldCertificate(imageText, split, uName); certOK {
		return split, true, "even-rational split certified exactly: " + sanitizePreExactText(cert.Details), true
	}
	if cert, certOK := preExactExactFieldCertificate(imageText, split, uName); certOK {
		return split, true, "even-rational split certified exactly: " + sanitizePreExactText(cert.Details), true
	}
	return split, false, "even-rational split is not exactly certified", true
}

// halfAngleSlope returns f = dtheta/dx as an AST. It must be free of the variable and not provably
// zero.
func halfAngleSlope(thetaText, variable string) (ast.Expr, bool) {
	text, err := DifferentiateString(thetaText, variable)
	if err != nil {
		return nil, false
	}
	text = strings.TrimSpace(text)
	if text == "" || radicalStringIsZero(text) {
		return nil, false
	}
	parsed, perr := parseStandaloneExpr(text)
	if perr != nil || parsed == nil || exprDependsOnVariable(parsed, variable) {
		return nil, false
	}
	return parsed, true
}

// halfAngleRadical is one primary radical factor, after T(theta) -> t.
type halfAngleRadical struct {
	original ast.Expr // the base as written (a clone), in terms of x
	replaced ast.Expr // the base with T(theta) -> t
}

// halfAngleParts is the decomposition F = K g(t) R^(N/2), with g rational in t or ALGEBRAIC in t
// (secondary radicals S(t)^q kept inside g).
type halfAngleParts struct {
	k           ast.Expr // product of the x-free factors, with the overall sign
	g           ast.Expr // the function of t (rational, or with secondary radicals)
	radicals    []halfAngleRadical
	radicand    ast.Expr // the integrand's own R, as a clone
	oddN        *big.Int // N = 2 * (sum of the PRIMARY radical exponents), odd
	gHasRadical bool     // g contains a secondary radical, so the image h(X) is algebraic
}

// halfAngleSecondaryExponentCap bounds the numerator and denominator of a secondary exponent.
const halfAngleSecondaryExponentCap = 64

// halfAngleRadicalItem is a radical factor met during classification, before it is known whether it
// is the primary radicand or a secondary one.
type halfAngleRadicalItem struct {
	original, replaced ast.Expr
	q                  *big.Rat
	num                bool
}

// halfAngleClassify splits the integrand's multiplicative factors into K (free of x), the PRIMARY
// radical factors (one radicand R = alpha(1 + eps t), exponents with denominator 2), and g
// (everything else, rewritten in t). A radical factor whose base is not of the primary shape is a
// SECONDARY radical: it stays in g as (S(t))^q, provided S is a rational function of t with
// constant coefficients and q is a non-integer rational of bounded size.
func halfAngleClassify(root ast.Expr, variable string, scan halfAngleScan, thetaText, tName string) (halfAngleParts, bool) {
	nums, dens, sign := collectMulFactors(root)
	var kNum, kDen, gNum, gDen []ast.Expr
	var items []halfAngleRadicalItem
	classify := func(factor ast.Expr, num bool) bool {
		if !exprDependsOnVariable(factor, variable) {
			if num {
				kNum = append(kNum, cloneExprAST(factor))
			} else {
				kDen = append(kDen, cloneExprAST(factor))
			}
			return true
		}
		if base, q, isRadical, valid := halfAngleRadicalFactor(factor); !valid {
			return false
		} else if isRadical {
			replacedBase, okRep := replaceHalfAngleTrig(cloneExprAST(base), scan, thetaText, tName)
			if !okRep || exprDependsOnVariable(replacedBase, variable) {
				return false
			}
			items = append(items, halfAngleRadicalItem{original: cloneExprAST(base), replaced: replacedBase, q: q, num: num})
			return true
		}
		replaced, okRep := replaceHalfAngleTrig(cloneExprAST(factor), scan, thetaText, tName)
		if !okRep || !halfAngleRationalInT(replaced, variable) {
			return false
		}
		if num {
			gNum = append(gNum, replaced)
		} else {
			gDen = append(gDen, replaced)
		}
		return true
	}
	for _, f := range nums {
		if !classify(f, true) {
			return halfAngleParts{}, false
		}
	}
	for _, f := range dens {
		if !classify(f, false) {
			return halfAngleParts{}, false
		}
	}
	// Primary or secondary. Primary: exponent with denominator exactly 2 and a base that is
	// alpha + beta t with alpha != 0 and beta = +-alpha, or +-i*alpha for T = sinh (halfAngleRadicand
	// on that one base).
	// Everything else is secondary and must be rational in t.
	var primaries []halfAngleRadical
	var primaryTemplate *halfAngleRadicalItem
	twiceExponent := new(big.Rat) // N = 2 * sum(+-q) over the PRIMARY factors only
	gHasRadical := false
	for i := range items {
		it := items[i]
		primary := false
		if it.q.Denom().Cmp(big.NewInt(2)) == 0 {
			if _, _, ok := halfAngleRadicand([]halfAngleRadical{{original: it.original, replaced: it.replaced}}, tName, scan.imaginaryEps()); ok {
				primary = true
			}
		}
		if primary {
			primaries = append(primaries, halfAngleRadical{original: it.original, replaced: it.replaced})
			if primaryTemplate == nil {
				primaryTemplate = &items[i]
			}
			delta := new(big.Rat).Mul(it.q, big.NewRat(2, 1))
			if it.num {
				twiceExponent.Add(twiceExponent, delta)
			} else {
				twiceExponent.Sub(twiceExponent, delta)
			}
			continue
		}
		// Secondary radical (S(t))^q: S rational in t with constant coefficients, bounded q.
		bound := big.NewInt(halfAngleSecondaryExponentCap)
		if !halfAngleRationalInT(it.replaced, variable) ||
			it.q.Denom().Cmp(bound) > 0 || it.q.Num().CmpAbs(bound) > 0 {
			return halfAngleParts{}, false
		}
		factor := ast.Expr(ast.NewPower(it.replaced, ast.NewNumberLiteral(new(big.Rat).Set(it.q))))
		if it.num {
			gNum = append(gNum, factor)
		} else {
			gDen = append(gDen, factor)
		}
		gHasRadical = true
	}
	if len(primaries) == 0 || !twiceExponent.IsInt() {
		return halfAngleParts{}, false
	}
	nOdd := new(big.Int).Set(twiceExponent.Num())
	if nOdd.Bit(0) == 0 { // N even: R^(N/2) is rational in T, not this route
		return halfAngleParts{}, false
	}
	k := halfAngleQuotient(kNum, kDen)
	if sign < 0 {
		k = ast.NewMul(ast.NewNumberLiteral(big.NewRat(-1, 1)), k)
	}
	g := halfAngleQuotient(gNum, gDen)
	return halfAngleParts{
		k:           k,
		g:           g,
		radicals:    primaries,
		radicand:    cloneExprAST(primaryTemplate.original),
		oddN:        nOdd,
		gHasRadical: gHasRadical,
	}, true
}

// halfAngleQuotient is (product of nums)/(product of dens), with an empty denominator omitted.
func halfAngleQuotient(nums, dens []ast.Expr) ast.Expr {
	if len(dens) == 0 {
		return multiplyExprs(nums)
	}
	return ast.NewDiv(multiplyExprs(nums), multiplyExprs(dens))
}

// halfAngleRadicalFactor classifies a factor that depends on the variable. A sqrt call, or a power
// whose exponent is a rational constant, is a radical when the exponent is not an integer (any
// denominator; halfAngleClassify decides primary versus secondary). Every other factor is reported
// as not a radical.
func halfAngleRadicalFactor(factor ast.Expr) (base ast.Expr, q *big.Rat, isRadical, valid bool) {
	if call, ok := isSqrtCall(factor); ok {
		return call.Args[0], big.NewRat(1, 2), true, true
	}
	pow, ok := factor.(*ast.BinaryExpr)
	if !ok || pow.Op != ast.BinaryPow {
		return nil, nil, false, true
	}
	e, ok := extractNumericConstant(pow.Right)
	if !ok {
		// A symbolic exponent is outside this family; the later g validation rejects the factor.
		return nil, nil, false, true
	}
	if e.IsInt() {
		return nil, nil, false, true
	}
	return pow.Left, e, true, true
}

// replaceHalfAngleTrig rewrites T(theta) -> t and the reciprocal call (csc, sec, csch or sech of
// theta) -> 1/t. It
// leaves every other call untouched (a leftover call is later rejected). It reports false when the
// tree contains a trig call of the other base on theta (the complement C must not occur).
func replaceHalfAngleTrig(e ast.Expr, scan halfAngleScan, thetaText, tName string) (ast.Expr, bool) {
	ok := true
	var walk func(ast.Expr) ast.Expr
	walk = func(n ast.Expr) ast.Expr {
		switch t := n.(type) {
		case *ast.CallExpr:
			if t.Callee != nil && len(t.Args) == 1 {
				name := strings.ToLower(t.Callee.Name)
				if formatExpr(t.Args[0]) == thetaText {
					switch name {
					case scan.base:
						return ast.NewVariable(tName)
					case scan.reciprocal:
						return ast.NewDiv(ast.NewNumberLiteral(big.NewRat(1, 1)), ast.NewVariable(tName))
					}
					if name == scan.complement {
						ok = false
					}
				}
			}
			args := make([]ast.Expr, len(t.Args))
			for i, a := range t.Args {
				args[i] = walk(a)
			}
			return &ast.CallExpr{Callee: t.Callee, Args: args}
		case *ast.UnaryExpr:
			return &ast.UnaryExpr{Op: t.Op, Expr: walk(t.Expr)}
		case *ast.BinaryExpr:
			return &ast.BinaryExpr{Op: t.Op, Left: walk(t.Left), Right: walk(t.Right)}
		default:
			return n
		}
	}
	out := walk(e)
	return out, ok
}

// halfAngleRationalInT reports whether e is a rational function of the symbols it contains with
// constant coefficients: numbers, symbols other than the integration variable, + - * /, and
// integer powers. A call, a non-integer power or the integration variable is rejected.
func halfAngleRationalInT(e ast.Expr, variable string) bool {
	switch n := e.(type) {
	case *ast.NumberLiteral:
		return n.Value != nil
	case *ast.Symbol:
		return n.Name != variable
	case *ast.UnaryExpr:
		return halfAngleRationalInT(n.Expr, variable)
	case *ast.BinaryExpr:
		switch n.Op {
		case ast.BinaryAdd, ast.BinarySub, ast.BinaryMul, ast.BinaryDiv:
			return halfAngleRationalInT(n.Left, variable) && halfAngleRationalInT(n.Right, variable)
		case ast.BinaryPow:
			p, ok := extractNumericConstant(n.Right)
			if !ok || !p.IsInt() || p.Num().CmpAbs(big.NewInt(64)) > 0 {
				return false
			}
			return halfAngleRationalInT(n.Left, variable)
		}
	}
	return false
}

// halfAngleRadicand decides, exactly, that every radical base is the same affine function
// alpha + beta t with alpha != 0 and beta = eps alpha, and returns alpha as text and the sign of
// eps: eps in {+1, -1}, or eps in {+i, -i} (reported as the sign +1 or -1) when imaginaryEps is set
// (T = sinh, where 1 + i*sinh is the square and 1 + sinh is not). Each test is an exact zero test
// in Q(symbols) (radicalStringIsZero); a radicand that fails both is declined, never judged.
func halfAngleRadicand(radicals []halfAngleRadical, tName string, imaginaryEps bool) (alpha string, eps int, ok bool) {
	var c0, c1 string
	for i, r := range radicals {
		a, b, affine := affineCoeffStringsFromExpr(r.replaced, tName)
		if !affine {
			return "", 0, false
		}
		if i == 0 {
			c0, c1 = a, b
			continue
		}
		if !radicalStringIsZero(fmt.Sprintf("((%s)-(%s))", a, c0)) || !radicalStringIsZero(fmt.Sprintf("((%s)-(%s))", b, c1)) {
			return "", 0, false
		}
	}
	if radicalStringIsZero(c0) {
		return "", 0, false
	}
	unit := ""
	if imaginaryEps {
		unit = "(i)*"
	}
	switch {
	case radicalStringIsZero(fmt.Sprintf("((%s)-%s(%s))", c1, unit, c0)):
		return c0, 1, true
	case radicalStringIsZero(fmt.Sprintf("((%s)+%s(%s))", c1, unit, c0)):
		return c0, -1, true
	}
	return "", 0, false
}
