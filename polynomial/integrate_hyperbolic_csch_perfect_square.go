package polynomial

import (
	"math/big"
	"strings"

	"ferratica/ast"
)

// Hyperbolic cosecant radical with a perfect-square radicand (RUBI batch 16, 6.6.2): odd powers of
// R = a + b*csch(theta) with b = +-i*a, integrated by the chain-rule substitution
// v = coth(theta)/sqrt(R), which makes the integrand RATIONAL in v.
//
// WHY. The rows
//
//	sqrt(3 +- 3*i*csch(x)),  sqrt(-3 +- 3*i*csch(x)),  sqrt(a - i*a*csch(c+d*x)),
//	(a + i*a*csch(c+d*x))^(1/2), ^(3/2), ^(5/2),  1/(a + i*a*csch(c+d*x))^(1/2), ^(3/2)
//
// were Undecided. The exact core reads the imaginary unit as a FREE symbol, so the square factor of
// the radicand is invisible to it (as for 1 + i*sinh, integrate_hyperbolic_half_angle_radical_rational.go),
// and no earlier route owns a radical of csch. RUBI's answers, atanh(coth(theta)*sqrt(a)/sqrt(R)), are
// inverse hyperbolic functions of exactly this v.
//
// THE RADICAND IS A SQUARE, BUT NOT A MOBIUS SQUARE IN e^theta. With t = e^theta, csch(theta) =
// 2t/(t^2-1) and
//
//	a + eps*i*a*csch(theta) = a*(t^2 + 2*eps*i*t - 1)/(t^2 - 1) = a*(t + eps*i)^2/(t^2 - 1),   eps = +-1,
//
// because (eps*i)^2 = -1 (note t^2 - 1 is NOT (t - eps*i)(t + eps*i) = t^2 + 1). The curve
// y^2 (t^2-1) = a (t+eps*i)^2 is a conic, not a rational curve in (t, y), so y = sqrt(R) alone does
// not rationalize the integrand; the second coordinate is coth(theta) (equivalently sqrt(t^2-1)/t).
//
// THEOREM. Let theta = c0 + d*x with slope d = dtheta/dx a nonzero constant (free of x; it may be a
// parameter), c = csch(theta), C = coth(theta), so that D(c) = -d*c*C, D(C) = -d*c^2 and
// C^2 = 1 + c^2 (DLMF 4.35 / NIST Handbook 4.35.2, cosh^2 - sinh^2 = 1). Let R = a*(1 + eps*i*c) with
// constants a != 0 and eps in {+1, -1}, y = R^(1/2) (principal) and v = C/y. Using ONLY y^2 = R,
// C^2 = 1 + c^2 and (eps*i)^2 = -1 (so every identity holds on EVERY branch):
//
//	v^2 = C^2/R = (1 + c^2)/(a (1 + eps*i*c)) = (1 - eps*i*c)/a          [(1+c^2) = (1+eps*i*c)(1-eps*i*c)],
//	hence c = eps*i*(a v^2 - 1)   and   R = a (2 - a v^2);
//	D(R) = a*eps*i*D(c) = -a*eps*i*d*c*C,
//	D(v) = (D(C) y - C D(y))/y^2 = [ -d c^2 y + a*eps*i*d*c*C^2/(2y) ] / y^2
//	     = (d c/(2 y^3)) [ -2 c y^2 + a*eps*i*C^2 ]                      (D(y) = D(R)/(2y))
//	     = (d c/(2 y^3)) * a*eps*i*(1 + eps*i*c)^2                       [-2c(1+eps*i*c) + eps*i(1+c^2) = eps*i(1+eps*i*c)^2]
//	     = (d*eps*i/(2a)) c y                                             [(1+eps*i*c)^2 = y^4/a^2],
//
// and substituting c = eps*i*(a v^2 - 1) once more (eps^2 i^2 = -1):
//
//	D(v) = (d/(2a)) (1 - a v^2) y,      i.e.     y dx = 2a dv / (d (1 - a v^2)).
//
// Let the integrand be F = K R^(k/2) with K free of x and k = 2n + 1 odd (n possibly negative). Principal
// powers satisfy z^(k/2) = (z^(1/2))^k for integer k (Corless-Jeffrey, The Unwinding Number, Thm 5(c):
// (z^v)^w = z^(vw) exp(2 pi i w K(v ln z)) with K((1/2) ln z) = 0 because |Im((1/2) ln z)| <= pi/2 < pi), so
// R^(k/2) = y^k = R^n y exactly and
//
//	F dx = K R^n y dx = (2 a K/d) (a (2 - a v^2))^n / (1 - a v^2) dv.
//
// By the chain rule (Bronstein, Symbolic Integration I, section 3.2, Lemma 3.2.2: D(H(v)) = H'(v) D(v),
// extended to quotients and logarithms of rational functions), integral F dx = H(v), where H is ANY
// antiderivative in X of the RATIONAL function
//
//	h(X) = (2 a K/d) (a (2 - a X^2))^n / (1 - a X^2).
//
// The sign eps has dropped out: it only decides that the radicand is the square, and the image is the
// same for +-i*a. The worked case a = 3, k = 1, d = 1 is h = 6/(1 - 3 X^2), whose antiderivative
// 2 sqrt(3) atanh(sqrt(3) X) at X = coth(x)/sqrt(3 + 3 i csch x) is RUBI's
// 2 atanh(coth(x)/sqrt(1 + i csch x)) sqrt(3) verbatim; for n = -1 the image (2/d)/((2 - a X^2)(1 - a X^2))
// splits into the two atanh terms RUBI prints. The image was also checked by finite differences at
// random complex points (both signs of eps and of a, k = -3 .. 5) before this file was written, and
// TestHyperbolicCschPerfectSquareImageIdentity checks F = h(v) D(v) with complex AD.
//
// WHICH eps ARE SQUARES. R = a + b*csch(theta) is a constant times a square in the function field
// exactly when the numerator t^2 + (b/a) t*2 - 1 has a double root, i.e. (b/a)^2 = -1, b = +-i*a. For
// every other b the numerator a t^2 + 2 b t - a has two distinct roots (discriminant 4(b^2 + a^2)), the
// radicand has four distinct branch points in t and the curve is elliptic, so the route DECLINES
// (halfAngleRadicand, radicalStringIsZero on b -+ i*a, exact in Q(symbols)); so does every other call
// (a + b*sech(theta) is not this shape). A decline is "not handled", never a verdict.
//
// HYPOTHESES AND WHERE EACH IS CHECKED (every decision is exact; no floating point):
//   - every x-dependent call is csch of ONE argument theta (formatExpr string equality) or the
//     sqrt that wraps a radicand; the other spelling csch = 1/sinh is NOT handled (a sinh call
//     declines): hyperbolicCschScanTheta;
//   - f = dtheta/dx parses, is free of x and is not provably 0: halfAngleSlope (csch(x^2) declines);
//   - every x-dependent factor of the integrand is a radical (sqrt(.) or base^q, q of denominator 2)
//     of the same radicand a + b*csch(theta) with b = +-i*a, a != 0, and their exponents sum to k/2
//     with k odd (an even k is rational in csch and another route owns it); no other x-dependent
//     factor (a cofactor g(csch), an integer power of the radicand included, would need
//     c = eps*i*(a v^2 - 1) in the image, which is correct but outside this route's tests) and no
//     secondary radical: halfAngleClassify with the csch scan, then g trivial and gHasRadical false;
//   - the constant factor K and the overall sign are carried verbatim.
//
// BRANCHES. No branch is chosen: y^2 = R, C^2 = 1 + c^2 and (eps*i)^2 = -1 are identities of VALUES,
// so the image holds pointwise. The answer is H(X) at X = coth(theta)/sqrt(R) with the integrand's OWN
// radicand; each log / atanh / arctan in H jumps by a locally constant amount across its cut
// (Corless-Jeffrey 1996), which the antiderivative absorbs.
//
// ACCEPTANCE. As for hyperbolic-half-angle-radical-rational: the inner answer to the rational image
// counts as an EXACT proof only through innerOutcomeEvidenceFor or the field certificates
// (halfAngleIntegrateImage); otherwise the transported answer is returned only when
// verifyRenderedAnswerNumeric(integrand, answer) is renderedMatch, with *exactProof = false. The
// dispatch entry is the "hyperbolic-csch-perfect-square-radical" row of the parametric substitution
// block in tryStructuredPreExactOutcome (integration_special_candidates.go); the acceptance review is
// in preexact_acceptance.go (soundPreExactTheorems).

// hyperbolicCschPlan is the substitution of one integrand: the image h(X) in the fresh variable
// UName, the theta and radicand of the integrand, and the structure the tests check.
type hyperbolicCschPlan struct {
	Image    ast.Expr // h(X), folded
	UName    string
	Theta    ast.Expr // the integrand's own argument of csch
	Radicand ast.Expr // the integrand's own a + b*csch(theta), as written
	Alpha    ast.Expr // a
	Slope    ast.Expr // d = dtheta/dx
	K        ast.Expr // the x-free factor (with the overall sign)
	OddN     *big.Int // k with F = K*R^(k/2)
	Method   string
}

const hyperbolicCschMethod = "hyperbolic-csch-perfect-square-radical"

// planHyperbolicCschPerfectSquare recognizes F = K R^(k/2), R = a + b*csch(theta), b = +-i*a, k odd,
// and builds the image of the header theorem. It performs no integration. ok=false is "not handled".
func planHyperbolicCschPerfectSquare(expr ast.Expr, variable string) (hyperbolicCschPlan, bool) {
	if expr == nil || variable == "" {
		return hyperbolicCschPlan{}, false
	}
	root := cloneExprAST(expr)
	theta, ok := hyperbolicCschScanTheta(root, variable)
	if !ok {
		return hyperbolicCschPlan{}, false
	}
	thetaText := formatExpr(theta)
	slope, ok := halfAngleSlope(thetaText, variable)
	if !ok {
		return hyperbolicCschPlan{}, false
	}
	// Every x-dependent factor must be a radical with a half-integer exponent.
	nums, dens, _ := collectMulFactors(root)
	for _, factors := range [][]ast.Expr{nums, dens} {
		for _, f := range factors {
			if !exprDependsOnVariable(f, variable) {
				continue
			}
			_, q, isRadical, valid := halfAngleRadicalFactor(f)
			if !valid || !isRadical || q.Denom().Cmp(big.NewInt(2)) != 0 {
				return hyperbolicCschPlan{}, false
			}
		}
	}
	// t stands for csch(theta); the scan is a halfAngleScan whose base is csch, so that the shared
	// classifier replaces csch(theta) -> t and declines a coth(theta) (the complement).
	tName := freshVariableName("__ht", root)
	scan := halfAngleScan{
		base: "csch", complement: "coth", reciprocal: "sinh", hyperbolic: true,
		method: hyperbolicCschMethod, theta: cloneExprAST(theta),
	}
	parts, ok := halfAngleClassify(root, variable, scan, thetaText, tName)
	if !ok || parts.gHasRadical {
		return hyperbolicCschPlan{}, false
	}
	// b = +-i*a with a != 0, decided exactly; the sign eps does not enter the image.
	alphaText, _, ok := halfAngleRadicand(parts.radicals, tName, scan.imaginaryEps())
	if !ok {
		return hyperbolicCschPlan{}, false
	}
	alpha, err := parseStandaloneExpr(alphaText)
	if err != nil || alpha == nil {
		return hyperbolicCschPlan{}, false
	}

	uName := freshVariableName("u", root)
	image := hyperbolicCschImage(alpha, slope, parts.k, parts.oddN, uName)
	return hyperbolicCschPlan{
		Image:    image,
		UName:    uName,
		Theta:    theta,
		Radicand: cloneExprAST(parts.radicand),
		Alpha:    alpha,
		Slope:    slope,
		K:        parts.k,
		OddN:     parts.oddN,
		Method:   hyperbolicCschMethod,
	}, true
}

// hyperbolicCschImage is h(X) = (2 a K/d) (a (2 - a X^2))^n / (1 - a X^2) with n = (k-1)/2, folded.
func hyperbolicCschImage(alpha, slope, k ast.Expr, oddN *big.Int, uName string) ast.Expr {
	one := ast.NewNumberLiteral(big.NewRat(1, 1))
	two := ast.NewNumberLiteral(big.NewRat(2, 1))
	uSquared := ast.NewPower(ast.NewVariable(uName), two)
	alphaX2 := ast.NewMul(cloneExprAST(alpha), uSquared)

	nHalf := new(big.Int).Sub(oddN, big.NewInt(1))
	nHalf.Rsh(nHalf, 1) // (k-1)/2 for k odd, exact for negative k as well

	scale := ast.NewDiv(ast.NewMul(two, cloneExprAST(alpha)), cloneExprAST(slope))
	var image ast.Expr = ast.NewMul(scale, cloneExprAST(k))
	if nHalf.Sign() != 0 {
		rImage := ast.NewMul(cloneExprAST(alpha), ast.NewSub(two, cloneExprAST(alphaX2)))
		image = ast.NewMul(image, ast.NewPower(rImage, ast.NewNumberLiteral(new(big.Rat).SetInt(nHalf))))
	}
	image = ast.NewDiv(image, ast.NewSub(one, cloneExprAST(alphaX2)))
	return foldAST(image)
}

// hyperbolicCschScanTheta finds the single argument theta of every csch call whose argument depends on
// the variable. A sqrt call is looked through; any other x-dependent call (sinh, cosh, coth, sech, log,
// ...) declines, because the integrand must be a function of csch(theta) only.
func hyperbolicCschScanTheta(root ast.Expr, variable string) (ast.Expr, bool) {
	var theta ast.Expr
	thetaText := ""
	bad := false
	var walk func(ast.Expr)
	walk = func(e ast.Expr) {
		if bad || e == nil {
			return
		}
		switch n := e.(type) {
		case *ast.CallExpr:
			if n.Callee == nil || len(n.Args) != 1 {
				if anyArgDependsOn(n.Args, variable) {
					bad = true
				}
				return
			}
			if !exprDependsOnVariable(n.Args[0], variable) {
				return
			}
			switch strings.ToLower(n.Callee.Name) {
			case "csch":
				text := formatExpr(n.Args[0])
				if thetaText == "" {
					thetaText = text
					theta = cloneExprAST(n.Args[0])
				} else if text != thetaText {
					bad = true
				}
			case "sqrt":
				walk(n.Args[0])
			default:
				bad = true
			}
		case *ast.UnaryExpr:
			walk(n.Expr)
		case *ast.BinaryExpr:
			walk(n.Left)
			walk(n.Right)
		}
	}
	walk(root)
	if bad || theta == nil {
		return nil, false
	}
	return theta, true
}

// anyArgDependsOn reports whether some argument mentions the variable.
func anyArgDependsOn(args []ast.Expr, variable string) bool {
	for _, a := range args {
		if exprDependsOnVariable(a, variable) {
			return true
		}
	}
	return false
}

// tryIntegrateHyperbolicCschPerfectSquare integrates K (a + b*csch(theta))^(k/2), b = +-i*a, k odd, by
// the chain-rule substitution v = coth(theta)/sqrt(a + b*csch(theta)) (see the header comment for the
// theorem). exactProof is set when the inner antiderivative of the rational image was certified.
func tryIntegrateHyperbolicCschPerfectSquare(expr ast.Expr, variable string, exactProof *bool) (string, bool) {
	if exactProof != nil {
		*exactProof = false
	}
	plan, ok := planHyperbolicCschPerfectSquare(expr, variable)
	if !ok {
		return "", false
	}
	imageText := strings.TrimSpace(formatExpr(plan.Image))
	if imageText == "" {
		return "", false
	}
	params := collectFreeParams(plan.Image, plan.UName)
	anti, exact, why, ok := halfAngleIntegrateImage(plan.Method, imageText, plan.UName, params, true)
	if !ok {
		return "", false
	}
	antiAST, perr := parseStandaloneExpr(anti)
	if perr != nil || antiAST == nil {
		return "", false
	}
	// Only an ELEMENTARY inner answer is this route's to ship (an image with a non-elementary
	// antiderivative belongs to the special-function routes).
	if !astCallsWithin(antiAST, halfAngleElementaryCalls...) {
		reportInnerEvidenceDecline(plan.Method, "inner answer is not elementary", imageText)
		return "", false
	}
	// v = coth(theta) / sqrt(R), with the integrand's OWN radicand and argument.
	vAST := ast.NewDiv(
		ast.NewCall("coth", cloneExprAST(plan.Theta)),
		ast.NewCall("sqrt", cloneExprAST(plan.Radicand)),
	)
	answerAST := substituteSymbolAST(antiAST, plan.UName, vAST)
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
	reportInnerEvidenceDecline(plan.Method, why, imageText)
	return "", false
}
