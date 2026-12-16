package polynomial

import "ferratica/ast"

// tryIntegrateHyperbolicHalfAngleRadicalRational is the hyperbolic case of the half-angle radical
// substitution (integrate_trig_half_angle_radical_rational.go, Ferratica-mdz9k): a rational
// function of T(theta), T in {sinh, cosh}, times an ODD half-integer power of the radicand
// R = alpha*(1 + eps*T(theta)), rationalized by v = C(theta)/sqrt(R) (Ferratica-60co3).
//
// WHY. The RUBI 6.1.5 rows
//
//	1/(a+i*a*sinh(c+d*x))^(1/2), ^(3/2), ^(5/2),   sinh(x)/sqrt(a +- i*a*sinh(x)),
//	(A+B*sinh(x))/(a+i*a*sinh(x))^(k/2)
//
// were Undecided (batch 16, 2026-10-29). The exact core meets them on the tower Q(x)(t1)(y2),
// t1 = exp(c+d*x), y2^2 = ((t1^2-1)*i + 2*t1)*a/(2*t1), and reads i as a FREE symbol in
// normalizeQuadraticSquarefree: the radicand is i*a*(t1-i)^2/(2*t1) only modulo i^2+1, so the square
// factor is not extracted, the model stays singular at t1 = i, and Trager's residue polynomial comes
// out as (16*i^10 + 32*i^8 + 16*i^6)*(...)*z^6, which is 0 mod i^2+1: "no logarithmic terms" for a
// nonzero remainder, an undecided decline (not a verdict). The post-failure hyperbolic radical
// collapse (a*T^2 with T = cosh(u/2) + i*sinh(u/2), integrate_hyperbolic_radical_collapse.go)
// answers the POSITIVE half powers; for the negative ones its radical-free image 1/(K*T) integrates
// only to a root sum (Sigma_{z: -d^2*K^2*z^2 - 2 = 0} z*log(...)), which it cannot re-parse, so it
// declines. RUBI's answers, atanh(cosh(u)*sqrt(a)/(sqrt(2)*sqrt(a+i*a*sinh(u)))), are inverse
// hyperbolic functions of exactly v = cosh(u)/sqrt(R): the circular route's substitution.
//
// THEOREM (hyperbolic half-angle substitution). Let theta = alpha0 + f x with slope f = dtheta/dx a
// nonzero constant (free of x; it may be a parameter), T in {sinh, cosh} and C the other one, so that
// D(T(theta)) = f C(theta), D(C(theta)) = f T(theta) and C^2 = T^2 + mu with mu = +1 for T = sinh
// and mu = -1 for T = cosh (cosh^2 - sinh^2 = 1: NIST Handbook 4.35.2 with u = v). Let
// R = alpha + beta T(theta) with constants alpha != 0 and beta = eps alpha, where eps^2 = -mu:
// eps in {i, -i} for T = sinh and eps in {1, -1} for T = cosh. Put w = R^(1/2) (principal) and
// v = C(theta)/w. Using ONLY w^2 = R, C^2 = T^2 + mu and eps^2 = -mu, so that every identity holds
// on EVERY branch:
//
//	(1 + eps T)(1 - eps T) = 1 - eps^2 T^2 = 1 + mu T^2 = mu (T^2 + mu) = mu C^2,
//	v^2 = C^2/R = mu (1 - eps T)/alpha,
//	hence T = (1 - mu alpha v^2)/eps and R = alpha (2 - mu alpha v^2);
//	D(v) = (D(C) w - C D(w))/w^2 = f [T R - (eps alpha/2) C^2] / w^3
//	     = f alpha [T + eps T^2 - (eps/2)(T^2 + mu)] / w^3
//	     = (f alpha eps/2) [T^2 + (2/eps) T - mu] / w^3
//	     = (f alpha eps/2) (T + 1/eps)^2 / w^3           (1/eps^2 = -mu)
//	     = (f alpha eps/2) (R/(alpha eps))^2 / w^3       (T + 1/eps = (eps T + 1)/eps = R/(alpha eps))
//	     = f R^2 / (2 alpha eps w^3) = f w / (2 alpha eps),
//
// so w = (2 alpha eps / f) D(v). Let the integrand be
//
//	F = K g(T(theta)) R^(N/2),   N = 2n + 1 odd (n possibly negative),
//
// with K free of x and g a rational function of T alone with constant coefficients. Principal powers
// satisfy z^(k/2) = (z^(1/2))^k for integer k, so R^(N/2) = w^N = R^n w exactly, and
//
//	F = (2 alpha eps / f) K g((1 - mu alpha v^2)/eps) (alpha (2 - mu alpha v^2))^n D(v).
//
// By the chain rule for a rational function of v with constant coefficients (Bronstein, Symbolic
// Integration I, section 3.2, Lemma 3.2.2, extended to quotients and to logarithms of them),
// integral F dx = H(v), where H is ANY antiderivative in X of the RATIONAL function
//
//	h(X) = (2 alpha eps / f) K g((1 - mu alpha X^2)/eps) (alpha (2 - mu alpha X^2))^n.
//
// The division by eps is exact: 1/eps = -eps for T = sinh (eps^2 = -1) and 1/eps = eps for T = cosh.
// Check against RUBI for g = 1, n = -1, T = sinh, eps = i, f = d, alpha = a: h = (2i/d)/(2 - a X^2),
// whose antiderivative (i sqrt(2)/(d sqrt(a))) atanh(X sqrt(a/2)) at X = cosh(theta)/sqrt(R) is
// RUBI's answer for 1/sqrt(a + i*a*sinh(c+d*x)) verbatim. The four cases (sinh with eps = +-i, cosh
// with eps = +-1) were also checked by finite differences at random complex points (relative error
// below 1e-8) before this file was written.
//
// WHICH eps ARE SQUARES. 1 + i sinh u = (cosh(u/2) + i sinh(u/2))^2, 1 + cosh u = 2 cosh(u/2)^2 and
// 1 - cosh u = -2 sinh(u/2)^2 are constants times squares, which is why these images are rational
// and the integrals elementary. 1 +- sinh u and 1 +- i cosh u are not of that shape (sqrt(1 + sinh u)
// is an elliptic integral, like sqrt(a + b sin) with b != +-a), and halfAngleRadicand declines them,
// exactly (radicalStringIsZero on beta -+ i*alpha for sinh, beta -+ alpha for cosh): a decline, never
// a verdict.
//
// HYPOTHESES, BRANCHES AND ACCEPTANCE are those of the circular route, whose code this file reuses:
// scanHalfAngleFamily with halfAngleHyperbolicFamily (one argument theta, one base; csch counts as
// sinh and sech as cosh), halfAngleSlope, halfAngleClassify, halfAngleRadicand with the imaginary
// unit for sinh, and halfAngleImageParts for T, R and the factor 2 alpha eps / f. Each logarithm,
// arctangent or inverse hyperbolic function of H(v) jumps by a locally constant amount across its
// branch cut (Corless-Jeffrey 1996), the substitution is a change of variable for an ANTIDERIVATIVE,
// and the answer ships only with an exact inner certificate (innerOutcomeEvidenceFor or the field
// certificates of the even-rational split) or as a both-sign numeric Match against the original
// integrand (verifyRenderedAnswerNumeric); otherwise the route declines. No sign of any parameter is
// assumed. The dispatch entry is the "hyperbolic-half-angle-radical-rational" row of the parametric
// substitution block in tryStructuredPreExactOutcome, right after the circular route; the acceptance
// review is in preexact_acceptance.go (soundPreExactTheorems).
func tryIntegrateHyperbolicHalfAngleRadicalRational(expr ast.Expr, variable string, exactProof *bool) (string, bool) {
	if out, ok := halfAngleRadicalRationalOnceFamily(expr, variable, exactProof, halfAngleHyperbolicFamily); ok {
		return out, true
	}
	return halfAngleRadicalRationalByLinearityFamily(expr, variable, exactProof, halfAngleHyperbolicFamily)
}
