package polynomial

// Symbolic powers of a quadratic with no linear partner of the right kind (RUBI 1.2.1, batch 21):
//
//	(a+b*x+c*x^2)^p,  (3+4*x+5*x^2)^p,  x^2*(a+b*x+c*x^2)^p    (complete the square, CASE S)
//	(d+e*x)^m/(a+c*x^2),  (d+e*x)^m/(a+c*x^2)^3                  (integer power of the quadratic, CASE I)
//
// CASE S. With y = 2*c*x + b (c != 0) and D = b^2 - 4*a*c, the polynomial identity
//
//	a + b*x + c*x^2 = (y^2 - D)/(4*c)
//
// holds for every x (expand: (4c^2x^2 + 4bcx + b^2 - b^2 + 4ac)/(4c)). So the base written in y has the SAME
// VALUE as the base written in x, and its principal power is the same number: no unit is involved. The
// substitution x = (y - b)/(2*c), dx = dy/(2*c) is affine, so d/dx G(y(x)) = 2*c*G'(y): if G' is the image
// P((y-b)/(2c)) * ((y^2-D)/(4c))^p / (2c), then G(2*c*x+b) is an antiderivative of P(x)*Q^p. The image is a
// polynomial in y times a binomial power (A + B*y^2)^p, which the binomial 2F1 builders integrate termwise
// (NIST Handbook 15.5.1: d/dy[y^(j+1)/(j+1) 2F1(-p, (j+1)/2; (j+3)/2; -B*y^2/A)] = y^j (1 + B*y^2/A)^p, with
// the locally constant ratio (A+B*y^2)^p/(1+B*y^2/A)^p kept as written; Corless-Jeffrey, The Unwinding
// Number, Thm 1 p.30). Only a non-rational p is taken: for a rational p the integrand is elementary (genus 0)
// and belongs to the elementary routes.
//
// CASE I. C*(d+e*x)^m*(a+b*x+c*x^2)^p with p a rational INTEGER and m symbolic is the linear-quadratic
// Appell F1 route of integrate_appell_linear_quadratic.go with its integer-p decline lifted: Lemma A there,
// d/dt[t^s/s F1(s; -p, -p; s+1; t/A1, t/A2)] = t^(s-1) (1-t/A1)^p (1-t/A2)^p (NIST Handbook 16.13.1
// termwise), holds for every p, and for a symbolic m the integrand is not rational.
//
// Both cases are a post-failure route at the end of the chain, outermost request only, and every answer is
// certified against the ORIGINAL integrand by branch-aware complex AD. A decline is "not handled".

import (
	"fmt"
	"math/big"
	"os"
	"sort"
	"strings"

	"ferratica/ast"
	"ferratica/parser"
)

const quadraticPowerReason = "Special-function antiderivative (NOT a proof that no elementary antiderivative exists) of a product with a symbolic power " +
	"of a quadratic Q = a+b*x+c*x^2. Either (S) the exact affine substitution y = 2*c*x+b, with Q = (y^2-D)/(4*c) identically (D = b^2-4*a*c, " +
	"so the power is unchanged), turns the integrand into a polynomial in y times a binomial power integrated termwise by NIST Handbook 15.5.1; " +
	"or (I) for an integer power of Q beside a symbolic power of d+e*x, the shift u = d+e*x and the root split of Q over K(sqrt(D)) give " +
	"Appell F1 by NIST Handbook 16.13.1 termwise. Locally constant ratios of principal powers are kept as written (Corless-Jeffrey, " +
	"The Unwinding Number, Thm 1 p.30). The answer was checked against the original integrand by branch-aware complex-AD differentiation."

// quadraticPowerFallbackOutcome is the post-failure route.
func quadraticPowerFallbackOutcome(expr, variable string, failed *IntegrationOutcome, opts *IntegrateOptions, user Tracer) (*IntegrationOutcome, bool) {
	if !b21Outermost(opts) {
		return nil, false
	}
	// A proved verdict stays the outcome (user decision 2026-11-25, Ferratica-d3ix8): after the core's
	// proof that no elementary antiderivative exists, this route's Appell F1 / 2F1 answer must not replace it
	// (1/((x-1)*sqrt(x^6+1)), TestPostFailureRewritesKeepVerdictsB01). The reasoning, and why only this route and the
	// quartic elliptic route, is at quarticEllipticRoute (integrate_quartic_elliptic_b20.go). Where the core decides
	// nothing it still answers (x^4/((x-1)*sqrt(2*x^6+6))).
	//
	// Exception (user decision 2026-12-13): a power of an x-dependent base with a PARAMETER in its exponent, e.g.
	// (d*x)^m/sqrt(a+b*x^n+c*x^(2*n)). The core's proof there treats x^m as a hyperexponential monomial, so it is a
	// statement about a generic exponent only, while this route's Appell F1 / 2F1 answer is certified against the
	// integrand for every exponent. The tower re-presentation route (integrate_radical_below_monomial.go,
	// Ferratica-aw8mu) began proving RUBI 1.2.3.2 rows 601-604 and 1.3.2 row 562, which had passed
	// with these answers; the answer is still labelled a special-function antiderivative, never a disproof.
	if !strings.Contains(expr, "^") {
		return nil, false
	}
	parsed, errs := parser.Parse(expr)
	if len(errs) > 0 || parsed == nil {
		return nil, false
	}
	if outcomeProvesNonElementary(failed) && !sfbpHasSymbolicExponent(parsed, variable) {
		return nil, false
	}
	var params []string
	if opts != nil && len(opts.Params) > 0 {
		params = append(params, opts.Params...)
	} else {
		params = extractSymbolicParams(parsed, variable)
	}
	if os.Getenv("BL_PREEXACT_DECISIONS") != "" {
		fmt.Fprintf(os.Stderr, "quadratic-power: reached for %q\n", expr)
	}
	if out, ok := quadraticPowerAccept(expr, variable, params, quadraticPowerRun(parsed, variable, params), failed, opts, user); ok {
		return out, true
	}
	// None certified: the integrand split into monomial terms of its polynomial cofactor, each term on its own.
	return quadraticPowerAccept(expr, variable, params, quadraticTermwiseRun(parsed, variable, params), failed, opts, user)
}

func quadraticTermwiseRun(parsed ast.Expr, variable string, params []string) (out []string) {
	defer func() {
		if r := recover(); r != nil {
			out = nil
		}
	}()
	return termwisePowerCandidates(parsed, variable, params)
}

// quadraticPowerAccept returns the first candidate that the certificate, the radical-relation check, the real-axis
// refuter and the Euler-alias recheck all accept.
func quadraticPowerAccept(expr, variable string, params, candidates []string, failed *IntegrationOutcome, opts *IntegrateOptions, user Tracer) (*IntegrationOutcome, bool) {
	debug := os.Getenv("BL_PREEXACT_DECISIONS") != ""
	for i, candidate := range candidates {
		if i >= maxSympowCandidatesChecked {
			break
		}
		ver := verifyHypergeometricAnswerByComplexAD(expr, candidate, variable)
		if !ver.Certifies() {
			if debug {
				fmt.Fprintf(os.Stderr, "quadratic-power not certified on %q: %s (%s)\n", expr, candidate, ver.Details)
			}
			continue
		}
		if _, bad := radicalRelationDefect(candidate, variable, params); bad {
			if debug {
				fmt.Fprintf(os.Stderr, "quadratic-power radical-relation defect on %q\n", expr)
			}
			continue
		}
		if b21RealAxisRefutes("quadratic-power", expr, candidate, variable, params) {
			continue
		}
		if opts != nil && !certifiesWithEulerRestored(expr, candidate, variable, opts.eulerAlias) {
			if debug {
				fmt.Fprintf(os.Stderr, "quadratic-power not certified with e restored on %q\n", expr)
			}
			continue
		}
		reason := quadraticPowerReason
		if failed != nil {
			reason += fmt.Sprintf(" Earlier routes returned status %q without an answer.", failed.Status)
		}
		return sfbpOutcome(expr, variable, opts, user, candidate, ver, "quadratic-power", "Symbolic Power of a Quadratic", reason), true
	}
	return nil, false
}

func quadraticPowerRun(parsed ast.Expr, variable string, params []string) (out []string) {
	defer func() {
		if r := recover(); r != nil {
			out = nil
		}
	}()
	out = quadraticPowerDirectCandidates(parsed, variable, params)
	out = append(out, powerPullbackCandidates(parsed, variable, params)...)
	out = append(out, symbolicPowerPullbackCandidates(parsed, variable, params)...)
	out = append(out, eulerPowerCandidates(parsed, variable, params)...)
	out = append(out, radicalRationalizeCandidates(parsed, variable, params)...)
	return out
}

// maxTermwiseTerms bounds the additive terms integrated one by one (a cost guard, CLAUDE.md section 7).
const maxTermwiseTerms = 8

// termwisePowerCandidates splits a polynomial cofactor in x into monomial terms (an exact identity) and integrates
// each term by every case above, the pullbacks included: (d+e*x)/(a+b*x^n+c*x^(2*n)) is d*R(x^n) + e*x*R(x^n), each
// a pullback w = x^n of its own. Each term's answer is certified against the term before it is used.
func termwisePowerCandidates(parsed ast.Expr, variable string, params []string) []string {
	normal := sfbpNormalForm(cloneExprAST(parsed), variable)
	factors := spFlatten(normal, false, nil)
	eng := &sfbpEngine{variable: variable, params: params, inner: sfbpMaxInner, memo: map[string]ast.Expr{}}
	terms, ok := expandPolynomialCofactorTerms(factors, variable, eng)
	if !ok || len(terms) < 2 || len(terms) > maxTermwiseTerms {
		return nil
	}
	var parts []string
	for _, term := range terms {
		text := sfbpKey(term)
		found := ""
		cands := quadraticPowerDirectCandidates(term, variable, params)
		cands = append(cands, powerPullbackCandidates(term, variable, params)...)
		cands = append(cands, symbolicPowerPullbackCandidates(term, variable, params)...)
		for i, cand := range cands {
			if i >= maxSympowCandidatesChecked {
				break
			}
			if verifyHypergeometricAnswerByComplexAD(text, cand, variable).Certifies() {
				found = cand
				break
			}
		}
		if found == "" {
			return nil
		}
		parts = append(parts, "("+found+")")
	}
	return []string{strings.Join(parts, "+")}
}

// quadraticPowerDirectCandidates runs the cases on the integrand as it stands, then on its shared-factor
// regrouping (integrate_power_product_shared_factor.go), whose image is integrated by the core cases only.
func quadraticPowerDirectCandidates(parsed ast.Expr, variable string, params []string) []string {
	out := quadraticPowerCoreCandidates(parsed, variable, params)
	return append(out, sharedFactorCandidates(parsed, variable, params)...)
}

// quadraticPowerCoreCandidates runs CASES I, S, G and B on the integrand as it stands.
func quadraticPowerCoreCandidates(parsed ast.Expr, variable string, params []string) []string {
	// The Gauss split (sums of 2F1, which the evaluator continues along the ray from 0) before the Appell F1 form
	// of CASE I, whose series evaluator covers fewer sample points; both are exact, the certificate decides.
	out := quadraticGaussSplitCandidates(parsed, variable, params)
	if text, ok := appellF1LinearQuadraticIntegerPowerCandidate(parsed, variable); ok {
		out = append(out, text)
	}
	out = append(out, quadraticCompleteSquareCandidates(parsed, variable, params)...)
	out = append(out, binomialRationalCofactorCandidates(parsed, variable, params)...)
	out = append(out, quadraticPoleCarrierCandidates(parsed, variable, params)...)
	out = append(out, binomialCarrierPartialFractionCandidates(parsed, variable, params)...)
	return out
}

// powerPullbackCandidates is the exact pullback t = x^N (N >= 2) of an integrand x^K * prod P_i(x^N)^(e_i), K an
// integer with K+1 = s*N: d/dx G(x^N) = N*x^(N-1)*G'(x^N), so G with G'(t) = t^(s-1)*prod P_i(t)^(e_i)/N gives
// G(x^N) as an antiderivative. Each P_i(t) is the same polynomial read in t, so P_i(x^N) has the value of the
// base as written and its power is unchanged (no unit). The image is integrated by the direct cases.
func powerPullbackCandidates(parsed ast.Expr, variable string, params []string) []string {
	normal := sfbpNormalForm(cloneExprAST(parsed), variable)
	factors := spFlatten(normal, false, nil)
	eng := &sfbpEngine{variable: variable, params: params, inner: sfbpMaxInner, memo: map[string]ast.Expr{}}
	N, K := 0, int64(0)
	type polyRead struct {
		i      int
		coeffs []ast.Expr
	}
	var polys []polyRead
	var constants []ast.Expr
	for i, f := range factors {
		if !containsVariable(f.base, variable) {
			if f.exp != nil {
				constants = append(constants, ast.NewPower(cloneExprAST(f.base), cloneExprAST(f.exp)))
			} else {
				constants = append(constants, cloneExprAST(f.base))
			}
			continue
		}
		if containsVariable(f.exponent(), variable) {
			return nil
		}
		if sfbpKey(f.base) == variable {
			k, ok := sfbpSmallInteger(f.exponent())
			if !ok {
				return nil
			}
			K += k
			continue
		}
		coeffs, deg, ok := sharedFactorCoefficients(f.base, variable, eng)
		if !ok || deg < 1 || polyIsMonomial(coeffs) {
			return nil
		}
		N = intGCD(N, polyIndexGCD(coeffs))
		polys = append(polys, polyRead{i: i, coeffs: coeffs})
	}
	if N < 2 || len(polys) == 0 || (K+1)%int64(N) != 0 {
		return nil
	}
	s := (K + 1) / int64(N)
	t := freshVariableName("t", ast.NewMul(cloneExprAST(normal), ast.NewVar(variable)))
	parts := append([]ast.Expr{ast.NewDiv(sfbpOne(), ast.NewInteger(big.NewInt(int64(N))))}, constants...)
	if s != 1 {
		parts = append(parts, ast.NewPower(ast.NewVar(t), ast.NewInteger(big.NewInt(s-1))))
	}
	for _, pr := range polys {
		var poly ast.Expr
		for j := 0; j*N < len(pr.coeffs); j++ {
			c := pr.coeffs[j*N]
			if sfbpIsZero(c) {
				continue
			}
			term := cloneExprAST(c)
			switch {
			case j == 1:
				term = ast.NewMul(term, ast.NewVar(t))
			case j > 1:
				term = ast.NewMul(term, ast.NewPower(ast.NewVar(t), ast.NewInteger(big.NewInt(int64(j)))))
			}
			if poly == nil {
				poly = term
			} else {
				poly = ast.NewAdd(poly, term)
			}
		}
		f := factors[pr.i]
		if f.exp != nil {
			parts = append(parts, ast.NewPower(poly, cloneExprAST(f.exp)))
		} else {
			parts = append(parts, poly)
		}
	}
	image := buildMulFromFactors(parts)
	var out []string
	xN := ast.NewPower(ast.NewVar(variable), ast.NewInteger(big.NewInt(int64(N))))
	for _, text := range quadraticPowerDirectCandidates(image, t, params) {
		G, ok := sfbpParse(text)
		if !ok {
			continue
		}
		out = append(out, formatExpr(substituteSymbolAST(G, t, cloneExprAST(xN))))
	}
	return out
}

// appellF1LinearQuadraticIntegerPowerCandidate is CASE I (not yet certified: the caller certifies).
func appellF1LinearQuadraticIntegerPowerCandidate(expr ast.Expr, variable string) (string, bool) {
	in, ok := matchLinearQuadraticIntegrandWith(expr, variable, true)
	if !ok || !in.p.isRationalInteger() || !in.nondegenerate(expr, variable) {
		return "", false
	}
	out, _, ok := in.answer(variable)
	if !ok {
		return "", false
	}
	return formatExpr(out), true
}

// quadraticCompleteSquareCandidates is CASE S.
func quadraticCompleteSquareCandidates(parsed ast.Expr, variable string, params []string) []string {
	normal := sfbpNormalForm(cloneExprAST(parsed), variable)
	factors := spFlatten(normal, false, nil)
	eng := &sfbpEngine{variable: variable, params: params, inner: sfbpMaxInner, memo: map[string]ast.Expr{}}
	qi := -1
	var coeffs []ast.Expr
	for i, f := range factors {
		if !containsVariable(f.base, variable) {
			continue
		}
		if spIsIntegerExponent(f.exp) {
			if k, _ := sfbpSmallInteger(f.exponent()); k < 0 {
				return nil // a pole: not a polynomial cofactor
			}
			if _, _, okP := sharedFactorCoefficients(f.base, variable, eng); !okP {
				return nil
			}
			continue
		}
		if qi >= 0 || containsVariable(f.exp, variable) {
			return nil
		}
		c, deg, okQ := sharedFactorCoefficients(f.base, variable, eng)
		if !okQ || deg != 2 || sfbpIsZero(c[1]) {
			return nil
		}
		qi, coeffs = i, c
	}
	if qi < 0 {
		return nil
	}
	a, b, c := coeffs[0], coeffs[1], coeffs[2]
	y := freshVariableName("y", ast.NewMul(cloneExprAST(normal), ast.NewVar(variable)))
	twoC := eng.tidy(ast.NewMul(ast.NewInteger(big.NewInt(2)), cloneExprAST(c)))
	xOfY := eng.tidy(ast.NewDiv(ast.NewSub(ast.NewVar(y), cloneExprAST(b)), cloneExprAST(twoC)))
	disc := eng.tidy(ast.NewSub(ast.NewPower(cloneExprAST(b), ast.NewInteger(big.NewInt(2))),
		ast.NewMul(ast.NewMul(ast.NewInteger(big.NewInt(4)), cloneExprAST(a)), cloneExprAST(c))))
	if sfbpIsZero(disc) {
		return nil
	}
	fourC := eng.tidy(ast.NewMul(ast.NewInteger(big.NewInt(4)), cloneExprAST(c)))
	// The binomial's coefficients A = -D/(4c), B = 1/(4c) are carried as fresh symbols and substituted back
	// afterwards: the binomial 2F1 builder leaves rational coefficients to other routes, and a symbol is a
	// faithful stand-in for a constant (the builder's formula is an identity in A and B).
	symA := freshVariableName("Aq", ast.NewMul(cloneExprAST(normal), ast.NewVar(y)))
	symB := freshVariableName("Bq", ast.NewMul(cloneExprAST(normal), ast.NewMul(ast.NewVar(y), ast.NewVar(symA))))
	valA := eng.tidy(ast.NewDiv(&ast.UnaryExpr{Op: ast.UnaryMinus, Expr: cloneExprAST(disc)}, cloneExprAST(fourC)))
	valB := eng.tidy(ast.NewDiv(sfbpOne(), cloneExprAST(fourC)))
	baseY := ast.NewAdd(ast.NewVar(symA), ast.NewMul(ast.NewVar(symB), ast.NewPower(ast.NewVar(y), ast.NewInteger(big.NewInt(2)))))
	image := ast.Expr(ast.NewDiv(ast.NewPower(baseY, cloneExprAST(factors[qi].exp)), cloneExprAST(twoC)))
	for i, f := range factors {
		if i == qi {
			continue
		}
		term := cloneExprAST(f.base)
		if containsVariable(term, variable) {
			term = eng.tidy(substituteSymbolAST(term, variable, cloneExprAST(xOfY)))
		}
		if f.exp != nil {
			term = ast.NewPower(term, cloneExprAST(f.exp))
		}
		image = ast.NewMul(image, term)
	}
	var ans string
	var ok bool
	if isRationalLiteralExpr(factors[qi].exp) {
		// A rational p: Chebyshev decides each term y^j*(A+B*y^2)^p, and the binomial 2F1 builder declines the
		// elementary ones (p, (j+1)/2 or (j+1)/2+p an integer), which belong to the elementary routes.
		ans, ok = rationalBinomialPowerSpecial(image, y)
	} else {
		ans, ok = sfbpSymbolicBinomialSpecial(image, y)
	}
	if !ok {
		return nil
	}
	G, okP := sfbpParse(ans)
	if !okP {
		return nil
	}
	G = substituteSymbolAST(substituteSymbolAST(G, symA, valA), symB, valB)
	yOfX := ast.NewAdd(ast.NewMul(cloneExprAST(twoC), ast.NewVar(variable)), cloneExprAST(b))
	return []string{formatExpr(substituteSymbolAST(G, y, yOfX))}
}

// CASE G. C * L^n * R(x): one linear base L = alpha + beta*x (alpha may be 0, a monomial c*x) with a symbolic
// exponent n, and R a product of integer powers of polynomials of degree <= 2. Each quadratic factor
// Q = q2*x^2 + q1*x + q0 with D = q1^2 - 4*q0*q2 is written
//
//	Q = q2*(x - rho_+)*(x - rho_-),  rho_(+-) = (-q1 +- r)/(2*q2),  r^2 = D,
//
// (Q = q2*(x + q1/(2*q2))^2 when D = 0). For an INTEGER power Q^k this is exact once r^2 = D, with no branch.
// r is carried as a fresh symbol: the shift u = L (x = (u - alpha)/beta, dx = du/beta, exact) and the Gauss
// partial-fraction engine (integrate_gauss_rational_symbolic_power.go, DLMF 15.2.1 termwise) treat it as an
// independent constant, so their output G satisfies dG/du = image(u, r) IDENTICALLY in r. Substituting
// r = sqrt(D) (either root: the formula holds for both) makes image(u, sqrt(D)) the integrand, so
// G(L(x), sqrt(D))/beta is an antiderivative. The caller certifies it against the original integrand.
func quadraticGaussSplitCandidates(parsed ast.Expr, variable string, params []string) []string {
	normal := sfbpNormalForm(cloneExprAST(parsed), variable)
	factors := spFlatten(normal, false, nil)
	eng := &sfbpEngine{variable: variable, params: params, inner: sfbpMaxInner, memo: map[string]ast.Expr{}}
	si := -1
	for i, f := range factors {
		if !containsVariable(f.base, variable) || spIsIntegerExponent(f.exp) {
			continue
		}
		if si >= 0 || isRationalLiteralExpr(f.exp) || containsVariable(f.exp, variable) {
			return nil
		}
		si = i
	}
	if si < 0 {
		return nil
	}
	alpha, beta, ok := spLinearParts(factors[si].base, variable, eng)
	if !ok {
		return nil
	}
	monomial := sfbpIsZero(alpha)
	coord := variable
	if !monomial {
		coord = freshVariableName("u", ast.NewMul(cloneExprAST(normal), ast.NewVar(variable)))
	}
	// Read every other x-dependent base as a polynomial; in the monomial case (X^m, alpha = 0) the bases may be
	// polynomials in x^N for one common N (the Gauss engine's binomials a_i + b_i*x^N), and pure monomials
	// c*x^k pass through unchanged (they join X^m).
	type readBase struct {
		coeffs []ast.Expr
		deg    int
	}
	reads := map[int]readBase{}
	numer := map[int]bool{} // positive powers of polynomials that do not split here: expanded below
	power := 0
	for i, f := range factors {
		if i == si || !containsVariable(f.base, variable) {
			continue
		}
		k, okK := sfbpSmallInteger(f.exponent())
		if !okK {
			return nil
		}
		coeffs, deg, okC := sharedFactorCoefficients(f.base, variable, eng)
		if !okC || deg < 1 {
			return nil
		}
		if monomial && polyIsMonomial(coeffs) {
			continue
		}
		// In the monomial case every positive power of a polynomial is expanded (its x^j terms join X^m), so a
		// numerator such as A+B*x+C*x^2 does not fix the poles' power N at 1.
		if own := polyIndexGCD(coeffs); k > 0 && (monomial || deg/own > 2 && !(deg/own <= 4 && polyIsBinomialTop(reducedCoefficients(coeffs, own)))) {
			numer[i] = true
			continue
		}
		reads[i] = readBase{coeffs: coeffs, deg: deg}
		g := polyIndexGCD(coeffs)
		if !monomial {
			g = 1
		}
		power = intGCD(power, g)
	}
	if power == 0 {
		power = 1
	}
	// toCoord maps A + B*x^power to the image coordinate: (A - B*alpha/beta) + (B/beta)*u for the shift,
	// A + B*x^power for the monomial case.
	toCoord := func(A, B ast.Expr) ast.Expr {
		if monomial {
			xp := ast.Expr(ast.NewVar(variable))
			if power > 1 {
				xp = ast.NewPower(xp, ast.NewInteger(big.NewInt(int64(power))))
			}
			return ast.NewAdd(cloneExprAST(A), ast.NewMul(cloneExprAST(B), xp))
		}
		shift := eng.tidy(ast.NewSub(cloneExprAST(A), ast.NewDiv(ast.NewMul(cloneExprAST(B), cloneExprAST(alpha)), cloneExprAST(beta))))
		slope := eng.tidy(ast.NewDiv(cloneExprAST(B), cloneExprAST(beta)))
		return ast.NewAdd(shift, ast.NewMul(slope, ast.NewVar(coord)))
	}
	var image ast.Expr
	if monomial {
		image = ast.NewPower(cloneExprAST(factors[si].base), cloneExprAST(factors[si].exp))
	} else {
		image = sfbpOne() // u^(n + uExtra) is multiplied in after the loop
	}
	mul := func(t ast.Expr) { image = ast.NewMul(image, t) }
	// A linear factor proportional to u itself (zero shift) joins u's exponent: (slope*u)^k = slope^k*u^k exactly
	// for an integer k; the Gauss engine needs every other base to have a nonzero constant term.
	uExtra := int64(0)
	linearInto := func(A, B ast.Expr, k int64) {
		if !monomial {
			shift := eng.tidy(ast.NewSub(cloneExprAST(A), ast.NewDiv(ast.NewMul(cloneExprAST(B), cloneExprAST(alpha)), cloneExprAST(beta))))
			if sfbpIsZero(shift) {
				slope := eng.tidy(ast.NewDiv(cloneExprAST(B), cloneExprAST(beta)))
				mul(ast.NewPower(slope, ast.NewInteger(big.NewInt(k))))
				uExtra += k
				return
			}
		}
		mul(ast.NewPower(toCoord(A, B), ast.NewInteger(big.NewInt(k))))
	}
	roots := map[string]ast.Expr{}      // symbol -> D (the symbol stands for sqrt(D))
	rootValues := map[string]ast.Expr{} // symbol -> its value
	for i, f := range factors {
		if i == si {
			continue
		}
		if numer[i] {
			continue
		}
		rb, isRead := reads[i]
		if !isRead {
			if f.exp != nil {
				mul(ast.NewPower(cloneExprAST(f.base), cloneExprAST(f.exp)))
			} else {
				mul(cloneExprAST(f.base))
			}
			continue
		}
		k, _ := sfbpSmallInteger(f.exponent())
		red := make([]ast.Expr, rb.deg/power+1)
		for j := range red {
			red[j] = rb.coeffs[j*power]
		}
		deg := len(red) - 1
		kExp := ast.NewInteger(big.NewInt(k))
		if deg == 3 || deg == 4 {
			// A binomial q0 + qd*t^d (d = 3, 4): qd * prod_j (t - R*zeta^j), R a stand-in for the principal
			// (-q0/qd)^(1/d) and zeta = exp(2*pi*i/d) written exactly ((-1+sqrt(-3))/2, or sqrt(-1)). The product
			// equals t^d - R^d = t^d + q0/qd once R takes its value; formally the Gauss engine treats R and the
			// coefficients as independent atoms, so its identity holds for every value (as for r = sqrt(D) above).
			if !polyIsBinomialTop(red) {
				return nil
			}
			R := freshVariableName("Rq", ast.NewMul(cloneExprAST(image), ast.NewMul(cloneExprAST(normal), ast.NewVar(coord))))
			for name := range roots {
				if name == R {
					R = freshVariableName(R, ast.NewVar(R))
				}
			}
			ratio := eng.tidy(ast.NewDiv(&ast.UnaryExpr{Op: ast.UnaryMinus, Expr: cloneExprAST(red[0])}, cloneExprAST(red[deg])))
			rootValues[R] = ast.NewPower(ratio, ast.NewNumberLiteral(big.NewRat(1, int64(deg))))
			mul(ast.NewPower(cloneExprAST(red[deg]), cloneExprAST(kExp)))
			for _, z := range rootsOfUnityExact(deg) {
				// t - R*zeta = (-R*zeta) + 1*t
				shift := ast.NewMul(&ast.UnaryExpr{Op: ast.UnaryMinus, Expr: ast.NewVar(R)}, z)
				mul(ast.NewPower(toCoord(shift, sfbpOne()), cloneExprAST(kExp)))
			}
			continue
		}
		if deg < 1 || deg > 2 {
			return nil
		}
		if deg == 1 {
			linearInto(red[0], red[1], k)
			continue
		}
		q0, q1, q2 := red[0], red[1], red[2]
		mul(ast.NewPower(cloneExprAST(q2), cloneExprAST(kExp)))
		disc := eng.tidy(ast.NewSub(ast.NewPower(cloneExprAST(q1), ast.NewInteger(big.NewInt(2))),
			ast.NewMul(ast.NewMul(ast.NewInteger(big.NewInt(4)), cloneExprAST(q0)), cloneExprAST(q2))))
		twoQ2 := eng.tidy(ast.NewMul(ast.NewInteger(big.NewInt(2)), cloneExprAST(q2)))
		if sfbpIsZero(disc) {
			shift := eng.tidy(ast.NewDiv(cloneExprAST(q1), cloneExprAST(twoQ2)))
			linearInto(shift, sfbpOne(), 2*k)
			continue
		}
		r := freshVariableName("rq", ast.NewMul(cloneExprAST(image), ast.NewMul(cloneExprAST(normal), ast.NewVar(coord))))
		for name := range roots {
			if name == r {
				r = freshVariableName(r, ast.NewVar(r))
			}
		}
		roots[r] = disc
		for _, sign := range []int64{1, -1} {
			// t - rho = t + (q1 - sign*r)/(2*q2), t = x^power (or u)
			c0 := eng.tidy(ast.NewDiv(ast.NewSub(cloneExprAST(q1), ast.NewMul(ast.NewInteger(big.NewInt(sign)), ast.NewVar(r))), cloneExprAST(twoQ2)))
			mul(ast.NewPower(toCoord(c0, sfbpOne()), cloneExprAST(kExp)))
		}
	}
	if !monomial {
		uExp := eng.tidy(ast.NewAdd(cloneExprAST(factors[si].exp), ast.NewInteger(big.NewInt(uExtra))))
		image = ast.NewMul(ast.NewPower(ast.NewVar(coord), uExp), image)
	}
	G, okG := gaussWithNumerator(image, coord, factors, numer, monomial, alpha, beta, variable, eng)
	if !okG {
		return nil
	}
	if !monomial {
		G = ast.NewDiv(substituteSymbolAST(G, coord, cloneExprAST(factors[si].base)), cloneExprAST(beta))
	}
	for name, disc := range roots {
		G = substituteSymbolAST(G, name, ast.NewCall("sqrt", cloneExprAST(disc)))
	}
	for name, value := range rootValues {
		G = substituteSymbolAST(G, name, cloneExprAST(value))
	}
	return []string{formatExpr(G)}
}

// rationalBinomialPowerSpecial integrates C*P(y)*(A+B*y^2)^p, p rational, term by term by the one-binomial 2F1
// builder (certified there per term), or declines.
func rationalBinomialPowerSpecial(image ast.Expr, y string) (string, bool) {
	terms := sfbpDistribute(image)
	if len(terms) == 0 || len(terms) > sfbpMaxTerms {
		terms = []ast.Expr{image}
	}
	var parts []string
	for _, term := range terms {
		e := icbpFlattenIntegerPowers(itsDistributePowers(term))
		e = sfbpMergeVariablePowers(e, y)
		ans, _, ok := symbolicBinomial2F1Candidate(e, y)
		if !ok || strings.TrimSpace(ans) == "" {
			return "", false
		}
		parts = append(parts, "("+ans+")")
	}
	if len(parts) == 0 {
		return "", false
	}
	return strings.Join(parts, "+"), true
}

// polyIsMonomial reports a polynomial with exactly one nonzero coefficient.
func polyIsMonomial(coeffs []ast.Expr) bool {
	n := 0
	for _, c := range coeffs {
		if !sfbpIsZero(c) {
			n++
		}
	}
	return n == 1
}

// polyIndexGCD is the gcd of the positive indices of the nonzero coefficients (0 for a constant).
func polyIndexGCD(coeffs []ast.Expr) int {
	g := 0
	for k := 1; k < len(coeffs); k++ {
		if !sfbpIsZero(coeffs[k]) {
			g = intGCD(g, k)
		}
	}
	return g
}

// polyIsBinomialTop reports c0 + cd*t^d with every middle coefficient zero and c0, cd nonzero.
func polyIsBinomialTop(c []ast.Expr) bool {
	d := len(c) - 1
	if d < 1 || sfbpIsZero(c[0]) || sfbpIsZero(c[d]) {
		return false
	}
	for k := 1; k < d; k++ {
		if !sfbpIsZero(c[k]) {
			return false
		}
	}
	return true
}

// rootsOfUnityExact lists exp(2*pi*i*j/d), j = 0..d-1, exactly, for d = 3 and 4.
func rootsOfUnityExact(d int) []ast.Expr {
	half := func(sign int64) ast.Expr {
		// (-1 + sign*sqrt(-3))/2
		return ast.NewDiv(ast.NewAdd(ast.NewInteger(big.NewInt(-1)), ast.NewMul(ast.NewInteger(big.NewInt(sign)), ast.NewCall("sqrt", ast.NewInteger(big.NewInt(-3))))), ast.NewInteger(big.NewInt(2)))
	}
	switch d {
	case 3:
		return []ast.Expr{sfbpOne(), half(1), half(-1)}
	case 4:
		i := func() ast.Expr { return ast.NewCall("sqrt", ast.NewInteger(big.NewInt(-1))) }
		return []ast.Expr{sfbpOne(), i(), ast.NewInteger(big.NewInt(-1)), &ast.UnaryExpr{Op: ast.UnaryMinus, Expr: i()}}
	}
	return nil
}

// b21RealAxisRefutes runs the real-axis gate of inverse_hyperbolic_realaxis_gate.go as a REFUTER only: it declines
// an answer when the derivative disagrees with the integrand at a real point but agrees just off the axis (a
// branch error the complex-point certificate cannot see). Samples the evaluator cannot reach, or too many
// parameters, are not a refutation: the complex-AD certificate already accepted the answer.
func b21RealAxisRefutes(route, expr, answer, variable string, params []string) bool {
	accepted, why := ihRealAxisAccept(expr, answer, variable, params)
	refuted := !accepted && strings.HasPrefix(why, "derivative disagrees on the real axis")
	if refuted && os.Getenv("BL_PREEXACT_DECISIONS") != "" {
		fmt.Fprintf(os.Stderr, "%s refuted on the real axis for %q: %s\n", route, expr, why)
	}
	return refuted
}

// reducedCoefficients reads coefficients at multiples of n: the polynomial in t = x^n.
func reducedCoefficients(coeffs []ast.Expr, n int) []ast.Expr {
	if n <= 1 {
		return coeffs
	}
	red := make([]ast.Expr, (len(coeffs)-1)/n+1)
	for j := range red {
		red[j] = coeffs[j*n]
	}
	return red
}

// gaussWithNumerator integrates image * N, N the product of the factors marked numer (positive powers of
// polynomials), by expanding N in the image coordinate (x itself, or u with x = (u-alpha)/beta, an exact
// polynomial identity) and running the Gauss engine on each monomial term; the sum is returned.
func gaussWithNumerator(image ast.Expr, coord string, factors []spFactor, numer map[int]bool, monomial bool, alpha, beta ast.Expr, variable string, eng *sfbpEngine) (ast.Expr, bool) {
	if len(numer) == 0 {
		ans, ok := gauss2F1RationalSymbolicPowerCandidate(image, coord)
		if !ok {
			return nil, false
		}
		return sfbpParse(ans)
	}
	var poly ast.Expr
	for i := range factors {
		if !numer[i] {
			continue
		}
		term := ast.NewPower(cloneExprAST(factors[i].base), cloneExprAST(factors[i].exponent()))
		if poly == nil {
			poly = term
		} else {
			poly = ast.NewMul(poly, term)
		}
	}
	if !monomial {
		poly = substituteSymbolAST(poly, variable, ast.NewDiv(ast.NewSub(ast.NewVar(coord), cloneExprAST(alpha)), cloneExprAST(beta)))
	}
	coeffs, ok := sfbpCollect(eng.tidy(poly), sfbpKey(ast.NewVar(coord)))
	if !ok {
		return nil, false
	}
	var degrees []int
	for k := range coeffs {
		if k < 0 || k > maxCofactorExpansionDegree {
			return nil, false
		}
		degrees = append(degrees, k)
	}
	sort.Ints(degrees)
	var sum ast.Expr
	for _, k := range degrees {
		c := eng.tidy(coeffs[k])
		if sfbpIsZero(c) {
			continue
		}
		term := ast.Expr(ast.NewMul(cloneExprAST(image), c))
		if k > 0 {
			term = ast.NewMul(term, ast.NewPower(ast.NewVar(coord), ast.NewInteger(big.NewInt(int64(k)))))
		}
		ans, okG := gauss2F1RationalSymbolicPowerCandidate(term, coord)
		if !okG {
			return nil, false
		}
		G, okP := sfbpParse(ans)
		if !okP {
			return nil, false
		}
		if sum == nil {
			sum = G
		} else {
			sum = ast.NewAdd(sum, G)
		}
	}
	return sum, sum != nil
}
