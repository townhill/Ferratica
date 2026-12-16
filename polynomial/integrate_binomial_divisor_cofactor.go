package polynomial

// A radical of a binomial over a denominator that divides a binomial in the same power of x
// (Ferratica-b20d6; RUBI Welz lines 102, 103, 108).
//
//	(1-x^3)^(2/3)/(1+x+x^2)^2,   (1-x)/((1+x+x^2)*(1-x^3)^(1/3)),   (1-x^3)^(2/3)/(1-x+x^2)^2.
//
// THE CLASS. f = (N(x)/D(x)) * P(x)^r with P = a + b*x^n a binomial (n >= 2), r a non-integer rational,
// N, D polynomials over K = Q(params), and the squarefree part D0 of D dividing a binomial x^n - rho:
//
//	x^n mod D0 = rho,   rho in K          (exact polynomial remainder)
//
// (1+x+x^2 | x^3-1, 1-x+x^2 | x^3+1). Let k be least with D | (x^n - rho)^k and Q = (x^n - rho)^k / D, a
// polynomial. Then, as an identity of rational functions (numerator and denominator multiplied by Q),
//
//	f = N*Q * P^r * (x^n - rho)^(-k) = sum_m c_m * x^m * (a + b*x^n)^r * (x^n - rho)^(-k),
//
// and when x^n - rho is proportional to P (rho = -a/b) the two powers merge exactly, P^r * (P/b)^(-k)
// = b^k * P^(r-k), because k is an INTEGER (z^r * z^(-k) = z^(r-k) for integer k on every branch).
// Every term is a monomial times one or two binomials in x^n: Chebyshev's elementary cases, the Gauss
// 2F1 primitive (NIST Handbook 15.6.1 / 15.2.1 differentiated termwise) or the Appell F1 primitive
// (NIST Handbook 16.13.1, 16.15.1), each answered by the routes that own those classes. By linearity
// int f = sum_m c_m int (term_m); the SUM is certified against the original integrand by complex AD.
//
// WHAT IS NOT DONE. A denominator whose squarefree part divides a polynomial G(x^n) of degree >= 2 in
// x^n (partial fractions in x^n over the roots of G) and a radicand that is not a binomial decline. A
// decline is "not handled", never a verdict. A POST-FAILURE fallback, outermost request only.

import (
	"fmt"
	"math/big"
	"strings"

	"ferratica/ast"
	"ferratica/parser"
)

// bdcMaxTerms bounds the monomials of N*Q (each is one nested request).
const bdcMaxTerms = 12

// bdcMaxDegree bounds the degree of the binomial and of the denominator.
const bdcMaxDegree = 24

// bdcShape is the parsed integrand.
type bdcShape struct {
	radicand ast.Expr       // P as written
	poly     *PolyOverField // P
	n        int            // degree of P
	exp      *big.Rat       // r (signed: a denominator radical is negative)
	num, den *PolyOverField // N, D
}

// bdcIsBinomial reports p = a + b*x^n with n >= 2 and a, b nonzero.
func bdcIsBinomial(p *PolyOverField) bool {
	if p == nil || p.Degree() < 2 || p.Degree() > bdcMaxDegree || p.Const == nil || p.Const.IsZero() {
		return false
	}
	return p.Head != nil && p.Head.Next == nil
}

// bdcPolyFromText builds a polynomial in the variable from text.
func bdcPolyFromText(text, variable string) (*PolyOverField, bool) {
	e, err := parseStandaloneExpr(text)
	if err != nil || e == nil {
		return nil, false
	}
	p, err := BuildPolyOverField(e, variable)
	if err != nil || p == nil {
		return nil, false
	}
	return normalizePolyOverFieldInput(p), true
}

// bdcReadShape splits the integrand into one binomial radical and a rational cofactor N/D.
func bdcReadShape(parsed ast.Expr, variable string, params []string) (*bdcShape, bool) {
	nums, dens, sign := collectMulFactors(cloneExprAST(parsed))
	shape := &bdcShape{}
	var restNum, restDen []ast.Expr
	take := func(f ast.Expr, inDen bool) bool {
		base, exp, ok := splitRadicalFactor(f)
		if !ok || !containsVariable(base, variable) {
			if inDen {
				restDen = append(restDen, f)
			} else {
				restNum = append(restNum, f)
			}
			return true
		}
		if shape.radicand != nil {
			return false // two radicals: not this class
		}
		p, err := BuildPolyOverField(cloneExprAST(base), variable)
		if err != nil || p == nil {
			return false
		}
		p = normalizePolyOverFieldInput(p)
		if !bdcIsBinomial(p) {
			return false
		}
		shape.radicand, shape.poly, shape.n = cloneExprAST(base), p, p.Degree()
		shape.exp = new(big.Rat).Set(exp)
		if inDen {
			shape.exp.Neg(shape.exp)
		}
		return true
	}
	for _, f := range nums {
		if !take(f, false) {
			return nil, false
		}
	}
	for _, f := range dens {
		if !take(f, true) {
			return nil, false
		}
	}
	if shape.radicand == nil || len(restDen) == 0 {
		return nil, false
	}
	if sign < 0 {
		restNum = append(restNum, ast.NewNumberLiteral(big.NewRat(-1, 1)))
	}
	cofactor := crsrAssembleQuotient(restNum, restDen)
	b := NewFieldBuilderWithParams(variable, params)
	f, err := b.BuildNormalized(cofactor)
	if err != nil || f == nil || f.IsZero() || b.Field == nil || len(b.Field.Extensions) > 0 {
		return nil, false
	}
	f = f.Simplify()
	var ok1, ok2 bool
	shape.num, ok1 = bdcPolyFromText(b.FormatWithSubstitution(f.Num.String()), variable)
	shape.den, ok2 = bdcPolyFromText(b.FormatWithSubstitution(f.Den.String()), variable)
	if !ok1 || !ok2 || shape.den.Degree() < 2 || shape.den.Degree() > bdcMaxDegree || shape.num.Degree() > bdcMaxDegree {
		return nil, false
	}
	return shape, true
}

// bdcBinomialDivisor returns rho and the least k with D | (x^n - rho)^k, and Q = (x^n - rho)^k / D.
func bdcBinomialDivisor(den *PolyOverField, n int, variable string) (rho string, k int, quo *PolyOverField, ok bool) {
	dd, err := den.Differentiate()
	if err != nil || dd == nil {
		return "", 0, nil, false
	}
	g, err := PolyGCD(den, dd)
	if err != nil || g == nil {
		return "", 0, nil, false
	}
	d0, rem, err := PolyDivide(den, g)
	if err != nil || d0 == nil || rem == nil || !rem.IsZero() || d0.Degree() < 2 {
		return "", 0, nil, false // a linear squarefree part divides x^n - rho for every n: the affine routes' class
	}
	xn := NewPolyOverFieldMonomial(variable, NewRationalOne(), n)
	_, r, err := PolyDivide(xn, d0)
	if err != nil || r == nil || r.Degree() > 0 || r.IsZero() {
		return "", 0, nil, false
	}
	rho = r.Const.String()
	binom := xn.Sub(NewPolyOverFieldConst(r.Const))
	power := NewPolyOverFieldConst(NewRationalOne())
	for k = 1; k <= den.Degree(); k++ {
		power = power.Mul(binom)
		q, rr, err := PolyDivide(power, den)
		if err != nil || q == nil || rr == nil {
			return "", 0, nil, false
		}
		if rr.IsZero() {
			return rho, k, q, true
		}
	}
	return "", 0, nil, false
}

// bdcTerms writes N*Q * P^r * (x^n - rho)^(-k) as the list of its monomial terms.
func bdcTerms(shape *bdcShape, rho string, k int, quo *PolyOverField, variable string) ([]string, bool) {
	m := shape.num.Mul(quo)
	if m == nil || m.IsZero() {
		return nil, false
	}
	pText := strings.TrimSpace(formatExpr(shape.radicand))
	// P = b*(x^n - rho) exactly?  Then the powers merge: P^r*(x^n - rho)^(-k) = b^k*P^(r-k).
	lead := shape.poly.LeadingCoeff()
	scaled, err := shape.poly.DivByCoeff(lead)
	merged := false
	if err == nil && scaled != nil {
		binomText := fmt.Sprintf("%s^%d - (%s)", variable, shape.n, rho)
		if binom, ok := bdcPolyFromText(binomText, variable); ok && scaled.Sub(binom).IsZero() {
			merged = true
		}
	}
	var tail string
	if merged {
		e := new(big.Rat).Sub(shape.exp, big.NewRat(int64(k), 1))
		tail = fmt.Sprintf("(%s)^%d*(%s)^(%s)", lead.String(), k, pText, e.RatString())
	} else {
		tail = fmt.Sprintf("(%s)^(%s)/(%s^%d - (%s))^%d", pText, shape.exp.RatString(), variable, shape.n, rho, k)
	}
	var terms []string
	add := func(coeff *RationalFunc, exp int) {
		if coeff == nil || coeff.IsZero() {
			return
		}
		terms = append(terms, fmt.Sprintf("(%s)*%s^%d*%s", coeff.String(), variable, exp, tail))
	}
	for t := m.Head; t != nil; t = t.Next {
		add(t.Coeff, t.Exp)
	}
	add(m.Const, 0)
	if len(terms) == 0 || len(terms) > bdcMaxTerms {
		return nil, false
	}
	return terms, true
}

// bdcTermAnswer answers one term: the nested pipeline (elementary and 2F1 cases), then the Appell F1 builder
// directly (a nested request does not reach that outermost-only fallback).
func bdcTermAnswer(term, variable string, params []string) (string, bool) {
	if ans, ok := ddInnerAnswer(term, variable, params, nil); ok {
		return ans, true
	}
	if outcome, ok := appellF1FallbackOutcome(term, variable, nil, nil, nil); ok && outcome != nil &&
		outcome.Status == IntegrationStatusSuccess && strings.TrimSpace(outcome.Formatted) != "" {
		return strings.TrimSpace(outcome.Formatted), true
	}
	return "", false
}

// binomialDivisorCofactorAnswer is the route's computation; ok=false is "not handled".
func binomialDivisorCofactorAnswer(parsed ast.Expr, variable string, params []string) (answer string, ok bool) {
	defer func() {
		if r := recover(); r != nil {
			answer, ok = "", false
		}
	}()
	shape, ok := bdcReadShape(parsed, variable, params)
	if !ok {
		return "", false
	}
	rho, k, quo, ok := bdcBinomialDivisor(shape.den, shape.n, variable)
	if !ok {
		return "", false
	}
	terms, ok := bdcTerms(shape, rho, k, quo, variable)
	if !ok {
		return "", false
	}
	parts := make([]string, 0, len(terms))
	for _, term := range terms {
		ans, okT := bdcTermAnswer(term, variable, params)
		if !okT {
			return "", false
		}
		parts = append(parts, "("+ans+")")
	}
	return strings.Join(parts, " + "), true
}

// binomialDivisorCofactorFallbackOutcome is the post-failure route of integrateExprPipeline for this class.
func binomialDivisorCofactorFallbackOutcome(expr, variable string, failed *IntegrationOutcome, opts *IntegrateOptions, user Tracer) (*IntegrationOutcome, bool) {
	if opts != nil && opts.nestedWork || routeFramesOnStack(integrateExprPipelineFuncName) > 1 {
		return nil, false
	}
	parsed, errs := parser.Parse(expr)
	if len(errs) > 0 || parsed == nil {
		return nil, false
	}
	var params []string
	if opts != nil && len(opts.Params) > 0 {
		params = append(params, opts.Params...)
	} else {
		params = extractSymbolicParams(parsed, variable)
	}
	answer, ok := binomialDivisorCofactorAnswer(parsed, variable, params)
	if !ok {
		return nil, false
	}
	if _, bad := radicalRelationDefect(answer, variable, params); bad {
		return nil, false
	}
	ver := verifyHypergeometricAnswerByComplexAD(expr, answer, variable)
	if !ver.Certifies() {
		return nil, false
	}
	reason := "Special-function antiderivative (NOT a proof that no elementary antiderivative exists): the denominator divides a power of a " +
		"binomial x^n - rho in the radicand's power of x, so the integrand is a sum of monomials times binomials in x^n (numerator and " +
		"denominator multiplied by the cofactor polynomial); each term was integrated by the binomial routes (Chebyshev's cases, " +
		"NIST Handbook 15.6.1, 16.15.1) and the sum was checked against the original integrand by complex AD."
	if failed != nil {
		reason += fmt.Sprintf(" Earlier routes returned status %q without an answer.", failed.Status)
	}
	return sfbpOutcome(expr, variable, opts, user, answer, ver, "binomial-divisor-cofactor", "Binomial Divisor Cofactor Reduction", reason), true
}
