package polynomial

// A symbolic binomial power times a rational cofactor with linear poles (RUBI 1.2.1.3 batch 21, lines 389-430):
//
//	x^4*(d+e*x)^2*(a+b*x^2)^p,  (a+b*x^2)^p/(x*(d+e*x)),  (a+b*x^2)^p/(x^2*(d+e*x)^3),  (g*x)^m*(d+e*x)^2*(a+c*x^2)^p.
//
// THE MATH. Let B = A0 + B0*x^n (n >= 1 an integer) carry the symbolic exponent p, and let a linear form
// d + e*x (d != 0) occur with a negative integer exponent -j. The polynomial identity
//
//	d^n - (-e*x)^n = (d + e*x) * C(x),   C(x) = sum_{k=0}^{n-1} d^(n-1-k) * (-e*x)^k
//
// (the geometric sum, checked by multiplying out) gives (d+e*x)^(-j) = C(x)^j * (d^n - (-e)^n x^n)^(-j), an
// exact rational identity with no branch. After it every factor is a monomial power, a polynomial, or a
// binomial in x^n, so each additive term of the expanded cofactor is C*x^m * B^p * (d^n - (-e)^n x^n)^(-j):
// the one- or two-binomial product that the binomial 2F1 / Appell F1 builders integrate (NIST Handbook
// 15.5.1, 16.13.1 termwise; sfbpSymbolicBinomialSpecial, every term certified there). Polynomial cofactors
// need no rewrite. The assembled sum is certified again against the ORIGINAL integrand by the caller.
//
// Scope: at most one distinct non-monomial linear pole (two would leave three binomials in x^n, beyond
// Appell F1). Anything else is declined, "not handled".

import (
	"fmt"
	"math/big"
	"os"
	"sort"
	"strings"

	"ferratica/ast"
)

// binomialRationalCofactorCandidates returns the candidate antiderivatives of CASE B (uncertified).
func binomialRationalCofactorCandidates(parsed ast.Expr, variable string, params []string) []string {
	normal := sfbpNormalForm(cloneExprAST(parsed), variable)
	factors := spFlatten(normal, false, nil)
	if !sfbpHasSymbolicExponent(normal, variable) {
		// CASE R: a rational non-integer power with a polynomial cofactor, term by term (2F1 for the
		// non-elementary terms, the nested pipeline for the elementary ones).
		if cands := rationalPowerCofactorCandidates(factors, variable, params); len(cands) > 0 || !rationalPowerWithLinearPole(factors, variable) {
			return cands
		}
		// CASE B with a rational non-integer exponent (batch 21, quartic rows 1/((d+e*x)^3*sqrt(a+c*x^4))): the same
		// exact geometric-sum identity turns the linear pole into a binomial in x^n, and the product is a pair of
		// binomials the Appell F1 builder integrates; the answer is certified against the integrand by the caller.
	}
	eng := &sfbpEngine{variable: variable, params: params, inner: sfbpMaxInner, memo: map[string]ast.Expr{}}
	n := int64(0)
	for _, f := range factors {
		if !containsVariable(f.base, variable) || spIsIntegerExponent(f.exp) {
			continue
		}
		coeffs, deg, ok := sharedFactorCoefficients(f.base, variable, eng)
		if !ok || deg < 2 {
			continue
		}
		// A binomial A0 + B0*x^deg: every middle coefficient zero.
		binomial := !sfbpIsZero(coeffs[0])
		for k := 1; k < deg && binomial; k++ {
			binomial = sfbpIsZero(coeffs[k])
		}
		if !binomial {
			continue
		}
		if n != 0 && n != int64(deg) {
			return nil
		}
		n = int64(deg)
	}
	var out []string
	if ans, ok := sfbpSymbolicBinomialSpecial(cloneExprAST(normal), variable); ok {
		out = append(out, ans)
	} else if terms, okT := expandPolynomialCofactorTerms(factors, variable, eng); okT {
		if ans, okS := powerProductSpecialSum(terms, variable, params); okS {
			out = append(out, ans)
		} else if terms, okL := expandCofactorInLinearBase(factors, variable, eng); okL {
			if ans, okS := powerProductSpecialSum(terms, variable, params); okS {
				out = append(out, ans)
			}
		}
	}
	if n < 2 {
		return out
	}
	// The rewritten product is assembled as num/den with positive integer powers (exponent 1 omitted): the
	// binomial builders distribute a numerator over a denominator written that way.
	var nums, dens []ast.Expr
	power := func(base ast.Expr, k int64) ast.Expr {
		if k == 1 {
			return base
		}
		return ast.NewPower(base, ast.NewInteger(big.NewInt(k)))
	}
	put := func(f spFactor) {
		if k, isInt := sfbpSmallInteger(f.exponent()); isInt {
			switch {
			case k > 0:
				nums = append(nums, power(cloneExprAST(f.base), k))
			case k < 0:
				dens = append(dens, power(cloneExprAST(f.base), -k))
			}
			return
		}
		nums = append(nums, ast.NewPower(cloneExprAST(f.base), cloneExprAST(f.exp)))
	}
	poleKey := ""
	changed := false
	for _, f := range factors {
		k, isInt := sfbpSmallInteger(f.exponent())
		if !containsVariable(f.base, variable) || !isInt || k >= 0 {
			put(f)
			continue
		}
		d, e, okL := spLinearParts(f.base, variable, eng)
		if !okL || sfbpIsZero(d) {
			put(f)
			continue
		}
		key := sfbpKey(eng.tidy(ast.NewDiv(cloneExprAST(d), cloneExprAST(e))))
		if poleKey != "" && poleKey != key {
			return out
		}
		poleKey = key
		cofactor, binom := binomialDivisorOfLinear(d, e, n, variable, eng)
		nums = append(nums, eng.tidy(power(cofactor, -k))) // expanded: the builders distribute a sum, not a power of one
		dens = append(dens, power(binom, -k))
		changed = true
	}
	var rewritten ast.Expr = buildMulFromFactors(nums)
	if len(nums) == 0 {
		rewritten = sfbpOne()
	}
	if len(dens) > 0 {
		rewritten = ast.NewDiv(rewritten, buildMulFromFactors(dens))
	}
	if changed {
		if os.Getenv("BL_PREEXACT_DECISIONS") != "" {
			fmt.Fprintf(os.Stderr, "binomial-rational-cofactor rewrite: %s\n", sfbpKey(rewritten))
		}
		if ans, ok := sfbpSymbolicBinomialSpecial(rewritten, variable); ok {
			out = append(out, ans)
		} else if ans, ok := binomialPoleTermwiseSpecial(rewritten, variable); ok {
			out = append(out, ans)
		}
	}
	return out
}

// binomialDivisorOfLinear returns C(x) = sum_{k<n} d^(n-1-k) (-e x)^k and d^n - (-e)^n x^n, so that
// (d + e*x)*C(x) = d^n - (-e)^n x^n.
func binomialDivisorOfLinear(d, e ast.Expr, n int64, variable string, eng *sfbpEngine) (ast.Expr, ast.Expr) {
	minusE := eng.tidy(&ast.UnaryExpr{Op: ast.UnaryMinus, Expr: cloneExprAST(e)})
	var c ast.Expr
	for k := int64(0); k < n; k++ {
		term := ast.NewMul(ast.NewPower(cloneExprAST(d), ast.NewInteger(big.NewInt(n-1-k))),
			ast.NewMul(ast.NewPower(cloneExprAST(minusE), ast.NewInteger(big.NewInt(k))), ast.NewPower(ast.NewVar(variable), ast.NewInteger(big.NewInt(k)))))
		if c == nil {
			c = term
		} else {
			c = ast.NewAdd(c, term)
		}
	}
	dn := eng.tidy(ast.NewPower(cloneExprAST(d), ast.NewInteger(big.NewInt(n))))
	en := eng.tidy(ast.NewPower(cloneExprAST(minusE), ast.NewInteger(big.NewInt(n))))
	binom := ast.NewSub(dn, ast.NewMul(en, ast.NewPower(ast.NewVar(variable), ast.NewInteger(big.NewInt(n)))))
	return eng.tidy(c), binom
}

// maxCofactorExpansionDegree bounds the degree of the expanded polynomial cofactor (a cost guard, CLAUDE.md §7).
const maxCofactorExpansionDegree = 16

// expandPolynomialCofactorTerms multiplies out the product P of the positive integer powers of polynomials
// among the factors (an exact polynomial identity) and returns the additive terms c_k*x^k*rest, rest the
// remaining factors unchanged. ok=false when there is nothing to expand or the degree is above the guard.
func expandPolynomialCofactorTerms(factors []spFactor, variable string, eng *sfbpEngine) ([]ast.Expr, bool) {
	var poly ast.Expr
	var rest []ast.Expr
	polyCount := 0
	offset := int64(0)
	for _, f := range factors {
		k, isInt := sfbpSmallInteger(f.exponent())
		if isInt && sfbpKey(f.base) == variable {
			offset += k // x^k, k of either sign: joins every term's monomial
			continue
		}
		if containsVariable(f.base, variable) && isInt && k > 0 {
			if _, _, okC := sharedFactorCoefficients(f.base, variable, eng); okC {
				term := cloneExprAST(f.base)
				if k != 1 {
					term = ast.NewPower(term, ast.NewInteger(big.NewInt(k)))
				}
				if poly == nil {
					poly = term
				} else {
					poly = ast.NewMul(poly, term)
				}
				polyCount++
				continue
			}
		}
		if f.exp != nil {
			rest = append(rest, ast.NewPower(cloneExprAST(f.base), cloneExprAST(f.exp)))
		} else {
			rest = append(rest, cloneExprAST(f.base))
		}
	}
	if poly == nil {
		if offset == 0 {
			return nil, false
		}
		poly = sfbpOne()
	}
	expanded := eng.tidy(poly)
	coeffs, ok := sfbpCollect(expanded, sfbpKey(ast.NewVar(variable)))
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
	if len(degrees) < 2 && polyCount < 2 {
		return nil, false
	}
	sort.Ints(degrees)
	var terms []ast.Expr
	for _, k := range degrees {
		c := eng.tidy(coeffs[k])
		if sfbpIsZero(c) {
			continue
		}
		parts := []ast.Expr{c}
		switch kk := int64(k) + offset; {
		case kk == 1:
			parts = append(parts, ast.NewVar(variable))
		case kk != 0:
			parts = append(parts, ast.NewPower(ast.NewVar(variable), ast.NewInteger(big.NewInt(kk))))
		}
		for _, r := range rest {
			parts = append(parts, cloneExprAST(r))
		}
		terms = append(terms, buildMulFromFactors(parts))
	}
	return terms, len(terms) > 0
}

// powerProductSpecialSum integrates every additive term by powerProductSpecialTerm, or declines.
func powerProductSpecialSum(terms []ast.Expr, variable string, params []string) (string, bool) {
	return powerProductSpecialSumWith(terms, variable, params, false)
}

// powerProductSpecialSumWith is powerProductSpecialSum; nested also lets a term fall back to the pipeline as a
// nested request (CASE R only: its terms the 2F1 builder declines are the Chebyshev-elementary ones).
func powerProductSpecialSumWith(terms []ast.Expr, variable string, params []string, nested bool) (string, bool) {
	var parts []string
	for _, term := range terms {
		ans, ok := powerProductSpecialTerm(term, variable, params, nested)
		if !ok {
			return "", false
		}
		parts = append(parts, "("+ans+")")
	}
	if len(parts) == 0 {
		return "", false
	}
	return strings.Join(parts, "+"), true
}

// powerProductSpecialTerm integrates one product of powers by the binomial 2F1 / Appell F1 builders, then
// by the generalized binomial route (x^m*(d+e*x)^n, two symbolic exponents), each candidate certified
// against the term itself before it is used.
func powerProductSpecialTerm(term ast.Expr, variable string, params []string, nested bool) (string, bool) {
	if ans, ok := sfbpSymbolicBinomialSpecialTerm(cloneExprAST(term), variable); ok {
		return ans, true
	}
	if ans, _, ok := symbolicBinomial2F1Candidate(sfbpMergeVariablePowers(icbpFlattenIntegerPowers(itsDistributePowers(cloneExprAST(term))), variable), variable); ok && strings.TrimSpace(ans) != "" {
		return ans, true
	}
	text := sfbpKey(term)
	candidates := sympowBinomialRun(cloneExprAST(term), variable, params)
	if ans, ok := appellF1LinearQuadraticIntegerPowerCandidate(term, variable); ok {
		candidates = append(candidates, ans)
	}
	candidates = append(candidates, quadraticCompleteSquareCandidates(term, variable, params)...)
	for i, cand := range candidates {
		if i >= 2*maxSympowCandidatesChecked {
			break
		}
		if verifyHypergeometricAnswerByComplexAD(text, cand, variable).Certifies() {
			return cand, true
		}
	}
	// Last (CASE R): the term may be elementary (a Chebyshev-integrable binomial term): the pipeline as a
	// nested request.
	if nested {
		if ans, ok := postFailureFormula(integrateInnerOutcome(text, variable, params)); ok {
			return ans, true
		}
	}
	return "", false
}

// rationalPowerCofactorCandidates is CASE R: factors with exactly one x-dependent base under a rational
// non-integer exponent, the other x-dependent factors positive integer powers of polynomials (and x^k); the
// expanded terms are integrated one by one.
func rationalPowerCofactorCandidates(factors []spFactor, variable string, params []string) []string {
	eng := &sfbpEngine{variable: variable, params: params, inner: sfbpMaxInner, memo: map[string]ast.Expr{}}
	fractional := 0
	for _, f := range factors {
		if !containsVariable(f.base, variable) {
			continue
		}
		if !spIsIntegerExponent(f.exp) {
			if !isRationalLiteralExpr(f.exp) {
				return nil
			}
			// The base under the fractional power must be a polynomial in x. CASE R sends the terms the
			// 2F1 builder declines to the nested pipeline on the ground that they are the Chebyshev-elementary
			// ones, which is a statement about powers of polynomials only. For a transcendental base,
			// (c+d*x)^2*(b*tanh(e+f*x))^(3/2), no such criterion holds and every term x^k*tanh(e+f*x)^(3/2)
			// became a full pipeline request (RUBI 6.3.1 rows 20, 23: a 3 s decline turned into a run past
			// ten minutes, Ferratica-fmp4g).
			if _, _, okC := sharedFactorCoefficients(f.base, variable, eng); !okC {
				return nil
			}
			fractional++
		}
	}
	if fractional != 1 {
		return nil
	}
	terms, ok := expandPolynomialCofactorTerms(factors, variable, eng)
	if !ok || len(terms) < 2 {
		return nil
	}
	if ans, okS := powerProductSpecialSumWith(terms, variable, params, true); okS {
		return []string{ans}
	}
	return nil
}

// expandCofactorInLinearBase writes the polynomial cofactor P(x) in powers of the one linear base L = alpha+beta*x
// that carries a non-integer exponent m: with u = L, x = (u-alpha)/beta exactly, P = sum_k c_k u^k, and each term
// c_k * L^(m+k) * rest (L^m * L^k = L^(m+k): one logarithm). ok=false without exactly one such base.
func expandCofactorInLinearBase(factors []spFactor, variable string, eng *sfbpEngine) ([]ast.Expr, bool) {
	li := -1
	for i, f := range factors {
		if !containsVariable(f.base, variable) || spIsIntegerExponent(f.exp) {
			continue
		}
		if _, _, okL := spLinearParts(f.base, variable, eng); okL {
			if li >= 0 {
				return nil, false
			}
			li = i
		}
	}
	if li < 0 {
		return nil, false
	}
	alpha, beta, _ := spLinearParts(factors[li].base, variable, eng)
	var poly ast.Expr
	var rest []ast.Expr
	for i, f := range factors {
		if i == li {
			continue
		}
		k, isInt := sfbpSmallInteger(f.exponent())
		if containsVariable(f.base, variable) && isInt && k > 0 {
			if _, _, okC := sharedFactorCoefficients(f.base, variable, eng); okC {
				term := cloneExprAST(f.base)
				if k != 1 {
					term = ast.NewPower(term, ast.NewInteger(big.NewInt(k)))
				}
				if poly == nil {
					poly = term
				} else {
					poly = ast.NewMul(poly, term)
				}
				continue
			}
		}
		if f.exp != nil {
			rest = append(rest, ast.NewPower(cloneExprAST(f.base), cloneExprAST(f.exp)))
		} else {
			rest = append(rest, cloneExprAST(f.base))
		}
	}
	if poly == nil {
		return nil, false
	}
	u := freshVariableName("u", ast.NewMul(cloneExprAST(poly), ast.NewVar(variable)))
	xOfU := ast.NewDiv(ast.NewSub(ast.NewVar(u), cloneExprAST(alpha)), cloneExprAST(beta))
	coeffs, ok := sfbpCollect(eng.tidy(substituteSymbolAST(poly, variable, xOfU)), sfbpKey(ast.NewVar(u)))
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
	m := factors[li].exponent()
	var terms []ast.Expr
	for _, k := range degrees {
		c := eng.tidy(coeffs[k])
		if sfbpIsZero(c) || containsVariable(c, variable) || containsVariable(c, u) {
			if sfbpIsZero(c) {
				continue
			}
			return nil, false
		}
		e := eng.tidy(ast.NewAdd(cloneExprAST(m), ast.NewInteger(big.NewInt(int64(k)))))
		parts := append([]ast.Expr{c, ast.NewPower(cloneExprAST(factors[li].base), e)}, cloneExprsAST(rest)...)
		terms = append(terms, buildMulFromFactors(parts))
	}
	return terms, len(terms) > 1
}

func cloneExprsAST(in []ast.Expr) []ast.Expr {
	out := make([]ast.Expr, len(in))
	for i, e := range in {
		out[i] = cloneExprAST(e)
	}
	return out
}

// rationalPowerWithLinearPole reports a product with exactly one x-dependent base under a rational non-integer
// exponent and a linear base with a negative integer exponent (the shape CASE B rewrites with the geometric sum).
func rationalPowerWithLinearPole(factors []spFactor, variable string) bool {
	eng := &sfbpEngine{variable: variable, params: nil, inner: sfbpMaxInner, memo: map[string]ast.Expr{}}
	fractional, pole := 0, false
	for _, f := range factors {
		if !containsVariable(f.base, variable) {
			continue
		}
		if !spIsIntegerExponent(f.exp) {
			if !isRationalLiteralExpr(f.exp) {
				return false
			}
			fractional++
			continue
		}
		if k, ok := sfbpSmallInteger(f.exponent()); ok && k < 0 {
			if d, _, okL := spLinearParts(f.base, variable, eng); okL && !sfbpIsZero(d) {
				pole = true
			}
		}
	}
	return fractional == 1 && pole
}

// binomialPoleTermwiseSpecial integrates the rewritten product (a polynomial numerator over a binomial power times
// another binomial power, exponents rational) by the same per-term builders as sfbpSymbolicBinomialSpecial, without
// that function's symbolic-exponent gate: each additive term is one binomial product, answered by the 2F1 or the Appell
// F1 builder and certified there; the caller certifies the sum against the original integrand.
func binomialPoleTermwiseSpecial(e ast.Expr, variable string) (string, bool) {
	terms := sfbpDistribute(e)
	if len(terms) <= 1 || len(terms) > sfbpMaxTerms {
		terms = []ast.Expr{e}
	}
	return sfbpSymbolicBinomialSpecialSum(terms, variable)
}
