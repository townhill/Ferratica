package polynomial

// Products of powers whose polynomial base shares a linear factor with another base (RUBI 1.2.1.3,
// batch 21, lines 760-781):
//
//	(d+e*x)^m*(f+g*x)^n/(a*d*e+(c*d^2+a*e^2)*x+c*d*e*x^2)^m,
//	(d+e*x)^(3/2)*(f+g*x)^n/sqrt(a*d*e+(c*d^2+a*e^2)*x+c*d*e*x^2).
//
// THE MATH. Let the integrand be I = C * prod_i B_i^(e_i), the B_i polynomials in x over
// K = Q(parameters), and let L = alpha + beta*x (beta != 0) be one of the bases. When another base Q of
// degree >= 2 vanishes at the root r = -alpha/beta of L, synthetic division gives Q = L*H exactly, H a
// polynomial over K (the remainder Q(r) is checked to be the zero element of K). Write
//
//	Q^e = rho * L^e * H^e,   rho = Q^e / (L^e * H^e).
//
// rho has zero logarithmic derivative (D log Q = D log L + D log H because Q = L*H), so it is LOCALLY
// CONSTANT: for principal powers it is exp(2*pi*i*e*K) with K the unwinding number of log L + log H
// (Corless-Jeffrey, The Unwinding Number, SIGSAM Bulletin 1996, Thm 1-2, pp.30-31). Powers of one base
// combine exactly, L^a * L^b = L^(a+b) (one logarithm, exp(a log L) exp(b log L)). When the cofactor H is a
// constant multiple k*B of another base B, H^e = rho' * k^e * B^e with rho' = H^e/(k^e B^e) locally constant
// for the same reason. After these exact steps the integrand is
//
//	I = rho_total * J,   J = C * (constants k^e) * prod_j L_j^(E_j)   (fewer bases, merged exponents),
//
// and d/dx [rho_total * F] = rho_total * F' because rho_total is locally constant, so F' = J gives an
// antiderivative of I. rho_total is kept in the answer as the explicit quotient of the powers AS WRITTEN,
// never evaluated or merged into another branch.
//
// J is integrated by the special-function builders the Appell F1 fallback and the generalized binomial
// route already use (sfbpSymbolicBinomialSpecial, appellF1FallbackOutcome, sympowBinomialCandidates), each
// certified there; the assembled answer rho_total * F is certified again against the ORIGINAL integrand by
// the branch-aware complex-AD verifier. A decline is "not handled", never a verdict.

import (
	"errors"
	"fmt"
	"math/big"
	"os"
	"strings"

	"ferratica/ast"
	"ferratica/parser"
)

// ErrReductionStepCap marks a reduction loop (algebraic Hermite reduction) that stopped at its non-termination
// guard: "not decided here", never a verdict; the batch-21 power-product block runs after it (integration_service.go).
var ErrReductionStepCap = errors.New("reduction loop exceeded step cap")

// maxSharedFactorDegree bounds the degree of a polynomial base divided by a linear factor. It is a cost
// guard (CLAUDE.md §7): the synthetic division is exact for every degree; above it the route declines.
const maxSharedFactorDegree = 8

// sharedFactorReason is the certificate reason of the route.
const sharedFactorReason = "Special-function antiderivative (NOT a proof that no elementary antiderivative exists) of a product of powers " +
	"whose polynomial base Q vanishes at the root of another, linear, base L: synthetic division over Q(parameters) gives Q = L*H exactly " +
	"(zero remainder checked), Q^e = rho*L^e*H^e with rho = Q^e/(L^e*H^e) of zero logarithmic derivative, hence locally constant " +
	"(Corless-Jeffrey, The Unwinding Number, Thm 1-2 pp.30-31), and L^a*L^b = L^(a+b) exactly; rho is kept in the answer as written. " +
	"The regrouped product with fewer bases is integrated by the Gauss 2F1 / Appell F1 builders (NIST Handbook 15.5.1, 16.13.1). " +
	"The answer was checked against the original integrand by branch-aware complex-AD differentiation."

// sharedFactorFallbackOutcome is the post-failure route. Outermost request only, certified against the
// integrand as written, after every older route.
// b21Outermost is the outermost-request test of the batch-21 routes: never nested, never inside another route's
// image (integrateInnerOutcome: TestTrigEulerChartDeclinesKlwpd) and never in the linear-radical
// reparametrization's image, which must see a decline for a non-elementary image (bppfOutermostRequest, cgs9b).
func b21Outermost(opts *IntegrateOptions) bool {
	if opts != nil && opts.nestedWork || routeFramesOnStack(integrateExprPipelineFuncName) > 1 {
		return false
	}
	return routeFramesOnStack(innerOutcomeFuncName) == 0 && routeFramesOnStack(bppfLinearRadicalReparamFuncName) == 0
}

func sharedFactorFallbackOutcome(expr, variable string, failed *IntegrationOutcome, opts *IntegrateOptions, user Tracer) (*IntegrationOutcome, bool) {
	if !b21Outermost(opts) {
		return nil, false
	}
	if !strings.Contains(expr, "^") && !strings.Contains(expr, "sqrt") {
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
	debug := os.Getenv("BL_PREEXACT_DECISIONS") != ""
	for i, candidate := range sharedFactorRun(parsed, variable, params) {
		if i >= maxSympowCandidatesChecked {
			break
		}
		ver := verifyHypergeometricAnswerByComplexAD(expr, candidate, variable)
		if !ver.Certifies() {
			if debug {
				fmt.Fprintf(os.Stderr, "shared-factor not certified on %q: %s (%s)\n", expr, candidate, ver.Details)
			}
			continue
		}
		if _, bad := radicalRelationDefect(candidate, variable, params); bad {
			continue
		}
		if b21RealAxisRefutes("shared-factor", expr, candidate, variable, params) {
			continue
		}
		if opts != nil && !certifiesWithEulerRestored(expr, candidate, variable, opts.eulerAlias) {
			continue
		}
		reason := sharedFactorReason
		if failed != nil {
			reason += fmt.Sprintf(" Earlier routes returned status %q without an answer.", failed.Status)
		}
		return sfbpOutcome(expr, variable, opts, user, candidate, ver, "shared-linear-factor", "Shared Linear Factor Regrouping", reason), true
	}
	return nil, false
}

func sharedFactorRun(parsed ast.Expr, variable string, params []string) (out []string) {
	defer func() {
		if r := recover(); r != nil {
			out = nil
		}
	}()
	return sharedFactorCandidates(parsed, variable, params)
}

// sharedFactorCandidates returns rho*F for every candidate F of the regrouped product J.
func sharedFactorCandidates(parsed ast.Expr, variable string, params []string) []string {
	normal := sfbpNormalForm(cloneExprAST(parsed), variable)
	factors := spFlatten(normal, false, nil)
	eng := &sfbpEngine{variable: variable, params: params, inner: sfbpMaxInner, memo: map[string]ast.Expr{}}
	image, rho, ok := sharedFactorRegroup(factors, variable, eng)
	if !ok {
		return nil
	}
	J := spProduct(image)
	var inner []string
	seen := map[string]bool{}
	add := func(text string) {
		text = strings.TrimSpace(text)
		if text != "" && !seen[text] {
			seen[text] = true
			inner = append(inner, text)
		}
	}
	if ans, okS := sfbpSymbolicBinomialSpecial(cloneExprAST(J), variable); okS {
		add(ans)
	}
	if outcome, okA := appellF1FallbackOutcome(sfbpKey(J), variable, nil, nil, nil); okA && outcome != nil &&
		outcome.Status == IntegrationStatusSuccess {
		add(outcome.Formatted)
	}
	for _, text := range sympowBinomialRun(cloneExprAST(J), variable, params) {
		add(text)
	}
	for _, text := range quadraticPowerCoreCandidates(cloneExprAST(J), variable, params) {
		add(text)
	}
	var result []string
	for _, text := range inner {
		F, okP := sfbpParse(text)
		if !okP {
			continue
		}
		result = append(result, formatExpr(ast.NewMul(cloneExprAST(rho), F)))
	}
	return result
}

// sharedFactorRegroup splits every polynomial base with a non-integer exponent that a linear base of the
// product divides, merges the powers of equal bases, and returns the new factors and the locally constant
// ratio rho (original powers over regrouped powers). ok=false when nothing was split.
func sharedFactorRegroup(factors []spFactor, variable string, eng *sfbpEngine) ([]spFactor, ast.Expr, bool) {
	work := make([]spFactor, len(factors))
	for i, f := range factors {
		work[i] = spFactor{base: cloneExprAST(f.base), exp: f.exp}
	}
	var rho ast.Expr
	mulRho := func(t ast.Expr) {
		if rho == nil {
			rho = t
		} else {
			rho = ast.NewMul(rho, t)
		}
	}
	split := false
	// A power of a product of powers, (prod B_i^(e_i))^E = rho * prod B_i^(e_i*E) with rho of zero logarithmic
	// derivative (the same lemma), flattened first.
	var flat []spFactor
	for _, f := range work {
		inner := spFlatten(f.base, false, nil)
		if spIsIntegerExponent(f.exp) || len(inner) < 1 || (len(inner) == 1 && inner[0].exp == nil) || !containsVariable(f.base, variable) {
			flat = append(flat, f)
			continue
		}
		E := f.exponent()
		var denom ast.Expr
		for _, g := range inner {
			e := eng.tidy(ast.NewMul(cloneExprAST(g.exponent()), cloneExprAST(E)))
			term := ast.NewPower(cloneExprAST(g.base), cloneExprAST(e))
			if denom == nil {
				denom = term
			} else {
				denom = ast.NewMul(denom, term)
			}
			flat = append(flat, spFactor{base: cloneExprAST(g.base), exp: e})
		}
		mulRho(ast.NewDiv(ast.NewPower(cloneExprAST(f.base), cloneExprAST(E)), denom))
		split = true
	}
	work = flat
	for round := 0; round < 2*len(factors)+2; round++ {
		if !sharedFactorSplitOnce(&work, variable, eng, mulRho) {
			break
		}
		split = true
	}
	merged, extra := sharedFactorMerge(work, variable, eng)
	if extra != nil {
		mulRho(extra)
	}
	// Nothing split and no two bases combined: the product is already in regrouped form.
	if !split && extra == nil && countVariableFactors(merged, variable) == countVariableFactors(work, variable) {
		return nil, nil, false
	}
	if rho == nil {
		rho = sfbpOne()
	}
	return merged, rho, true
}

func countVariableFactors(fs []spFactor, variable string) int {
	n := 0
	for _, f := range fs {
		if containsVariable(f.base, variable) {
			n++
		}
	}
	return n
}

// sharedFactorSplitOnce performs one division Q = L*H of a non-integer power Q^e by a linear base L of the
// product, replacing Q^e by H^e and appending L^e; the ratio Q^e/(L^e*H^e) goes to mulRho.
func sharedFactorSplitOnce(work *[]spFactor, variable string, eng *sfbpEngine, mulRho func(ast.Expr)) bool {
	for qi := range *work {
		q := (*work)[qi]
		if spIsIntegerExponent(q.exp) || !containsVariable(q.base, variable) {
			continue
		}
		coeffs, deg, okQ := sharedFactorCoefficients(q.base, variable, eng)
		if !okQ || deg < 2 {
			continue
		}
		for li := range *work {
			if li == qi {
				continue
			}
			alpha, beta, okL := spLinearParts((*work)[li].base, variable, eng)
			if !okL {
				continue
			}
			cofactor, okD := sharedFactorDivide(coeffs, alpha, beta, variable, eng)
			if !okD {
				continue
			}
			e := q.exponent()
			lin := cloneExprAST((*work)[li].base)
			mulRho(ast.NewDiv(ast.NewPower(cloneExprAST(q.base), cloneExprAST(e)),
				ast.NewMul(ast.NewPower(cloneExprAST(lin), cloneExprAST(e)), ast.NewPower(cloneExprAST(cofactor), cloneExprAST(e)))))
			(*work)[qi] = spFactor{base: cofactor, exp: cloneExprAST(e)}
			*work = append(*work, spFactor{base: lin, exp: cloneExprAST(e)})
			return true
		}
		// A perfect square: Q = q2*x^2 + q1*x + q0 with q1^2 - 4*q0*q2 = 0 in K is q2*(x + q1/(2*q2))^2
		// identically, so Q^e = rho * q2^e * (x + q1/(2*q2))^(2e) with rho = Q^e/(q2^e (x+h)^(2e)) of zero
		// logarithmic derivative (the same lemma as above).
		// The same for a quadratic in t = x^N: Q = q2*(x^N + h)^2.
		if N := polyIndexGCD(coeffs); N >= 1 && deg == 2*N {
			q0, q1, q2 := coeffs[0], coeffs[N], coeffs[2*N]
			disc := eng.tidy(ast.NewSub(ast.NewPower(cloneExprAST(q1), ast.NewInteger(big.NewInt(2))),
				ast.NewMul(ast.NewMul(ast.NewInteger(big.NewInt(4)), cloneExprAST(q0)), cloneExprAST(q2))))
			if sfbpIsZero(disc) {
				e := q.exponent()
				h := eng.tidy(ast.NewDiv(cloneExprAST(q1), ast.NewMul(ast.NewInteger(big.NewInt(2)), cloneExprAST(q2))))
				xN := ast.Expr(ast.NewVar(variable))
				if N > 1 {
					xN = ast.NewPower(xN, ast.NewInteger(big.NewInt(int64(N))))
				}
				lin := ast.Expr(ast.NewAdd(h, xN)) // a sum as built: the binomial readers take h + x^N, not one fraction
				twoE := eng.tidy(ast.NewMul(ast.NewInteger(big.NewInt(2)), cloneExprAST(e)))
				mulRho(ast.NewDiv(ast.NewPower(cloneExprAST(q.base), cloneExprAST(e)),
					ast.NewMul(ast.NewPower(cloneExprAST(q2), cloneExprAST(e)), ast.NewPower(cloneExprAST(lin), cloneExprAST(twoE)))))
				(*work)[qi] = spFactor{base: cloneExprAST(q2), exp: cloneExprAST(e)}
				*work = append(*work, spFactor{base: lin, exp: twoE})
				return true
			}
		}
	}
	return false
}

// sharedFactorCoefficients reads a polynomial in x over K: coefficient i of x^i, tidied, and the degree.
func sharedFactorCoefficients(base ast.Expr, variable string, eng *sfbpEngine) ([]ast.Expr, int, bool) {
	expanded := eng.tidy(cloneExprAST(base))
	coeffMap, ok := sfbpCollect(expanded, sfbpKey(ast.NewVar(variable)))
	if !ok {
		return nil, 0, false
	}
	deg := -1
	for k := range coeffMap {
		if k < 0 {
			return nil, 0, false
		}
		if k > deg {
			deg = k
		}
	}
	if deg < 0 || deg > maxSharedFactorDegree {
		return nil, 0, false
	}
	coeffs := make([]ast.Expr, deg+1)
	for k := 0; k <= deg; k++ {
		c, has := coeffMap[k]
		if !has {
			coeffs[k] = sfbpZero()
			continue
		}
		c = eng.tidy(c)
		if containsVariable(c, variable) {
			return nil, 0, false
		}
		coeffs[k] = c
	}
	for deg > 0 && sfbpIsZero(coeffs[deg]) {
		deg--
	}
	return coeffs[:deg+1], deg, true
}

// sharedFactorDivide divides sum_k coeffs[k]*x^k by alpha + beta*x by synthetic division and returns the
// quotient as a polynomial in x, or false when the remainder is not the zero element of K.
func sharedFactorDivide(coeffs []ast.Expr, alpha, beta ast.Expr, variable string, eng *sfbpEngine) (ast.Expr, bool) {
	n := len(coeffs) - 1
	if n < 1 {
		return nil, false
	}
	// Q = (alpha + beta*x) * sum_{k<n} c_k x^k: q_n = beta*c_{n-1}, q_k = alpha*c_k + beta*c_{k-1}, q_0 = alpha*c_0.
	c := make([]ast.Expr, n)
	c[n-1] = eng.tidy(ast.NewDiv(cloneExprAST(coeffs[n]), cloneExprAST(beta)))
	for k := n - 1; k >= 1; k-- {
		c[k-1] = eng.tidy(ast.NewDiv(ast.NewSub(cloneExprAST(coeffs[k]), ast.NewMul(cloneExprAST(alpha), cloneExprAST(c[k]))), cloneExprAST(beta)))
	}
	remainder := eng.tidy(ast.NewSub(cloneExprAST(coeffs[0]), ast.NewMul(cloneExprAST(alpha), cloneExprAST(c[0]))))
	if !sfbpIsZero(remainder) {
		return nil, false
	}
	var out ast.Expr
	for k := 0; k < n; k++ {
		if sfbpIsZero(c[k]) {
			continue
		}
		term := cloneExprAST(c[k])
		switch {
		case k == 1:
			term = ast.NewMul(term, ast.NewVar(variable))
		case k > 1:
			term = ast.NewMul(term, ast.NewPower(ast.NewVar(variable), ast.NewInteger(big.NewInt(int64(k)))))
		}
		if out == nil {
			out = term
		} else {
			out = ast.NewAdd(out, term)
		}
	}
	if out == nil {
		return nil, false
	}
	return eng.tidy(out), true
}

// sharedFactorMerge combines the powers of equal bases (exact: one logarithm) and replaces a base that is a
// constant multiple k*B of an earlier base B by k^e*B^e, returning the locally constant ratio of the latter.
func sharedFactorMerge(work []spFactor, variable string, eng *sfbpEngine) ([]spFactor, ast.Expr) {
	type group struct {
		base ast.Expr
		exp  ast.Expr
	}
	var groups []group
	var constants []spFactor
	var rho ast.Expr
	for _, f := range work {
		if !containsVariable(f.base, variable) {
			constants = append(constants, f)
			continue
		}
		e := f.exponent()
		placed := false
		for gi := range groups {
			g := &groups[gi]
			if sfbpKey(eng.tidy(cloneExprAST(f.base))) == sfbpKey(eng.tidy(cloneExprAST(g.base))) {
				g.exp = eng.tidy(ast.NewAdd(g.exp, cloneExprAST(e)))
				placed = true
				break
			}
			ratio := eng.tidy(ast.NewDiv(cloneExprAST(f.base), cloneExprAST(g.base)))
			if containsVariable(ratio, variable) || sfbpIsZero(ratio) {
				continue
			}
			if !spIsIntegerExponent(e) {
				t := ast.NewDiv(ast.NewPower(cloneExprAST(f.base), cloneExprAST(e)),
					ast.NewMul(ast.NewPower(cloneExprAST(ratio), cloneExprAST(e)), ast.NewPower(cloneExprAST(g.base), cloneExprAST(e))))
				if rho == nil {
					rho = t
				} else {
					rho = ast.NewMul(rho, t)
				}
			}
			constants = append(constants, spFactor{base: ratio, exp: cloneExprAST(e)})
			g.exp = eng.tidy(ast.NewAdd(g.exp, cloneExprAST(e)))
			placed = true
			break
		}
		if !placed {
			groups = append(groups, group{base: cloneExprAST(f.base), exp: eng.tidy(cloneExprAST(e))})
		}
	}
	out := append([]spFactor(nil), constants...)
	for _, g := range groups {
		if sfbpIsZero(g.exp) {
			continue
		}
		if k, ok := sfbpSmallInteger(g.exp); ok && k == 1 {
			out = append(out, spFactor{base: g.base})
			continue
		}
		out = append(out, spFactor{base: g.base, exp: g.exp})
	}
	return out, rho
}
