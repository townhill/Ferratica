package polynomial

import (
	"fmt"
	"math/big"
	"strings"

	"ferratica/ast"
	"ferratica/parser"
)

// tryIntegrateMonomialCofactorIBP integrates F = sum_k x^k * g_k(x), k non-negative integers with
// max k = m >= 1 and every g_k a sum of terms in which the variable occurs only inside circular-trig
// calls, by polynomial reduction through integration by parts (Ferratica-mdz9k, klwpd):
//
//	D(x^k * G) = k*x^(k-1)*G + x^k*g   for any antiderivative G of g,
//
// so with G_m an antiderivative of the top coefficient g_m, F - D(x^m G_m) = sum_{k<m} x^k g_k -
// m x^(m-1) G_m has degree < m in x. Repeating down to degree 0,
//
//	integral F dx = sum_{k=m..1} x^k G_k + integral c_0 dx,   c_m = g_m, G_k = integral c_k,
//	                                                          c_(k-1) = g_(k-1) - k*G_k.
//
// It is integration by parts, an identity for ANY choice of the antiderivatives G_k (the constants
// they differ by are absorbed by lower-order terms), so it needs no branch choice. With a single
// power m (every g_k = 0 for k < m) it is the classical formula
// integral x^m*g = Sum_k (-1)^k m!/(m-k)! x^(m-k) G_{k+1} with G_{k+1} = integral G_k.
//
// WHY. RUBI 4.2.10 builds rows whose two terms are separately non-elementary but whose sum is x times
// an exact derivative, e.g. x/cos(x)^(3/2) + x*sqrt(cos(x)) = x * D(2*sin(x)/sqrt(cos(x))); RUBI 4.3.10
// mixes powers, -4*x/(b*sqrt(tan(a+b*x))) + x^2*sqrt(tan(a+b*x)) + x^2/tan(a+b*x)^(3/2) =
// D(-2*x^2/(b*sqrt(tan(a+b*x)))): the x^2 coefficient integrates to -2/(b*sqrt(tan)) and the
// x-coefficient left after the step, -4/(b*sqrt(tan)) + 2*2/(b*sqrt(tan)), is zero. The exact core
// meets x over a radical tower with x in the coefficients, outside Trager's setting, and declines.
// Only rows with a radical or fractional power reach the route (pure polynomial*trig integrands belong
// to the Risch machinery), and every G_k must be an ELEMENTARY inner answer.
//
// ACCEPTANCE. Each inner antiderivative is certified by innerOutcomeEvidenceFor (then *exactProof =
// true), or the assembled answer must be a both-sign numeric Match of the original integrand.
func tryIntegrateMonomialCofactorIBP(expr ast.Expr, variable string, exactProof *bool) (string, bool) {
	return tryIntegrateMonomialCofactorIBPWith(expr, variable, exactProof, crsrVariableOutsideTrig)
}

// tryIntegrateMonomialCofactorIBPWith is the reduction with the predicate that says where the variable
// may occur in a coefficient: outside(e, variable) reports an occurrence outside the allowed calls.
func tryIntegrateMonomialCofactorIBPWith(expr ast.Expr, variable string, exactProof *bool, outside func(ast.Expr, string) bool) (string, bool) {
	if exactProof != nil {
		*exactProof = false
	}
	if expr == nil || variable == "" || !exprContainsFractionalPower(expr) && !exprContainsSqrtCall(expr) {
		return "", false
	}
	// A product with an additive factor is distributed first: sqrt(csch(x))*(x*cosh(x) -
	// 4*sech(x)*tanh(x)) (RUBI 6.6, batch 16) is the two terms x*cosh(x)*sqrt(csch(x)) and
	// -4*sech(x)*tanh(x)*sqrt(csch(x)), and only the expanded form exposes the power of x in each
	// term. Multiplication distributes over addition, so the expansion is an identity.
	var terms []ast.Expr
	for _, term := range additiveTermsWithSigns(cloneExprAST(expr)) {
		terms = append(terms, additiveTermsWithSigns(monomialCofactorExpandProduct(term))...)
	}
	if len(terms) == 0 || len(terms) > 8 {
		return "", false
	}
	coef := map[int64]ast.Expr{} // power of the variable -> its x-free (trig-only) coefficient
	m := int64(-1)
	for _, term := range terms {
		nums, dens, sign := collectMulFactors(term)
		power := int64(0)
		var rest []ast.Expr
		for _, f := range nums {
			if k, ok := monomialCofactorPower(f, variable); ok {
				power += k
				continue
			}
			rest = append(rest, f)
		}
		for _, f := range dens {
			if outside(f, variable) {
				return "", false // x^k in a denominator, or x outside the trig calls
			}
		}
		h := crsrAssembleQuotient(rest, dens)
		if outside(h, variable) || !containsVariable(h, variable) {
			return "", false
		}
		if sign < 0 {
			h = ast.NewMul(ast.NewNumberLiteral(big.NewRat(-1, 1)), h)
		}
		if prev, ok := coef[power]; ok {
			coef[power] = ast.NewAdd(prev, h)
		} else {
			coef[power] = h
		}
		if power > m {
			m = power
		}
	}
	if m < 1 || m > 4 {
		return "", false
	}

	params := collectFreeParams(expr, variable)
	exact := true
	why := ""
	traceText := strings.TrimSpace(formatExpr(coef[m]))
	var answer ast.Expr
	add := func(term ast.Expr) {
		if answer == nil {
			answer = term
		} else {
			answer = ast.NewAdd(answer, term)
		}
	}
	for k := m; k >= 0; k-- {
		c, ok := coef[k]
		if !ok || c == nil {
			continue
		}
		current := strings.TrimSpace(formatExpr(c))
		outcome, err := integrateInnerOutcome(current, variable, params)
		if err != nil || outcome == nil {
			return "", false
		}
		formatted := strings.TrimSpace(outcome.Formatted)
		if formatted == "" || isNonElementaryOutputString(formatted) || strings.Contains(strings.ToLower(formatted), "non-elementary") {
			reportInnerEvidenceDecline("monomial-cofactor-ibp", "inner integration produced no formula", current)
			return "", false
		}
		anti, perr := parseStandaloneExpr(formatted)
		if perr != nil || anti == nil || !astCallsWithin(anti, crsrElementaryCalls...) {
			reportInnerEvidenceDecline("monomial-cofactor-ibp", "inner answer unreadable or not elementary", current)
			return "", false
		}
		if ok, w := innerOutcomeEvidenceFor(current, variable, outcome); !ok {
			exact = false
			why = w
		}
		var term ast.Expr = cloneExprAST(anti)
		if k == 1 {
			term = ast.NewMul(ast.NewVariable(variable), term)
		} else if k > 1 {
			term = ast.NewMul(ast.NewPower(ast.NewVariable(variable), ast.NewNumberLiteral(big.NewRat(k, 1))), term)
		}
		add(term)
		if k == 0 {
			break
		}
		// c_(k-1) = g_(k-1) - k*G_k.
		remainder := ast.NewMul(ast.NewNumberLiteral(big.NewRat(-k, 1)), cloneExprAST(anti))
		if prev, ok := coef[k-1]; ok && prev != nil {
			coef[k-1] = ast.NewAdd(prev, remainder)
		} else {
			coef[k-1] = remainder
		}
	}
	if answer == nil {
		return "", false
	}
	out := strings.TrimSpace(formatExpr(answer))
	if out == "" {
		return "", false
	}
	if exact {
		if exactProof != nil {
			*exactProof = true
		}
		return out, true
	}
	if verifyRenderedAnswerNumeric(strings.TrimSpace(formatExpr(expr)), out, variable) == renderedMatch {
		return out, true
	}
	reportInnerEvidenceDecline("monomial-cofactor-ibp", why, traceText)
	return "", false
}

// monomialCofactorPower recognizes the variable itself or variable^k (k a positive integer literal).
func monomialCofactorPower(f ast.Expr, variable string) (int64, bool) {
	if sym, ok := f.(*ast.Symbol); ok && sym.Name == variable {
		return 1, true
	}
	if bin, ok := f.(*ast.BinaryExpr); ok && bin.Op == ast.BinaryPow {
		if sym, ok := bin.Left.(*ast.Symbol); ok && sym.Name == variable {
			if r, ok := extractSimpleRationalLiteral(bin.Right); ok && r.IsInt() && r.Sign() > 0 && r.Num().IsInt64() {
				return r.Num().Int64(), true
			}
		}
	}
	return 0, false
}

// monomialCofactorVariableOutsideHyperbolic reports an occurrence of the variable outside the
// hyperbolic calls sinh, cosh, tanh, coth, sech and csch.
func monomialCofactorVariableOutsideHyperbolic(e ast.Expr, variable string) bool {
	switch n := e.(type) {
	case *ast.Symbol:
		return n.Name == variable
	case *ast.UnaryExpr:
		return monomialCofactorVariableOutsideHyperbolic(n.Expr, variable)
	case *ast.BinaryExpr:
		return monomialCofactorVariableOutsideHyperbolic(n.Left, variable) || monomialCofactorVariableOutsideHyperbolic(n.Right, variable)
	case *ast.CallExpr:
		if n.Callee != nil {
			switch strings.ToLower(n.Callee.Name) {
			case "sinh", "cosh", "tanh", "coth", "sech", "csch":
				return false
			}
		}
		for _, a := range n.Args {
			if monomialCofactorVariableOutsideHyperbolic(a, variable) {
				return true
			}
		}
	}
	return false
}

// monomialCofactorHyperbolicFallbackOutcome is the post-failure route of integrateExprPipeline: the
// monomial-cofactor reduction (the same integration-by-parts identity, any antiderivatives G_k) for
// coefficients in which the variable occurs only inside HYPERBOLIC calls, e.g. RUBI 6.1.6
// x/sinh(x)^(3/2) - x*sqrt(sinh(x)) = x * D(-2*cosh(x)/sqrt(sinh(x))) (Ferratica-egnyy). A
// fallback rather than a widening of the pre-exact route, so it never preempts an answer.
func monomialCofactorHyperbolicFallbackOutcome(expr, variable string, failed *IntegrationOutcome, opts *IntegrateOptions, user Tracer) (*IntegrationOutcome, bool) {
	if opts != nil && opts.nestedWork {
		return nil, false
	}
	parsed, errs := parser.Parse(expr)
	if len(errs) > 0 || parsed == nil {
		return nil, false
	}
	exact := false
	answer, ok := tryIntegrateMonomialCofactorIBPWith(parsed, variable, &exact, monomialCofactorVariableOutsideHyperbolic)
	if !ok {
		return nil, false
	}
	var ver *VerificationResult
	if exact {
		ver = newVerified("every inner antiderivative certified (innerOutcomeEvidenceFor)")
	} else {
		ver = newVerified("both-sign complex numeric Match against the original integrand (verifyRenderedAnswerNumeric)")
	}
	reason := "Monomial cofactor by parts (hyperbolic): integral x^m*g = Sum_k (-1)^k*m!/(m-k)!*x^(m-k)*G_{k+1}, each G an elementary inner antiderivative."
	if failed != nil {
		reason += fmt.Sprintf(" Earlier routes returned status %q without an answer.", failed.Status)
	}
	result := &IntegrationOutcome{
		Expr:           expr,
		Variable:       variable,
		Status:         IntegrationStatusSuccess,
		Formatted:      answer,
		UsedHeuristics: true,
		Certificate: &IntegrationCertificate{
			Engine:       "service-postcore-substitution",
			Method:       "monomial-cofactor-ibp-hyperbolic",
			Verified:     ver.Certifies(),
			Verification: ver,
			Reason:       reason,
		},
	}
	result.Semantics = classifyIntegrationOutcomeSemantics(result)
	return result, true
}

// monomialCofactorMaxExpandedTerms bounds the expansion of a product over its additive factors.
const monomialCofactorMaxExpandedTerms = 8

// monomialCofactorExpandProduct distributes a product over its additive factors: for
// f_1*...*f_n/(g_1*...*g_m) with some f_i sums, it returns the sum over one term of every sum factor
// of (the other factors)*(those terms)/(g_1*...*g_m), with the product's sign kept. A term without an
// additive factor, or whose expansion would exceed monomialCofactorMaxExpandedTerms terms, is returned
// unchanged. Exact: multiplication distributes over addition.
func monomialCofactorExpandProduct(term ast.Expr) ast.Expr {
	nums, dens, sign := collectMulFactors(term)
	var sums [][]ast.Expr
	var plain []ast.Expr
	for _, f := range nums {
		if parts := additiveTermsWithSigns(f); len(parts) > 1 {
			sums = append(sums, parts)
			continue
		}
		plain = append(plain, f)
	}
	if len(sums) == 0 {
		return term
	}
	choices := [][]ast.Expr{nil}
	for _, parts := range sums {
		var next [][]ast.Expr
		for _, chosen := range choices {
			for _, part := range parts {
				next = append(next, append(append([]ast.Expr{}, chosen...), part))
			}
		}
		if len(next) > monomialCofactorMaxExpandedTerms {
			return term
		}
		choices = next
	}
	var out ast.Expr
	for _, chosen := range choices {
		factors := append(append([]ast.Expr{}, plain...), chosen...)
		expanded := crsrAssembleQuotient(factors, dens)
		if sign < 0 {
			expanded = ast.NewMul(ast.NewNumberLiteral(big.NewRat(-1, 1)), expanded)
		}
		if out == nil {
			out = expanded
		} else {
			out = ast.NewAdd(out, expanded)
		}
	}
	return out
}
