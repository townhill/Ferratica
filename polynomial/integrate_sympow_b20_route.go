package polynomial

// Post-failure route for the generalized binomial of integrate_sympow_b20_binomial.go. Outermost
// request only, certified against the original integrand, deferring to every older route.

import (
	"fmt"
	"os"
	"strings"

	"ferratica/ast"
	"ferratica/parser"
)

// maxSympowCandidatesChecked bounds the certificate calls per integrand (a cost guard, CLAUDE.md §7:
// the correct behaviour is to check every reading).
const maxSympowCandidatesChecked = 6

func sympowBinomialRun(parsed ast.Expr, variable string, params []string) (out []string) {
	defer func() {
		if r := recover(); r != nil {
			out = nil
		}
	}()
	return sympowBinomialCandidates(parsed, variable, params)
}

// sympowBinomialFallbackOutcome is the post-failure route of integrateExprPipeline.
func sympowBinomialFallbackOutcome(expr, variable string, failed *IntegrationOutcome, opts *IntegrateOptions, user Tracer) (*IntegrationOutcome, bool) {
	// Outermost request only, except the image request of a change of variables, which is the whole problem
	// in a new variable (the rule of bppfOutermostRequest). The images (a*(b*u)^p)^n/(1+u^2) and
	// ((b*u^p)^(1/2))^(-1)/(1+u^2) of derivative-divides with u = tan(c+d*x) are nested powers that only this
	// route reads (RUBI 4.3.0 row 52, Ferratica-um4m5).
	if frames := routeFramesOnStack(integrateExprPipelineFuncName); opts != nil && opts.nestedWork || frames > 1 && !changeOfVariablesImageRequest(frames) {
		return nil, false
	}
	parsed, errs := parser.Parse(expr)
	if len(errs) > 0 || parsed == nil || !strings.ContainsAny(expr, "^") && !strings.Contains(expr, "sqrt") {
		return nil, false
	}
	var params []string
	if opts != nil && len(opts.Params) > 0 {
		params = append(params, opts.Params...)
	} else {
		params = extractSymbolicParams(parsed, variable)
	}
	debug := os.Getenv("BL_PREEXACT_DECISIONS") != ""
	for i, candidate := range sympowBinomialRun(parsed, variable, params) {
		if i >= maxSympowCandidatesChecked {
			break
		}
		ver := verifyHypergeometricAnswerByComplexAD(expr, candidate, variable)
		if !ver.Certifies() {
			if debug {
				fmt.Fprintf(os.Stderr, "sympow-binomial not certified on %q: %s (%s)\n", expr, candidate, ver.Details)
			}
			continue
		}
		if _, bad := radicalRelationDefect(candidate, variable, params); bad {
			continue
		}
		if opts != nil && !certifiesWithEulerRestored(expr, candidate, variable, opts.eulerAlias) {
			continue
		}
		reason := "Special-function antiderivative (NOT a proof that no elementary antiderivative exists) of R*(P+Q)^p, R, P, Q products of " +
			"powers with D log = lam*omega, omega one of 1/x, L'/L, 1: with W = Q/P, d/dx[Phi*R*P^p*2F1(-p, s; s+1; -W)/(N*s)] = R*P^p*(1+W)^p " +
			"(NIST Handbook 15.5.1, Lemma A of integrate_binomial_hypergeometric.go); B^p/(P^p (1+W)^p) has zero logarithmic derivative, hence is " +
			"locally constant (Corless-Jeffrey, The Unwinding Number, Thm 1), and is kept as an explicit ratio. The answer was checked against the original integrand."
		if failed != nil {
			reason += fmt.Sprintf(" Earlier routes returned status %q without an answer.", failed.Status)
		}
		return sfbpOutcome(expr, variable, opts, user, candidate, ver, "sympow-binomial", "Generalized Binomial 2F1", reason), true
	}
	return nil, false
}

// sympowMobiusPreExactOutcome answers, BEFORE the exact core, the Moebius family of
// integrate_sympow_b20_mobius.go: products of powers of linear forms with three symbolic exponents. The
// core spends minutes in a Risch differential equation over the parameters for those integrands and
// returns nothing, so the post-failure chain is never reached. Never for a nested request, and only on a
// certificate against the integrand as written.
func sympowMobiusPreExactOutcome(expr, variable string, opts *IntegrateOptions, user Tracer) (*IntegrationOutcome, bool) {
	if opts == nil || !opts.AllowHeuristics || opts.isNestedIntegrationRequest() || routeFramesOnStack(integrateExprPipelineFuncName) > 1 {
		return nil, false
	}
	parsed, errs := parser.Parse(expr)
	if len(errs) > 0 || parsed == nil {
		return nil, false
	}
	params := append([]string(nil), opts.Params...)
	if len(params) == 0 {
		params = extractSymbolicParams(parsed, variable)
	}
	candidates := sympowMobiusRun(parsed, variable, params)
	for i, candidate := range candidates {
		if i >= maxSympowCandidatesChecked {
			break
		}
		ver := verifyHypergeometricAnswerByComplexAD(expr, candidate, variable)
		if !ver.Certifies() {
			continue
		}
		if _, bad := radicalRelationDefect(candidate, variable, params); bad {
			continue
		}
		if !certifiesWithEulerRestored(expr, candidate, variable, opts.eulerAlias) {
			continue
		}
		reason := "Moebius substitution t = (a+b*x)/(e+f*x) (exact rational identities), the integrand's powers differing from the image's by locally " +
			"constant units kept as explicit ratios (Corless-Jeffrey, The Unwinding Number, Thm 1), the image integrated by Gauss 2F1 (NIST Handbook 15.5.1). " +
			"The answer was checked against the original integrand."
		return sfbpOutcome(expr, variable, opts, user, candidate, ver, "sympow-moebius", "Moebius Reduction of Linear Powers", reason), true
	}
	return nil, false
}

func sympowMobiusRun(parsed ast.Expr, variable string, params []string) (out []string) {
	defer func() {
		if r := recover(); r != nil {
			out = nil
		}
	}()
	normal := sfbpNormalForm(cloneExprAST(parsed), variable)
	factors := spFlatten(normal, false, nil)
	symbolic := 0
	for _, f := range factors {
		if f.exp != nil && containsVariable(f.base, variable) && !spIsIntegerExponent(f.exp) && !isRationalLiteralExpr(f.exp) {
			// A monomial base (c*x) with two binomial bases has an older Appell F1 route: not preempted.
			if _, _, isSum := spTwoTerms(f.base); !isSum {
				return nil
			}
			symbolic++
		}
	}
	// Exactly three symbolic bases: the family on which the exact core grinds without an answer (1.1.1.1 lines
	// 3149-3157, 1.1.1.2 lines 146-147). Two symbolic bases are answered by the post-failure chain, so that no
	// integrand an older route answers gets a different answer.
	if symbolic != 3 {
		return nil
	}
	return sympowMobiusCandidates(factors, variable, params)
}

// isRationalLiteralExpr reports a numeric rational (including a negated or divided literal).
func isRationalLiteralExpr(e ast.Expr) bool {
	switch n := e.(type) {
	case *ast.NumberLiteral:
		return true
	case *ast.UnaryExpr:
		return isRationalLiteralExpr(n.Expr)
	case *ast.BinaryExpr:
		return isRationalLiteralExpr(n.Left) && isRationalLiteralExpr(n.Right)
	}
	return false
}
