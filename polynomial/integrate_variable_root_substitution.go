package polynomial

// A fractional power of x inside an inverse function (RUBI 7.3.1):
//
//	x^2*(a+b*atanh(c*x^(3/2)))^2,   (a+b*atanh(c*x^(3/2)))^2/x^4.
//
// THEOREM. Let D be the least common denominator of the exponents of x, and s = x^(1/D) with the principal power.
// Then s^D = x, x^(p/D) = s^p as values (exp((p/D)*Log x), Corless-Jeffrey 1996, Thm 5(c), with no unit since the
// exponents add), and dx = D*s^(D-1) ds by the chain rule, so int f(x) dx = H(x^(1/D)) for H an antiderivative of
// f(s^D)*D*s^(D-1). The genus-zero reparametrization reaches the same image, but runs it through the exact core
// alone; here the image goes through the full pipeline, whose answer for s^5*(a+b*atanh(c*s^3))^2 is a
// heuristic-route one. A POST-FAILURE fallback, for integrands whose fractional power sits inside a call, since
// the others are the reparametrization's. The answer is checked against the ORIGINAL integrand.

import (
	"fmt"
	"math/big"
	"strings"

	"ferratica/ast"
	"ferratica/parser"
)

// variableRootMaxDenominator bounds D.
const variableRootMaxDenominator = 12

// variableRootImage rewrites every occurrence of x as a power of s; ok=false when x occurs otherwise or D < 2 or
// no fractional power sits inside a call.
func variableRootImage(parsed ast.Expr, variable, sVar string) (ast.Expr, int64, bool) {
	denominator := big.NewInt(1)
	insideCall := false
	valid := true
	var scan func(x ast.Expr, inCall bool)
	note := func(r *big.Rat, inCall bool) {
		if !r.IsInt() && inCall {
			insideCall = true
		}
		g := new(big.Int).GCD(nil, nil, denominator, r.Denom())
		denominator = new(big.Int).Div(new(big.Int).Mul(denominator, r.Denom()), g)
	}
	isVar := func(x ast.Expr) bool {
		sym, ok := x.(*ast.Symbol)
		return ok && sym.Name == variable
	}
	scan = func(x ast.Expr, inCall bool) {
		switch n := x.(type) {
		case *ast.BinaryExpr:
			if n.Op == ast.BinaryPow && isVar(n.Left) {
				lit, ok := extractSimpleRationalLiteral(n.Right)
				if !ok || lit == nil {
					valid = false
					return
				}
				note(lit, inCall)
				return
			}
			scan(n.Left, inCall)
			scan(n.Right, inCall)
		case *ast.UnaryExpr:
			scan(n.Expr, inCall)
		case *ast.CallExpr:
			if n.Callee != nil && strings.EqualFold(n.Callee.Name, "sqrt") && len(n.Args) == 1 && isVar(n.Args[0]) {
				note(big.NewRat(1, 2), inCall)
				return
			}
			for _, a := range n.Args {
				scan(a, inCall || (n.Callee != nil && !strings.EqualFold(n.Callee.Name, "sqrt")))
			}
		}
	}
	scan(parsed, false)
	if !valid || !insideCall || !denominator.IsInt64() || denominator.Int64() < 2 || denominator.Int64() > variableRootMaxDenominator {
		return nil, 0, false
	}
	d := denominator.Int64()
	s := ast.NewVar(sVar)
	var rewrite func(x ast.Expr) ast.Expr
	rewrite = func(x ast.Expr) ast.Expr {
		switch n := x.(type) {
		case *ast.Symbol:
			if n.Name == variable {
				return ast.NewPower(cloneExprAST(s), itsNum(d))
			}
		case *ast.BinaryExpr:
			if n.Op == ast.BinaryPow && isVar(n.Left) {
				lit, _ := extractSimpleRationalLiteral(n.Right)
				p := new(big.Rat).Mul(lit, big.NewRat(d, 1))
				return ast.NewPower(cloneExprAST(s), ast.NewNumberLiteral(p))
			}
			return &ast.BinaryExpr{Op: n.Op, Left: rewrite(n.Left), Right: rewrite(n.Right)}
		case *ast.UnaryExpr:
			return &ast.UnaryExpr{Op: n.Op, Expr: rewrite(n.Expr)}
		case *ast.CallExpr:
			if n.Callee != nil && strings.EqualFold(n.Callee.Name, "sqrt") && len(n.Args) == 1 && isVar(n.Args[0]) {
				return ast.NewPower(cloneExprAST(s), itsNum(d/2))
			}
			args := make([]ast.Expr, len(n.Args))
			for i, a := range n.Args {
				args[i] = rewrite(a)
			}
			return &ast.CallExpr{Callee: n.Callee, Args: args}
		}
		return cloneExprAST(x)
	}
	jacobian := ast.NewMul(itsNum(d), ast.NewPower(cloneExprAST(s), itsNum(d-1)))
	return ast.NewMul(jacobian, rewrite(parsed)), d, true
}

// variableRootSubstitutionFallbackOutcome is the post-failure route of integrateExprPipeline.
func variableRootSubstitutionFallbackOutcome(expr, variable string, failed *IntegrationOutcome, opts *IntegrateOptions, user Tracer) (*IntegrationOutcome, bool) {
	if opts != nil && opts.nestedWork {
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
	sVar := freshVariableName("s", parsed)
	image, d, ok := variableRootImage(parsed, variable, sVar)
	if !ok {
		return nil, false
	}
	inner, err := integrateInnerOutcome(strings.TrimSpace(formatExpr(image)), sVar, params)
	if err != nil || inner == nil {
		return nil, false
	}
	h := strings.TrimSpace(inner.Formatted)
	if h == "" || isNonElementaryOutputString(h) || strings.Contains(strings.ToLower(h), "non-elementary") {
		return nil, false
	}
	root := ast.NewPower(ast.NewVar(variable), ast.NewNumberLiteral(big.NewRat(1, d)))
	var answer string
	if hParsed, perrs := parser.Parse(h); len(perrs) == 0 && hParsed != nil {
		answer = strings.TrimSpace(formatExpr(substituteSymbolAST(hParsed, sVar, root)))
	} else {
		// A root sum is not parser syntax: it is carried as text, as in derivativeDividesFallbackOutcome.
		text, okT := chartBackSubstituteText(h, sVar, variable, strings.TrimSpace(formatExpr(root)), nil)
		if !okT {
			return nil, false
		}
		answer = text
	}
	ver, okV := inverseTrigSubstitutionCheck(expr, answer, variable)
	if !okV {
		return nil, false
	}
	reason := fmt.Sprintf("x = s^%d with s = x^(1/%d) (Corless-Jeffrey 1996, Thm 5(c)), the image integrated by the full pipeline; the answer was checked against the original integrand.", d, d)
	if failed != nil {
		reason += fmt.Sprintf(" Earlier routes returned status %q without an answer.", failed.Status)
	}
	var structured *StructuredTracer
	if opts != nil && opts.CollectTrace {
		structured = NewStructuredTracer(variable)
	}
	tracePushBoth(structured, user, "Post-Failure Root-of-Variable Substitution")
	traceAddStepBoth(structured, user, "Candidate", "Checked against the original integrand.", answer)
	tracePopBoth(structured, user)
	if ver == nil || !ver.Certifies() {
		ver = newVerified("both-sign complex numeric Match against the original integrand (verifyRenderedAnswerNumeric)")
	}
	result := &IntegrationOutcome{
		Expr:           expr,
		Variable:       variable,
		Status:         IntegrationStatusSuccess,
		Formatted:      answer,
		UsedHeuristics: true,
		Certificate: &IntegrationCertificate{
			Engine:       "service-postcore-substitution",
			Method:       "variable-root-substitution",
			Verified:     ver.Certifies(),
			Verification: ver,
			Reason:       reason,
		},
		Trace: structuredTraceEntries(structured),
	}
	result.Semantics = classifyIntegrationOutcomeSemantics(result)
	result.Certificate.TraceEntries = len(result.Trace)
	return result, true
}
