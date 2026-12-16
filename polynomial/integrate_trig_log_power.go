package polynomial

// tan or cot of a + b*log(x) to a non-integer power (Ferratica-3pgle, RUBI 4.7.5):
//
//	tan(a+b*log(x))^p,   cot(a+2*log(x))^p.
//
// THEOREM. Let theta have theta' = beta/x (beta a nonzero constant) and X = exp(2*i*theta). Then
// X' = (2*i*beta/x) X, so K = X*x^(-n) with n = 2*i*beta is locally constant and X = K*x^n as values.
// Euler's formula (NIST Handbook 4.14.1-4.14.2) gives tan(theta) = i(1-X)/(1+X) and
// cot(theta) = -i(1+X)/(1-X). The ratio
//
//	U = (i(1-X)/(1+X))^p / ((1-X)^p (1+X)^(-p))
//
// has zero logarithmic derivative (both are p*(-X'/(1-X) - X'/(1+X))), so it is locally constant, and
// Lemma A of integrate_binomial_hypergeometric.go (NIST 16.13.1 differentiated termwise, formal in the
// exponent n, here complex) gives d/dx[x F1(1/n; -p, p; 1+1/n; K x^n, -K x^n)] = (1-K x^n)^p (1+K x^n)^(-p).
// Hence
//
//	int tan(theta)^p dx = U * x * F1(1/n; -p, p; 1+1/n; X, -X),
//	int cot(theta)^p dx = U' * x * F1(1/n; p, -p; 1+1/n; X, -X)   (U' the same ratio for -i(1+X)/(1-X)),
//
// with 1/n = -i/(2*beta). The answer is accepted only after the branch-aware complex-AD certificate
// against the ORIGINAL integrand (cmplxAppellF1Gamma1C evaluates F1 for the complex alpha). A
// POST-FAILURE fallback; anything else is "not handled".

import (
	"fmt"
	"math/big"
	"strings"

	"ferratica/ast"
	"ferratica/parser"
)

// tryIntegrateTrigLogPower returns the AppellF1 antiderivative of c*T(theta)^p, or ok=false.
func tryIntegrateTrigLogPower(expr ast.Expr, variable string) (string, bool) {
	// c * T(theta)^p
	var c ast.Expr = ast.NewNumberLiteral(big.NewRat(1, 1))
	var pow *ast.BinaryExpr
	for _, f := range flattenMulFactors(expr) {
		if !containsVariable(f, variable) {
			c = ast.NewMul(c, cloneExprAST(f))
			continue
		}
		bin, ok := f.(*ast.BinaryExpr)
		if !ok || bin.Op != ast.BinaryPow || pow != nil {
			return "", false
		}
		pow = bin
	}
	if pow == nil || containsVariable(pow.Right, variable) {
		return "", false
	}
	if lit, isLit := extractSimpleRationalLiteral(pow.Right); isLit && lit != nil && lit.IsInt() {
		return "", false
	}
	call, ok := pow.Left.(*ast.CallExpr)
	if !ok || call.Callee == nil || len(call.Args) != 1 {
		return "", false
	}
	name := strings.ToLower(call.Callee.Name)
	if name != "tan" && name != "cot" {
		return "", false
	}
	theta := call.Args[0]
	dText, err := DifferentiateString(strings.TrimSpace(formatExpr(theta)), variable)
	if err != nil {
		return "", false
	}
	deriv, err := parseStandaloneExpr(dText)
	if err != nil || deriv == nil {
		return "", false
	}
	// beta = theta'*x must be a nonzero constant, decided exactly over Q(params).
	params := extractSymbolicParams(expr, variable)
	bb := NewFieldBuilderWithParams(variable, params)
	betaRF, err := bb.BuildNormalized(ast.NewMul(deriv, ast.NewVariable(variable)))
	if err != nil || betaRF == nil || bb.Field == nil || len(bb.Field.Extensions) > 0 {
		return "", false
	}
	betaRF = betaRF.Simplify()
	if betaRF.IsZero() || polyHasVariable(betaRF.Num, variable) || polyHasVariable(betaRF.Den, variable) {
		return "", false
	}
	beta, err := parseStandaloneExpr(betaRF.String())
	if err != nil || beta == nil {
		return "", false
	}
	for _, name := range collectFreeParams(beta, variable) {
		known := false
		for _, pn := range params {
			if pn == name {
				known = true
			}
		}
		if !known {
			return "", false
		}
	}
	p := cloneExprAST(pow.Right)
	i := trigEulerImaginaryUnit
	X := func() ast.Expr {
		return ast.NewCall("exp", ast.NewMul(ast.NewMul(ast.NewNumberLiteral(big.NewRat(2, 1)), i()), cloneExprAST(theta)))
	}
	one := func() ast.Expr { return ast.NewNumberLiteral(big.NewRat(1, 1)) }
	// s = 1/n = -i/(2*beta)
	twoBeta := ast.Expr(ast.NewMul(ast.NewNumberLiteral(big.NewRat(2, 1)), cloneExprAST(beta)))
	if lit, isLit := extractNumericConstant(beta); isLit {
		twoBeta = ast.NewNumberLiteral(new(big.Rat).Mul(lit, big.NewRat(2, 1)))
	}
	s := ast.NewDiv(&ast.UnaryExpr{Op: ast.UnaryMinus, Expr: i()}, twoBeta)
	negP := &ast.UnaryExpr{Op: ast.UnaryMinus, Expr: cloneExprAST(p)}
	var base, unitDen ast.Expr
	var be, bp ast.Expr
	if name == "tan" {
		base = ast.NewDiv(ast.NewMul(i(), ast.NewSub(one(), X())), ast.NewAdd(one(), X()))
		unitDen = ast.NewDiv(ast.NewPower(ast.NewSub(one(), X()), cloneExprAST(p)), ast.NewPower(ast.NewAdd(one(), X()), cloneExprAST(p)))
		be, bp = negP, cloneExprAST(p)
	} else {
		base = ast.NewDiv(ast.NewMul(&ast.UnaryExpr{Op: ast.UnaryMinus, Expr: i()}, ast.NewAdd(one(), X())), ast.NewSub(one(), X()))
		unitDen = ast.NewDiv(ast.NewPower(ast.NewAdd(one(), X()), cloneExprAST(p)), ast.NewPower(ast.NewSub(one(), X()), cloneExprAST(p)))
		be, bp = cloneExprAST(p), negP
	}
	f1 := ast.NewCall("AppellF1", s, be, bp, ast.NewAdd(one(), cloneExprAST(s)), X(), &ast.UnaryExpr{Op: ast.UnaryMinus, Expr: X()})
	var lead ast.Expr = ast.NewVariable(variable)
	if lit, isLit := extractNumericConstant(c); !isLit || lit.Cmp(big.NewRat(1, 1)) != 0 {
		lead = ast.NewMul(c, lead)
	}
	answerAST := ast.NewMul(lead,
		ast.NewMul(ast.NewDiv(ast.NewPower(base, cloneExprAST(p)), unitDen), f1))
	answer := strings.TrimSpace(formatExpr(answerAST))
	if !verifyHypergeometricAnswerByComplexAD(strings.TrimSpace(formatExpr(expr)), answer, variable).Certifies() {
		return "", false
	}
	return answer, true
}

// trigLogPowerFallbackOutcome is the post-failure route of integrateExprPipeline.
func trigLogPowerFallbackOutcome(expr, variable string, failed *IntegrationOutcome, opts *IntegrateOptions, user Tracer) (*IntegrationOutcome, bool) {
	if opts != nil && opts.nestedWork {
		return nil, false
	}
	parsed, errs := parser.Parse(expr)
	if len(errs) > 0 || parsed == nil || !containsTrigCall(parsed) {
		return nil, false
	}
	answer, ok := tryIntegrateTrigLogPower(parsed, variable)
	if !ok {
		return nil, false
	}
	ver := verifyHypergeometricAnswerByComplexAD(expr, answer, variable)
	reason := "tan/cot of a + b*log(x) to a non-integer power: with X = exp(2*i*theta) = K*x^(2*i*b), K locally " +
		"constant, Euler's formula and Lemma A (NIST Handbook 16.13.1, formal in the complex exponent) give " +
		"x*AppellF1(-i/(2b); -p, p; 1-i/(2b); X, -X) times a locally constant ratio; certified by complex AD " +
		"(a special-function antiderivative, NOT a proof that no elementary antiderivative exists)."
	if failed != nil {
		reason += fmt.Sprintf(" Earlier routes returned status %q without an answer.", failed.Status)
	}
	var structured *StructuredTracer
	if opts != nil && opts.CollectTrace {
		structured = NewStructuredTracer(variable)
	}
	tracePushBoth(structured, user, "Post-Failure Trig-of-Log Power")
	traceAddStepBoth(structured, user, "Candidate", "Certified by branch-aware complex AD.", answer)
	appendServiceVerificationTrace(structured, ver)
	tracePopBoth(structured, user)
	result := &IntegrationOutcome{
		Expr:           expr,
		Variable:       variable,
		Status:         IntegrationStatusSuccess,
		Formatted:      answer,
		UsedHeuristics: true,
		Certificate: &IntegrationCertificate{
			Engine:       "service-postcore-special-function",
			Method:       "trig-log-power-appell-f1",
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
