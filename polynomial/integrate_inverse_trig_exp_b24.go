package polynomial

// theta = F(u) with u = k*exp(L(x)), L affine: RUBI 5.1.x arcsin(c*e^(a+b*x)), batch 24.
//
// On the principal branch sin(arcsin u) = u (NIST Handbook 4.23.1, a right inverse on all of C; likewise cos,
// tan, cot for arccos, arctan, arccot), so with theta = F(u) the call itself, u = U(theta). If u'/u = beta is a
// nonzero constant (u = k*exp(a+b*x): beta = b), then du = U'(theta) dtheta and
//
//	dx = du/(beta*u) = U'(theta)/(beta*U(theta)) dtheta
//
// (arcsin: cot(theta)/beta, arccos: -tan(theta)/beta). An integrand that depends on x ONLY through theta,
// f = g(theta), becomes g(theta)*U'(theta)/(beta*U(theta)) in theta alone: a polynomial in theta times a
// rational function of E = exp(i*theta) (NIST 4.14.1, 4.14.2), integrated by the polylogarithm ladder of
// integrate_exp_polylog.go (NIST 25.12.1, 25.12.2). For arcsin(c*e^(a+b*x)) the image is theta*cot(theta)/b, whose
// ladder answer is theta*log(1 - E^2) - i*Li2(E^2)/2 - i*theta^2/2 up to the constant. The answer is written back
// with theta = the user's call and is accepted only by the caller's check against the ORIGINAL integrand.

import (
	"strings"

	"ferratica/ast"
)

// inverseTrigExpChartAnswer is the route; the answer is unchecked (the caller checks it).
func inverseTrigExpChartAnswer(parsed ast.Expr, variable string, params []string) (ast.Expr, string, bool) {
	fam, call, ok := invTrigFindCall(parsed, variable)
	if !ok {
		return nil, "", false
	}
	family := invTrigFamilies[fam]
	if family == nil || family.hyperbolic {
		return nil, "", false
	}
	u := call.Args[0]
	dText, err := DifferentiateString(strings.TrimSpace(formatExpr(u)), variable)
	if err != nil {
		return nil, "", false
	}
	deriv, err := parseStandaloneExpr(dText)
	if err != nil || deriv == nil {
		return nil, "", false
	}
	bb := NewFieldBuilderWithParams(variable, params)
	betaRF, err := bb.BuildNormalized(ast.NewDiv(deriv, cloneExprAST(u)))
	if err != nil || betaRF == nil || bb.Field == nil || len(bb.Field.Extensions) > 0 {
		return nil, "", false
	}
	betaRF = betaRF.Simplify()
	if betaRF.IsZero() || polyHasVariable(betaRF.Num, variable) || polyHasVariable(betaRF.Den, variable) {
		return nil, "", false
	}
	beta, err := parseStandaloneExpr(betaRF.String())
	if err != nil || beta == nil {
		return nil, "", false
	}
	theta := freshVariableName("t", parsed)
	T := ast.NewVar(theta)
	g := substituteCallByKey(cloneExprAST(parsed), strings.TrimSpace(formatExpr(call)), T)
	if containsVariable(g, variable) {
		return nil, "", false // x occurs other than through theta
	}
	img := itsDistributePowers(ast.NewMul(g, ast.NewDiv(family.dforward(T), ast.NewMul(beta, family.forward(T)))))
	text, okA := expPolylogAnswer(img, theta)
	if !okA {
		return nil, "", false
	}
	hParsed, perr := parseStandaloneExpr(text)
	if perr != nil || hParsed == nil {
		return nil, "", false
	}
	return substituteSymbolAST(hParsed, theta, cloneExprAST(call)), strings.TrimSpace(formatExpr(img)), true
}

// substituteCallByKey replaces every subexpression whose text is key by repl.
func substituteCallByKey(e ast.Expr, key string, repl ast.Expr) ast.Expr {
	if strings.TrimSpace(formatExpr(e)) == key {
		return cloneExprAST(repl)
	}
	switch v := e.(type) {
	case *ast.BinaryExpr:
		return &ast.BinaryExpr{Op: v.Op, Left: substituteCallByKey(v.Left, key, repl), Right: substituteCallByKey(v.Right, key, repl)}
	case *ast.UnaryExpr:
		return &ast.UnaryExpr{Op: v.Op, Expr: substituteCallByKey(v.Expr, key, repl)}
	case *ast.CallExpr:
		args := make([]ast.Expr, len(v.Args))
		for i, a := range v.Args {
			args[i] = substituteCallByKey(a, key, repl)
		}
		return &ast.CallExpr{Callee: v.Callee, Args: args}
	}
	return cloneExprAST(e)
}
