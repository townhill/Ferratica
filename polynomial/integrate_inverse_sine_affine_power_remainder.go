package polynomial

// The by-parts remainder of (d+e*x)^m*(a+b*arcsin(c*x)) with a symbolic m (RUBI 5.1.4, batch 15;
// Ferratica-f9379):
//
//	K * w^p / sqrt(1 - u^2) * D(u),   w = e1*x + d1 and u = c1*x + c0 affine, p not a rational number.
//
// CHANGE OF VARIABLE. With t = w, x = (t - d1)/e1 and dx = dt/e1 (chain rule), and u is affine in t.
//
// UNIT. kappa = sqrt(1-u)*sqrt(1+u)/sqrt(1-u^2) has kappa^2 = 1, so it is locally constant (the unwinding
// factor of Corless-Jeffrey 1996, Thm 5 p.31), and 1/sqrt(1-u^2) = kappa/(sqrt(1-u)*sqrt(1+u)) identically.
// kappa is kept in the answer, as RUBI keeps sqrt(1-c*(d+e*x)/(c*d-e))*sqrt(1-c*(d+e*x)/(c*d+e))/sqrt(1-c^2*x^2).
//
// The image t^p/(sqrt(1-u(t))*sqrt(1+u(t))) is a power of t times two powers of linear factors, whose
// antiderivative is the Appell F1 function of integrate_binomial_hypergeometric.go (the lemma derived from NIST
// Handbook 16.13.1, with n = 1), certified there against the image. The by-parts route checks the assembled
// answer against the original integrand; a decline here is "not handled".

import (
	"math/big"
	"strings"

	"ferratica/ast"
)

// inverseSineAffinePowerRemainder is the integral of sign * g / sqrt(1-u^2) * D(u) for g = K*w^p as above,
// or ok=false outside that shape. sign is +1 for arcsin and -1 for arccos.
func inverseSineAffinePowerRemainder(g, u ast.Expr, sign int64, variable string) (string, bool) {
	shape := &spsShape{}
	if !spsCollect(g, false, variable, shape) || shape.base == nil || shape.arg != nil {
		return "", false
	}
	if _, numeric := evalNumericRationalConstant(shape.exponent); numeric {
		return "", false
	}
	e1, d1, ok := invTrigAffine(shape.base, variable)
	if !ok {
		return "", false
	}
	c1, _, ok := invTrigAffine(u, variable)
	if !ok {
		return "", false
	}
	// u as a function of t = w, with t written as the variable.
	t := ast.NewVar(variable)
	xOfT := egDiv(egSub(t, spsOrZero(d1)), cloneExprAST(e1))
	uOfT := substituteSymbolAST(cloneExprAST(u), variable, xOfT)
	one := func() ast.Expr { return egNum(1) }
	half := egRat(big.NewRat(1, 2))
	image := egDiv(ast.NewPower(ast.NewVar(variable), cloneExprAST(shape.exponent)),
		egMul(ast.NewPower(egSub(one(), cloneExprAST(uOfT)), cloneExprAST(half)),
			ast.NewPower(egAdd(one(), cloneExprAST(uOfT)), cloneExprAST(half))))
	outcome, ok := appellF1FallbackOutcome(sfbpKey(image), variable, nil, nil, nil)
	if !ok || outcome == nil || outcome.Status != IntegrationStatusSuccess || strings.TrimSpace(outcome.Formatted) == "" {
		return "", false
	}
	inT, ok := sfbpParse(strings.TrimSpace(outcome.Formatted))
	if !ok {
		return "", false
	}
	back := substituteSymbolAST(inT, variable, cloneExprAST(shape.base))
	kappa := egDiv(
		egMul(egCall("sqrt", egSub(one(), cloneExprAST(u))), egCall("sqrt", egAdd(one(), cloneExprAST(u)))),
		egCall("sqrt", egSub(one(), ast.NewPower(cloneExprAST(u), egNum(2)))))
	// K * D(u)/e1 * kappa * (the Appell answer at t = w).
	answer := egMul(egMul(egDiv(egMul(egNum(sign), cloneExprAST(c1)), cloneExprAST(e1)), kappa), back)
	if shape.constant != nil {
		answer = egMul(shape.constant, answer)
	}
	return sfbpKey(answer), true
}
