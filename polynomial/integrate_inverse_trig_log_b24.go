package polynomial

// R(x, theta)*log(G(x)) with theta = arcsin(c*x) etc., by parts INSIDE the theta-image (RUBI batch 24, 5.1.x/5.2.x
//
//	(a+b*arcsin(c*x))^j*log(h*(f+g*x)^m)/sqrt(1-c^2*x^2),   j = 1, 2, 3, and arccos).
//
// The substitution of integrate_inverse_trig_substitution.go turns R dx into the image h(theta) dtheta
// (h = (a+b*theta)^j/c here), and the log argument is a function of x = X(theta) alone, so with
// Q(theta) = int h dtheta (a polynomial in theta, by the trigonometric linearization of integrateImage)
//
//	int R*log(G) dx = Q(theta)*log(G) - int Q(theta) * (G'/G)(X(theta)) * X'(theta) dtheta       (by parts, exact on every branch
//
// because D log G = G'/G is the same on every branch: Corless-Jeffrey, The Unwinding Number, eq. (5)). With G a
// power product (lpbpLogDerivative: constants, linear factors, powers with x-free exponents) the remainder is
// Q(theta) times a rational function of sin(theta), cos(theta): a polynomial in theta times a rational function of
// E = exp(i*theta) (NIST Handbook 4.14.1, 4.14.2), integrated by the ladder (NIST 25.12.1, 25.12.2) of
// integrate_inverse_trig_polylog_b24.go. The answer is accepted only by the caller's check against the ORIGINAL
// integrand; a decline is "not handled", never a verdict.

import (
	"math/big"
	"strings"

	"ferratica/ast"
	"ferratica/parser"
)

// inverseTrigLogByPartsAnswer returns the answer (unchecked) and the image text, or ok=false.
func inverseTrigLogByPartsAnswer(parsed ast.Expr, variable string, params []string) (ast.Expr, string, bool) {
	coef, facs, order, ok := itsFactors(parsed)
	if !ok {
		return nil, "", false
	}
	var logG, logCall ast.Expr
	var logKey string
	rest := ast.Expr(ast.NewNumberLiteral(coef))
	for _, key := range order {
		f := facs[key]
		if call, isCall := f.base.(*ast.CallExpr); isCall && call.Callee != nil && strings.EqualFold(call.Callee.Name, "log") &&
			len(call.Args) == 1 && f.exp.Cmp(big.NewRat(1, 1)) == 0 && logG == nil && containsVariable(call.Args[0], variable) {
			if _, _, hasInv := invTrigFindCall(call.Args[0], variable); !hasInv {
				logG, logKey, logCall = call.Args[0], key, call
				continue
			}
		}
		rest = ast.NewMul(rest, ast.NewPower(cloneExprAST(f.base), ast.NewNumberLiteral(new(big.Rat).Set(f.exp))))
	}
	if logG == nil || logKey == "" {
		return nil, "", false
	}
	dlog, ok := lpbpLogDerivative(logG, variable)
	if !ok || len(dlog) == 0 {
		return nil, "", false
	}
	s, ok := newInvTrigSubstitution(rest, variable)
	if !ok || s.family.hyperbolic {
		return nil, "", false
	}
	img, ok := s.image(rest, params)
	if !ok {
		return nil, "", false
	}
	qText, ok := s.integrateImage(img, params)
	if !ok {
		return nil, "", false
	}
	Q, err := parseStandaloneExpr(qText)
	if err != nil || Q == nil {
		return nil, "", false
	}
	// d/dtheta log(G(X(theta))) = sum_i dlog_i(X(theta)) * X'(theta); X' = dforward/alpha.
	var dsum ast.Expr
	for _, d := range dlog {
		dsum = sfbpAdd(dsum, substituteSymbolAST(cloneExprAST(d), variable, s.xOfTheta()))
	}
	jac := ast.NewDiv(s.family.dforward(ast.NewVar(s.theta)), cloneExprAST(s.alpha))
	remainder := itsDistributePowers(ast.NewMul(ast.NewMul(cloneExprAST(Q), dsum), jac))
	hText, okH := s.polylogOfProduct(remainder, params)
	if !okH {
		return nil, "", false
	}
	hParsed, perrs := parser.Parse(hText)
	if len(perrs) > 0 || hParsed == nil {
		return nil, "", false
	}
	// Q*log(G) - H, both written back through theta = the call.
	answer := ast.NewSub(ast.NewMul(cloneExprAST(Q), cloneExprAST(logCall)), hParsed)
	back, ok := s.backSubstitute(answer)
	if !ok {
		return nil, "", false
	}
	return back, strings.TrimSpace(formatExpr(remainder)), true
}
