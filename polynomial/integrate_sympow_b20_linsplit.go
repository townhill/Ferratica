package polynomial

// Linear numerator over a linear pole beside two symbolic linear powers (RUBI 1.1.1.2 line 135):
//
//	(A+B*x)*(c+d*x)^n*(e+f*x)^p/(a+b*x).
//
// The identity A+B*x = (B/b)*(a+b*x) + (A - a*B/b) (exact, b nonzero) splits the integrand into
//
//	(B/b)*(c+d*x)^n*(e+f*x)^p  +  (A - a*B/b)*(c+d*x)^n*(e+f*x)^p/(a+b*x),
//
// the first an Appell F1 product of two linear bases (appellF1BinomialProductCandidate, NIST Handbook 16.13.1
// and the shift of integrate_binomial_hypergeometric.go) and the second a product of three linear
// bases (appellF1ThreeLinearCandidate, integrate_appell_three_linear.go). The sum is certified against the
// ORIGINAL integrand by the caller.

import (
	"ferratica/ast"
)

func sympowLinearSplitCandidates(factors []spFactor, variable string, params []string) []string {
	eng := &sfbpEngine{variable: variable, params: params, inner: sfbpMaxInner, memo: map[string]ast.Expr{}}
	sp, ok := mobiusClassify(factors, variable, eng)
	if !ok || len(sp.sym) != 2 || len(sp.ints) != 2 {
		return nil
	}
	var num, pole = -1, -1
	for _, i := range sp.ints {
		k, okK := sfbpSmallInteger(factors[i].exponent())
		switch {
		case okK && k == 1 && num < 0:
			num = i
		case okK && k == -1 && pole < 0:
			pole = i
		}
	}
	if num < 0 || pole < 0 {
		return nil
	}
	bigA, bigB, okM := spLinearParts(factors[num].base, variable, eng)
	a, b, okL := spLinearParts(factors[pole].base, variable, eng)
	if !okM || !okL {
		return nil
	}
	product := ast.Expr(nil)
	for _, i := range sp.sym {
		term := ast.NewPower(cloneExprAST(factors[i].base), cloneExprAST(factors[i].exponent()))
		if product == nil {
			product = term
		} else {
			product = ast.NewMul(product, term)
		}
	}
	first, _, ok1 := appellF1BinomialProductCandidate(product, variable)
	second, ok2 := appellF1ThreeLinearCandidate(ast.NewDiv(cloneExprAST(product), cloneExprAST(factors[pole].base)), variable)
	if !ok1 || !ok2 {
		return nil
	}
	p1, ok := sfbpParse(first)
	p2, ok2p := sfbpParse(second)
	if !ok || !ok2p {
		return nil
	}
	cst := ast.Expr(sfbpOne())
	if sp.const_ != nil {
		cst = sp.const_
	}
	ratio := ast.NewDiv(cloneExprAST(bigB), cloneExprAST(b))
	rest := ast.NewSub(cloneExprAST(bigA), ast.NewMul(cloneExprAST(a), cloneExprAST(ratio)))
	total := ast.NewAdd(ast.NewMul(ratio, p1), ast.NewMul(rest, p2))
	return []string{formatExpr(ast.NewMul(cst, total))}
}
