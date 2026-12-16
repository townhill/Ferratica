package polynomial

// A quadratic pole times a binomial power: 1/((c+d*x+e*x^2)*sqrt(a+b*x^4)) (RUBI 1.1.3.x batch 21, line 225).
//
// THE MATH. With s^2 = d^2 - 4*c*e and r1,2 = (-d +- s)/(2*e) the roots of c+d*x+e*x^2 = e*(x-r1)*(x-r2), the partial
// fraction identity (exact, e(r1-r2) = s)
//
//	1/(c+d*x+e*x^2) = (1/s) * (1/(x-r1) - 1/(x-r2))
//
// writes the integrand as (1/s) times a difference of two linear poles times the binomial power. Each pole term
// (x-r)^(-1)*(a+b*x^n)^p is the linear-pole-times-binomial product of binomialRationalCofactorCandidates (the geometric
// sum (x-r)*C(x) = x^n - r^n turns the pole into a binomial in x^n; Appell F1, NIST Handbook 16.13.1 termwise) with the
// ALGEBRAIC constant r in the role of the free parameter. Every pole term is certified against itself and the assembled
// sum is certified against the ORIGINAL integrand by the caller; a decline is "not handled", never a verdict.

import (
	"math/big"

	"ferratica/ast"
)

// quadraticPoleCarrierCandidates answers a product with one quadratic denominator factor (to the power -1) and the other
// factors x-free or a single binomial power, through the two linear poles of the quadratic.
func quadraticPoleCarrierCandidates(parsed ast.Expr, variable string, params []string) []string {
	normal := sfbpNormalForm(cloneExprAST(parsed), variable)
	factors := spFlatten(normal, false, nil)
	eng := &sfbpEngine{variable: variable, params: params, inner: sfbpMaxInner, memo: map[string]ast.Expr{}}
	qi := -1
	var coeffs []ast.Expr
	for i, f := range factors {
		if !containsVariable(f.base, variable) {
			continue
		}
		if k, ok := sfbpSmallInteger(f.exponent()); ok && k == -1 {
			if cs, deg, okC := sharedFactorCoefficients(f.base, variable, eng); okC && deg == 2 && !sfbpIsZero(cs[2]) && !sfbpIsZero(cs[0]) {
				if qi >= 0 {
					return nil
				}
				qi, coeffs = i, cs
			}
		}
	}
	if qi < 0 {
		return nil
	}
	var rest []ast.Expr
	for i, f := range factors {
		if i == qi {
			continue
		}
		if f.exp != nil {
			rest = append(rest, ast.NewPower(cloneExprAST(f.base), cloneExprAST(f.exp)))
		} else {
			rest = append(rest, cloneExprAST(f.base))
		}
	}
	c0, d, e := coeffs[0], coeffs[1], coeffs[2]
	s := ast.NewCall("sqrt", eng.tidy(ast.NewSub(ast.NewPower(cloneExprAST(d), ast.NewInteger(big.NewInt(2))),
		ast.NewMul(ast.NewInteger(big.NewInt(4)), ast.NewMul(cloneExprAST(c0), cloneExprAST(e))))))
	twoE := ast.NewMul(ast.NewInteger(big.NewInt(2)), cloneExprAST(e))
	negD := &ast.UnaryExpr{Op: ast.UnaryMinus, Expr: cloneExprAST(d)}
	roots := []ast.Expr{
		ast.NewDiv(ast.NewAdd(cloneExprAST(negD), cloneExprAST(s)), cloneExprAST(twoE)),
		ast.NewDiv(ast.NewSub(cloneExprAST(negD), cloneExprAST(s)), cloneExprAST(twoE)),
	}
	var pieces []string
	for j, r := range roots {
		term := buildMulFromFactors(append(append([]ast.Expr{}, cloneExprAST(sfbpOne())), cloneExprAST(buildMulFromFactors(rest))))
		term = ast.NewDiv(term, ast.NewSub(ast.NewVar(variable), cloneExprAST(r)))
		text := sfbpKey(term)
		found := ""
		for _, cand := range binomialRationalCofactorCandidates(term, variable, params) {
			if verifyHypergeometricAnswerByComplexAD(text, cand, variable).Certifies() {
				found = cand
				break
			}
		}
		if found == "" {
			return nil
		}
		if j == 1 {
			found = "-(" + found + ")"
		}
		pieces = append(pieces, "("+found+")")
	}
	return []string{"(" + pieces[0] + "+" + pieces[1] + ")/(" + sfbpKey(s) + ")"}
}
