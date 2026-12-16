package polynomial

// The image U^(-1) * (a + b*U^n)^p of the sine chart of cot(u)*(a+b*sin(u)^n)^p (RUBI 4.1.5), integrated in U.
//
// With w = a + b*U^n the substitution v = U^n gives dU/U = dv/(n v) and v = (w-a)/b, so
//
//	int U^(-1) (a+b*U^n)^p dU = (1/n) int w^p/(w - a) dw = -(a+b*U^n)^(p+1)/(n*a*(p+1)) * 2F1(p+1, 1; p+2; (a+b*U^n)/a),
//
// because d/dw [ -w^(p+1)/(a (p+1)) 2F1(p+1, 1; p+2; w/a) ] = w^p/(w - a): the termwise telescoping
// d/dz [z^s/s 2F1(s, 1; s+1; z)] = z^(s-1)/(1-z) of NIST Handbook 15.2.1, 15.4.6 with z = w/a (the same
// identity as integrate_log_parts_general.go, root form). Principal powers throughout: D(w^(p+1)) =
// (p+1) w^p D w holds for every branch. The certificate of the caller checks the whole answer.

import (
	"math/big"

	"ferratica/ast"
)

// delegatedInverseBinomial reads image = U^(-1) * (d + e*U^k)^q and returns the primitive above, or false.
func delegatedInverseBinomial(image ast.Expr, uName string) (ast.Expr, bool) {
	var base, exp ast.Expr
	monoExp := newExpForm(nil)
	for _, f := range flattenMulFactors(image) {
		if !exprDependsOnVariable(f, uName) {
			if one, isRat := evalNumericRationalConstant(f); isRat && one.Cmp(big.NewRat(1, 1)) == 0 {
				continue
			}
			return nil, false
		}
		if isSymbolNamed(f, uName) {
			monoExp = monoExp.plusConst(big.NewRat(1, 1))
			continue
		}
		pow, ok := f.(*ast.BinaryExpr)
		if !ok || pow.Op != ast.BinaryPow || exprDependsOnVariable(pow.Right, uName) {
			return nil, false
		}
		if isSymbolNamed(pow.Left, uName) {
			e, okE := parseExpForm(pow.Right)
			if !okE {
				return nil, false
			}
			monoExp = monoExp.plus(e)
			continue
		}
		if base != nil {
			return nil, false
		}
		base, exp = pow.Left, pow.Right
	}
	if c, isConst := monoExp.constant(); base == nil || !isConst || c.Cmp(big.NewRat(-1, 1)) != 0 {
		return nil, false
	}
	b, ok := lpgParseBinomial(base, exp, uName)
	if !ok || !b.isX {
		return nil, false
	}
	p1 := ast.NewAdd(cloneExprAST(exp), lpgLit(1))
	w := ast.NewAdd(cloneExprAST(b.d), ast.NewMul(cloneExprAST(b.e), ast.NewPower(ast.NewVar(uName), b.k.expr())))
	f2 := ast.NewCall("Hypergeometric2F1", cloneExprAST(p1), lpgLit(1), ast.NewAdd(cloneExprAST(exp), lpgLit(2)),
		ast.NewDiv(cloneExprAST(w), cloneExprAST(b.d)))
	den := ast.NewMul(ast.NewMul(b.k.expr(), cloneExprAST(b.d)), cloneExprAST(p1))
	return negateExprAST(ast.NewDiv(ast.NewMul(ast.NewPower(cloneExprAST(w), cloneExprAST(p1)), f2), den)), true
}
