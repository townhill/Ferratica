package polynomial

// The Legendre image of the quartic route (see integrate_trig_elliptic_quartic.go) and the write-back.

import (
	"ferratica/ast"
)

func qNum(c ast.Expr) ast.Expr { return cloneExprAST(c) }

// imageT is T(theta) = qr sin(theta)/(1 + cos(theta)).
func quartImageT() ast.Expr {
	th := ast.NewVar(quartThetaVar)
	return ast.NewDiv(ast.NewMul(ast.NewVar(quartRhoSym), ast.NewCall("sin", th)), ast.NewAdd(sfbpOne(), ast.NewCall("cos", ast.NewVar(quartThetaVar))))
}

// quartModulus is m = (1 - kap)/2, kap = be qr^2/(2 ga).
func (q *quartData) modulus() ast.Expr {
	kap := ast.NewDiv(ast.NewMul(qNum(q.be), ast.NewPower(ast.NewVar(quartRhoSym), qInt(2))), ast.NewMul(qInt(2), qNum(q.ga)))
	return ast.NewDiv(ast.NewSub(sfbpOne(), kap), qInt(2))
}

func quartDelta2(m ast.Expr, theta ast.Expr) ast.Expr {
	return ast.NewSub(sfbpOne(), ast.NewMul(cloneExprAST(m), ast.NewPower(ast.NewCall("sin", cloneExprAST(theta)), qInt(2))))
}

// quartQImage is Q(T(theta)) = 4 qs^2 Delta^2/(1 + cos theta)^2.
func quartQImage(m ast.Expr) ast.Expr {
	th := ast.NewVar(quartThetaVar)
	den := ast.NewPower(ast.NewAdd(sfbpOne(), ast.NewCall("cos", cloneExprAST(th))), qInt(2))
	return ast.NewDiv(ast.NewMul(qInt(4), ast.NewMul(ast.NewPower(ast.NewVar(quartSqrtSym), qInt(2)), quartDelta2(m, th))), den)
}

// termR is R(t) for one term, with t replaced by T(theta).
func (q *quartData) termR(t quartTerm, m ast.Expr) ast.Expr {
	T := quartImageT()
	k := q.k
	qe := ast.NewPower(quartQImage(m), qInt((k+1)/2))
	var r ast.Expr
	if q.cClass {
		r = ast.NewMul(ast.NewMul(qInt(-1), ast.NewPower(ast.NewSub(sfbpOne(), ast.NewPower(cloneExprAST(T), qInt(2))), qInt((t.es-1)/2))),
			ast.NewPower(cloneExprAST(T), qInt(t.ec)))
	} else {
		one := ast.NewAdd(sfbpOne(), ast.NewPower(cloneExprAST(T), qInt(2)))
		r = ast.NewMul(ast.NewPower(cloneExprAST(T), qInt(t.es)), ast.NewPower(one, qInt(-(t.es+t.ec)/2-k-1)))
	}
	return ast.NewMul(ast.NewMul(qNum(t.coef), r), qe)
}

// imageIntegrand is sum_t (qr/(2 qs)) R_t(T)/Delta.
func (q *quartData) imageIntegrand(m ast.Expr) ast.Expr {
	var sum ast.Expr
	for _, t := range q.terms {
		r := q.termR(t, m)
		if sum == nil {
			sum = r
		} else {
			sum = ast.NewAdd(sum, r)
		}
	}
	th := ast.NewVar(quartThetaVar)
	pref := ast.NewDiv(ast.NewVar(quartRhoSym), ast.NewMul(qInt(2), ast.NewVar(quartSqrtSym)))
	return ast.NewDiv(ast.NewMul(pref, sum), ast.NewCall("sqrt", quartDelta2(m, th)))
}

// thetaExpr is 2 arctan(t/qr) with t = tan u or cos u.
func (q *quartData) thetaExpr() ast.Expr {
	var t ast.Expr
	if q.cClass {
		t = ast.NewCall("cos", cloneExprAST(q.arg))
	} else {
		t = ast.NewCall("tan", cloneExprAST(q.arg))
	}
	return ast.NewMul(qInt(2), ast.NewCall("arctan", ast.NewDiv(t, ast.NewVar(quartRhoSym))))
}

func (q *quartData) integrate(params []string, opts *IntegrateOptions) (string, bool) {
	pAST, ok := sfbpParse(computeDerivative(q.arg, q.variable))
	if !ok || containsVariable(pAST, q.variable) {
		return "", false
	}
	m := q.modulus()
	img := q.imageIntegrand(m)
	eparams := append(append([]string{}, params...), quartRhoSym, quartSqrtSym)
	ans, ok, _ := ellipticAnswerInMode(img, quartThetaVar, eparams, opts, ellipticModeSq)
	if !ok {
		return "", false
	}
	ansAST, ok := sfbpParse(ans)
	if !ok {
		return "", false
	}
	theta := q.thetaExpr()
	ansAST = substituteSymbolAST(ansAST, quartThetaVar, theta)
	eps := q.epsilon(m, theta)
	total := ast.Expr(ast.NewDiv(ast.NewMul(ast.NewPower(eps, qInt(q.k)), ansAST), pAST))
	rho := ast.NewPower(ast.NewDiv(qNum(q.ga), qNum(q.al)), ast.NewDiv(sfbpOne(), qInt(4)))
	total = substituteSymbolAST(total, quartRhoSym, rho)
	total = substituteSymbolAST(total, quartSqrtSym, ast.NewCall("sqrt", qNum(q.ga)))
	eng := &sfbpEngine{variable: q.variable, params: params, inner: sfbpMaxInner, memo: map[string]ast.Expr{}}
	return eng.display(total), true
}

// epsilon is the locally constant ratio of the user's radical to Y(theta).
func (q *quartData) epsilon(m, theta ast.Expr) ast.Expr {
	opc := ast.NewAdd(sfbpOne(), ast.NewCall("cos", cloneExprAST(theta)))
	den := ast.NewMul(ast.NewMul(qInt(2), ast.NewVar(quartSqrtSym)), ast.NewCall("sqrt", quartDelta2(m, theta)))
	num := ast.Expr(ast.NewMul(ast.NewCall("sqrt", cloneExprAST(q.base)), opc))
	if !q.cClass {
		tan2 := ast.NewPower(ast.NewCall("tan", cloneExprAST(q.arg)), qInt(2))
		num = ast.NewMul(num, ast.NewAdd(sfbpOne(), tan2))
	}
	return ast.NewDiv(num, den)
}
