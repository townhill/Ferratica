package polynomial

// The ODD chart of the three-radical case (RUBI 1.1.2.3 rows 103-113): the amplitude vanishes at x = 0.
//
// With u = x^2 and the radicand u*B_a*B_b*B_c (B_i = q_i (u - r_i)), send the roots r_a, r_b to t = +1, -1 and
// u = 0 to t = 0 by the MOEBIUS map (NIST 19.2.4-19.2.7 Legendre forms after 19.29)
//        t = u/(gamma u + delta),  gamma = (r_a + r_b)/(r_a - r_b),  delta = -2 r_a r_b/(r_a - r_b),
//        u = delta t/(1 - gamma t),   e2 = t(r_c) = r_c/(gamma r_c + delta).
// Then  u B_a B_b B_c = rho t (t-1)(t+1)(t - e2)/(1 - gamma t)^4  (rho constant), checked by the tests, and with
// t = sin(theta), theta = arcsin(t(x^2)):
//        f dx = R1(u) sqrt(B_a B_b B_c) dx,   F = U G(theta),   G' = g,
//        g(theta) = R1(M(t)) (1 - t^2) sqrt(t) sqrt(t - e2) / (2 t (1 - gamma t)^3),
//        U = x sqrt(B_a) sqrt(B_b) sqrt(B_c) (1 - gamma t)^2 / (sqrt(1 - t^2) sqrt(t) sqrt(t - e2)),
// U^2 = x^2 B_a B_b B_c (1-gamma t)^4/((1-t^2) t (t-e2)) is constant, so U is locally constant and F' = f
// pointwise. g is R(sin) sqrt(sin) sqrt(sin - e2): the class of tworadAnswerMetered (root 0 allowed).
// For parameters of one sign (all roots negative) u in [0, inf) maps to t in [0, 1/gamma) inside (-1, 1):
// the amplitude is REAL on the real axis, t(0) = 0, and F = U G is odd and continuous through x = 0.

import (
	"ferratica/ast"
)

type quadradOdd struct {
	t, gamma, delta, e2 ast.Expr // t is sin(theta) in the image
	third               int
	pair                [2]int
}

func quadradRoot(a quadradAtom) ast.Expr {
	return quadradFold(ast.NewDiv(ast.NewMul(quadradInt(-1), cloneExprAST(a.p)), cloneExprAST(a.q)))
}

func newQuadradOdd(d *quadradData, third int, t ast.Expr) *quadradOdd {
	var pr []int
	for i := range d.atoms {
		if i != third {
			pr = append(pr, i)
		}
	}
	ra, rb, rc := quadradRoot(d.atoms[pr[0]]), quadradRoot(d.atoms[pr[1]]), quadradRoot(d.atoms[third])
	diff := ast.NewSub(cloneExprAST(ra), cloneExprAST(rb))
	gamma := ast.NewDiv(ast.NewAdd(cloneExprAST(ra), cloneExprAST(rb)), cloneExprAST(diff))
	delta := ast.NewDiv(ast.NewMul(quadradInt(-2), ast.NewMul(cloneExprAST(ra), cloneExprAST(rb))), cloneExprAST(diff))
	e2 := ast.NewDiv(cloneExprAST(rc), ast.NewAdd(ast.NewMul(cloneExprAST(gamma), cloneExprAST(rc)), cloneExprAST(delta)))
	return &quadradOdd{t: t, gamma: gamma, delta: delta, e2: e2, third: third, pair: [2]int{pr[0], pr[1]}}
}

func (o *quadradOdd) oneMinusGammaT(t ast.Expr) ast.Expr {
	return ast.NewSub(sfbpOne(), ast.NewMul(cloneExprAST(o.gamma), cloneExprAST(t)))
}

// image is g(theta).
func (d *quadradData) oddImage(third int) ast.Expr {
	sinT := ast.NewCall("sin", ast.NewVar(quadradThetaVar))
	o := newQuadradOdd(d, third, sinT)
	den := o.oneMinusGammaT(sinT)
	// the bases as exact monic factors over (1 - gamma t)
	ra, rb, rc := quadradRoot(d.atoms[o.pair[0]]), quadradRoot(d.atoms[o.pair[1]]), quadradRoot(d.atoms[third])
	ba := ast.NewDiv(ast.NewMul(ast.NewMul(cloneExprAST(d.atoms[o.pair[0]].q), ra), ast.NewSub(cloneExprAST(sinT), sfbpOne())), cloneExprAST(den))
	bb := ast.NewDiv(ast.NewMul(ast.NewMul(quadradInt(-1), ast.NewMul(cloneExprAST(d.atoms[o.pair[1]].q), rb)), ast.NewAdd(cloneExprAST(sinT), sfbpOne())), cloneExprAST(den))
	bc := ast.NewDiv(ast.NewMul(ast.NewMul(cloneExprAST(d.atoms[third].q), ast.NewDiv(rc, cloneExprAST(o.e2))), ast.NewSub(cloneExprAST(sinT), cloneExprAST(o.e2))), cloneExprAST(den))
	f1 := quadradReplaceKey(d.f1, d.atoms[o.pair[0]].key, ba)
	f1 = quadradReplaceKey(f1, d.atoms[o.pair[1]].key, bb)
	f1 = quadradReplaceKey(f1, d.atoms[third].key, bc)
	uExpr := ast.NewDiv(ast.NewMul(cloneExprAST(o.delta), cloneExprAST(sinT)), cloneExprAST(den))
	r1 := substituteSymbolAST(f1, d.uName, uExpr)
	oneMinusT2 := ast.NewSub(sfbpOne(), ast.NewPower(cloneExprAST(sinT), quadradInt(2)))
	num := ast.NewMul(ast.NewMul(r1, oneMinusT2), ast.NewMul(ast.NewCall("sqrt", cloneExprAST(sinT)), ast.NewCall("sqrt", ast.NewSub(cloneExprAST(sinT), cloneExprAST(o.e2)))))
	g := ast.NewDiv(num, ast.NewMul(ast.NewMul(quadradInt(2), cloneExprAST(sinT)), ast.NewPower(cloneExprAST(den), quadradInt(3))))
	return quadradFold(g)
}

// oddWriteBack is U G(arcsin t) with t = x^2/(gamma x^2 + delta).
func (d *quadradData) oddWriteBack(ans string, third int, variable string, params []string) (string, bool) {
	ansAST, ok := sfbpParse(ans)
	if !ok {
		return "", false
	}
	x := ast.NewVar(variable)
	x2 := ast.NewPower(x, quadradInt(2))
	o := newQuadradOdd(d, third, nil)
	t := ast.NewDiv(cloneExprAST(x2), ast.NewAdd(ast.NewMul(cloneExprAST(o.gamma), cloneExprAST(x2)), cloneExprAST(o.delta)))
	cosT := ast.NewCall("sqrt", ast.NewSub(sfbpOne(), ast.NewPower(cloneExprAST(t), quadradInt(2))))
	ansAST = quadradReplaceTrig(ansAST, t, cosT)
	ansAST = substituteSymbolAST(ansAST, quadradThetaVar, ast.NewCall("arcsin", cloneExprAST(t)))
	rad := ast.Expr(cloneExprAST(x))
	for _, a := range d.atoms {
		b := ast.NewAdd(cloneExprAST(a.p), ast.NewMul(cloneExprAST(a.q), cloneExprAST(x2)))
		rad = ast.NewMul(rad, ast.NewCall("sqrt", b))
	}
	unit := ast.NewDiv(ast.NewMul(rad, ast.NewPower(o.oneMinusGammaT(t), quadradInt(2))),
		ast.NewMul(ast.NewMul(cosT, ast.NewCall("sqrt", cloneExprAST(t))), ast.NewCall("sqrt", ast.NewSub(cloneExprAST(t), cloneExprAST(o.e2)))))
	total := ast.Expr(ast.NewMul(unit, ansAST))
	for name, val := range d.consts {
		total = substituteSymbolAST(total, name, val)
	}
	eng := &sfbpEngine{variable: variable, params: params, inner: sfbpMaxInner, memo: map[string]ast.Expr{}}
	return eng.display(total), true
}
