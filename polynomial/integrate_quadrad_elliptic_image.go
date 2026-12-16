package polynomial

// The theta-image of the quadratic-radical route (see integrate_quadrad_elliptic.go) and the write-back.

import (
	"os"

	"ferratica/ast"
)

const quadradThetaVar = "qdth"

// quadradImage is g(theta) = -(1/2) (1 + sin theta) R1(u) prod_{i != pair} sqrt(B_i(u)), u = s (sin theta - 1),
// s = p/(2 q) of the paired atom.
func (d *quadradData) image(pair int) ast.Expr {
	pa := d.atoms[pair]
	s := ast.NewDiv(cloneExprAST(pa.p), ast.NewMul(quadradInt(2), cloneExprAST(pa.q)))
	sinT := ast.NewCall("sin", ast.NewVar(quadradThetaVar))
	uExpr := ast.NewMul(s, ast.NewSub(sinT, sfbpOne()))
	// B_pair(u(t)) = (p/2)(1 + t) exactly: written so, the pole of B_pair^(-m) cancels against (1 + sin) by
	// plain monic arithmetic instead of through the symbolic coefficient s.
	pairB := ast.NewMul(ast.NewDiv(cloneExprAST(pa.p), quadradInt(2)), ast.NewAdd(sfbpOne(), cloneExprAST(sinT)))
	r1 := substituteSymbolAST(quadradReplaceKey(d.f1, pa.key, pairB), d.uName, uExpr)
	g := ast.Expr(ast.NewMul(ast.NewDiv(quadradInt(-1), quadradInt(2)),
		ast.NewMul(ast.NewAdd(sfbpOne(), cloneExprAST(sinT)), r1)))
	for i, a := range d.atoms {
		if i == pair {
			continue
		}
		base := ast.NewAdd(cloneExprAST(a.p), ast.NewMul(cloneExprAST(a.q), cloneExprAST(uExpr)))
		g = ast.NewMul(g, ast.NewCall("sqrt", base))
	}
	return quadradFold(g)
}

// quadradAnswers returns the candidate answers (in the user's variable) for one pairing.
func quadradAnswers(d *quadradData, chart int, variable string, params []string, opts *IntegrateOptions) (out []string) {
	defer func() {
		if r := recover(); r != nil {
			if os.Getenv("BL_PREEXACT_DECISIONS") != "" {
				println("quadrad-elliptic panic")
			}
			out = nil
		}
	}()
	// three radicals: charts 0..2 are the odd charts (third = chart), 3..5 the pair charts (pair = chart - 3)
	odd := len(d.atoms) == 3 && chart < 3
	pair := chart
	var img ast.Expr
	if odd {
		img = d.oddImage(chart)
	} else {
		if len(d.atoms) == 3 {
			pair = chart - 3
		}
		img = d.image(pair)
	}
	eparams := append([]string(nil), params...)
	for name := range d.consts {
		eparams = append(eparams, name)
	}
	var raw []string
	if len(d.atoms) == 2 {
		if ans, ok, _ := ellipticAnswerInMode(img, quadradThetaVar, eparams, opts, ellipticModeSin); ok {
			raw = append(raw, ans)
		}
	} else {
		for assignment := 0; assignment < tworadAssignments; assignment++ {
			ans, ok, exhausted := tworadAnswerMetered(img, quadradThetaVar, eparams, opts, assignment, "sin")
			if exhausted {
				break
			}
			if ok {
				raw = append(raw, ans)
			}
		}
	}
	for _, ans := range raw {
		var text string
		var ok bool
		if odd {
			text, ok = d.oddWriteBack(ans, chart, variable, params)
		} else {
			text, ok = d.writeBack(ans, pair, variable, params)
		}
		if ok {
			out = append(out, text)
		}
	}
	return out
}

// writeBack is  x sqrt(B_1)/sqrt(1 - t^2) * G(arcsin t),  t = 1 + 2 q x^2/p.
func (d *quadradData) writeBack(ans string, pair int, variable string, params []string) (string, bool) {
	ansAST, ok := sfbpParse(ans)
	if !ok {
		return "", false
	}
	pa := d.atoms[pair]
	x := ast.NewVar(variable)
	x2 := ast.NewPower(x, quadradInt(2))
	t := ast.NewAdd(sfbpOne(), ast.NewDiv(ast.NewMul(ast.NewMul(quadradInt(2), cloneExprAST(pa.q)), x2), cloneExprAST(pa.p)))
	theta := ast.NewCall("arcsin", cloneExprAST(t))
	// sin(arcsin t) = t and cos(arcsin t) = sqrt(1 - t^2) (principal, real part >= 0) hold everywhere.
	cosT := ast.NewCall("sqrt", ast.NewSub(sfbpOne(), ast.NewPower(cloneExprAST(t), quadradInt(2))))
	ansAST = quadradReplaceTrig(ansAST, t, cosT)
	ansAST = substituteSymbolAST(ansAST, quadradThetaVar, theta)
	b1 := ast.NewAdd(cloneExprAST(pa.p), ast.NewMul(cloneExprAST(pa.q), cloneExprAST(x2)))
	pref := ast.NewDiv(ast.NewMul(cloneExprAST(x), ast.NewCall("sqrt", b1)), cosT)
	total := ast.Expr(ast.NewMul(pref, ansAST))
	for name, val := range d.consts {
		total = substituteSymbolAST(total, name, val)
	}
	eng := &sfbpEngine{variable: variable, params: params, inner: sfbpMaxInner, memo: map[string]ast.Expr{}}
	return eng.display(total), true
}

// quadradReplaceTrig replaces sin(theta) by t and cos(theta) by cosT (the theta symbol of the image).
func quadradReplaceTrig(e ast.Expr, t, cosT ast.Expr) ast.Expr {
	switch n := e.(type) {
	case *ast.CallExpr:
		if n.Callee != nil && len(n.Args) == 1 {
			if a, ok := n.Args[0].(*ast.Symbol); ok && a.Name == quadradThetaVar {
				switch n.Callee.Name {
				case "sin":
					return cloneExprAST(t)
				case "cos":
					return cloneExprAST(cosT)
				}
			}
		}
		args := make([]ast.Expr, len(n.Args))
		for i, a := range n.Args {
			args[i] = quadradReplaceTrig(a, t, cosT)
		}
		return &ast.CallExpr{Callee: n.Callee, Args: args}
	case *ast.BinaryExpr:
		return &ast.BinaryExpr{Op: n.Op, Left: quadradReplaceTrig(n.Left, t, cosT), Right: quadradReplaceTrig(n.Right, t, cosT)}
	case *ast.UnaryExpr:
		return &ast.UnaryExpr{Op: n.Op, Expr: quadradReplaceTrig(n.Expr, t, cosT)}
	}
	return e
}
