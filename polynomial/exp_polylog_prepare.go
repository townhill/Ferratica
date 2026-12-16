package polynomial

// Preparation steps of the exponential-polylogarithm route (integrate_exp_polylog.go): the square-root
// collapse sqrt(a +- a*sin u) = kappa*s and the monomial substitution t = x^n.

import (
	"math/big"

	"ferratica/ast"
)

// epRadicalParts reads R = alpha + beta*trig(u) (one circular call of u, x-free alpha and beta).
func epRadicalParts(ctx *epCtx, r ast.Expr, variable string) (alpha, beta epK, name string, u ast.Expr, ok bool) {
	type sterm struct {
		sign int
		e    ast.Expr
	}
	var terms []sterm
	var flat func(e ast.Expr, sign int)
	flat = func(e ast.Expr, sign int) {
		if b, isB := e.(*ast.BinaryExpr); isB && (b.Op == ast.BinaryAdd || b.Op == ast.BinarySub) {
			flat(b.Left, sign)
			if b.Op == ast.BinarySub {
				flat(b.Right, -sign)
			} else {
				flat(b.Right, sign)
			}
			return
		}
		if un, isU := e.(*ast.UnaryExpr); isU && un.Op == ast.UnaryMinus {
			flat(un.Expr, -sign)
			return
		}
		terms = append(terms, sterm{sign, e})
	}
	flat(r, 1)
	alpha, beta = epZeroK(), epZeroK()
	seen := false
	for _, t := range terms {
		if !containsVariable(t.e, variable) {
			v := ctx.fromAST(t.e)
			if t.sign < 0 {
				v = epNeg(v)
			}
			alpha = epAdd(alpha, v)
			continue
		}
		var num, den []ast.Expr
		epFlattenMul(t.e, &num, &den)
		coef := epIntK(int64(t.sign))
		var call *ast.CallExpr
		for _, f := range num {
			if !containsVariable(f, variable) {
				coef = ctx.epMul(coef, ctx.fromAST(f))
			} else if nm, c := epCallName(f); (nm == "sin" || nm == "cos") && len(c.Args) == 1 && call == nil {
				call = c
			} else {
				return alpha, beta, "", nil, false
			}
		}
		for _, f := range den {
			if containsVariable(f, variable) {
				return alpha, beta, "", nil, false
			}
			coef = ctx.epDiv(coef, ctx.fromAST(f))
		}
		if call == nil || seen {
			return alpha, beta, "", nil, false
		}
		seen = true
		beta = coef
		name = call.Callee.Name
		u = call.Args[0]
	}
	return alpha, beta, name, u, seen
}

const epKappaName = "epkappa"

// epPrepare replaces the one radical R^(n+1/2), R = a +- a*sin u or a +- a*cos u, by the node value kappa*(2a*s^2)^n*s with a constant symbol epkappa, and
// returns kappa = sqrt(R)/s (locally constant) for the final substitution.
func epPrepare(expr ast.Expr, variable string) (ast.Expr, ast.Expr, bool) {
	var found *ast.BinaryExpr
	var rad ast.Expr
	var q *big.Rat
	count := 0
	var walk func(e ast.Expr) ast.Expr
	walk = func(e ast.Expr) ast.Expr { return e }
	var scan func(e ast.Expr)
	scan = func(e ast.Expr) {
		switch n := e.(type) {
		case *ast.BinaryExpr:
			if n.Op == ast.BinaryPow && containsVariable(n.Left, variable) {
				if lv, ok := epLitRat(n.Right); ok && !lv.IsInt() && lv.Denom().Cmp(big.NewInt(2)) == 0 {
					found, rad, q = n, n.Left, lv
					count++
					return
				}
			}
			scan(n.Left)
			scan(n.Right)
		case *ast.UnaryExpr:
			scan(n.Expr)
		case *ast.CallExpr:
			if nm, _ := epCallName(n); nm == "sqrt" && len(n.Args) == 1 && containsVariable(n.Args[0], variable) {
				found, rad, q = nil, n.Args[0], big.NewRat(1, 2)
				count++
				return
			}
			for _, a := range n.Args {
				scan(a)
			}
		}
	}
	_ = walk
	scan(expr)
	if count == 0 {
		return expr, nil, true
	}
	if count != 1 {
		epFail("several radicals")
	}
	_ = found
	ctx := newEPCtx()
	alpha, beta, name, u, ok := epRadicalParts(ctx, rad, variable)
	if !ok {
		epFail("radicand shape")
	}
	var sExpr ast.Expr
	half := ast.NewDiv(cloneExprAST(u), ast.NewNumberLiteral(big.NewRat(2, 1)))
	quarterPi := ast.NewDiv(ast.NewVar("pi"), ast.NewNumberLiteral(big.NewRat(4, 1)))
	switch {
	case name == "sin" && epEqual(alpha, beta):
		sExpr = ast.NewCall("sin", ast.NewAdd(half, quarterPi))
	case name == "sin" && epEqual(alpha, epNeg(beta)):
		sExpr = ast.NewCall("cos", ast.NewAdd(half, quarterPi))
	case name == "cos" && epEqual(alpha, beta):
		sExpr = ast.NewCall("cos", half)
	case name == "cos" && epEqual(alpha, epNeg(beta)):
		sExpr = ast.NewCall("sin", half)
	default:
		epFail("radicand is not a perfect square")
	}
	c0 := ctx.toAST(ctx.epMul(epIntK(2), alpha))
	n := new(big.Rat).Sub(q, big.NewRat(1, 2))
	if !n.IsInt() {
		epFail("exponent")
	}
	kappa := ast.NewDiv(ast.NewCall("sqrt", cloneExprAST(rad)), cloneExprAST(sExpr))
	replacement := ast.Expr(ast.NewMul(ast.NewVar(epKappaName), cloneExprAST(sExpr)))
	if n.Sign() != 0 {
		replacement = ast.NewMul(ast.NewPower(ast.NewMul(c0, ast.NewPower(cloneExprAST(sExpr), ast.NewNumberLiteral(big.NewRat(2, 1)))),
			ast.NewNumberLiteral(n)), replacement)
	}
	var sub func(e ast.Expr) ast.Expr
	sub = func(e ast.Expr) ast.Expr {
		switch v := e.(type) {
		case *ast.BinaryExpr:
			if v.Op == ast.BinaryPow && sfbpKey(v.Left) == sfbpKey(rad) {
				if lv, isL := epLitRat(v.Right); isL && lv.Cmp(q) == 0 {
					return cloneExprAST(replacement)
				}
			}
			return &ast.BinaryExpr{Op: v.Op, Left: sub(v.Left), Right: sub(v.Right)}
		case *ast.UnaryExpr:
			return &ast.UnaryExpr{Op: v.Op, Expr: sub(v.Expr)}
		case *ast.CallExpr:
			if nm, _ := epCallName(v); nm == "sqrt" && len(v.Args) == 1 && sfbpKey(v.Args[0]) == sfbpKey(rad) {
				return cloneExprAST(replacement)
			}
			args := make([]ast.Expr, len(v.Args))
			for i, a := range v.Args {
				args[i] = sub(a)
			}
			return &ast.CallExpr{Callee: v.Callee, Args: args}
		}
		return e
	}
	return sub(expr), kappa, true
}

// epPowerSubstitution handles t = x^n inside the circular/exponential arguments: x^k*F(x^n) dx with
// (k+1)/n an integer becomes (1/n)*t^((k+1)/n - 1)*F(t) dt. Without such a power it is the plain core.
func epPowerSubstitution(expr ast.Expr, variable string) (ast.Expr, bool) {
	n := epInnerPower(expr, variable)
	if n <= 1 {
		return expPolylogCore(expr, variable)
	}
	var num, den []ast.Expr
	epFlattenMul(expr, &num, &den)
	k := 0
	var keepNum, keepDen []ast.Expr
	collect := func(list []ast.Expr, sign int, keep *[]ast.Expr) {
		for _, f := range list {
			if s, ok := f.(*ast.Symbol); ok && s.Name == variable {
				k += sign
				continue
			}
			if b, ok := f.(*ast.BinaryExpr); ok && b.Op == ast.BinaryPow {
				if s, okS := b.Left.(*ast.Symbol); okS && s.Name == variable {
					if e, okE := epIntExponent(b.Right); okE {
						k += sign * e
						continue
					}
				}
			}
			*keep = append(*keep, f)
		}
	}
	collect(num, 1, &keepNum)
	collect(den, -1, &keepDen)
	if (k+1)%n != 0 || (k+1)/n-1 < 0 {
		epFail("monomial factor not compatible with t = x^n")
	}
	tName := freshVariableName("t", expr)
	tVar := ast.NewVar(tName)
	xn := ast.NewPower(ast.NewVar(variable), ast.NewNumberLiteral(big.NewRat(int64(n), 1)))
	var img ast.Expr = ast.NewNumberLiteral(big.NewRat(1, int64(n)))
	if p := (k+1)/n - 1; p > 0 {
		img = ast.NewMul(img, ast.NewPower(tVar, ast.NewNumberLiteral(big.NewRat(int64(p), 1))))
	}
	for _, f := range keepNum {
		img = ast.NewMul(img, epReplaceXn(f, variable, n, tVar))
	}
	for _, f := range keepDen {
		img = ast.NewDiv(img, epReplaceXn(f, variable, n, tVar))
	}
	if containsVariable(img, variable) {
		epFail("x remains after t = x^n")
	}
	ans, ok := expPolylogCore(img, tName)
	if !ok {
		return nil, false
	}
	return substituteSymbolAST(ans, tName, xn), true
}

// epInnerPower is the n > 1 with every occurrence of the variable inside the exponential carriers of
// the form x^n, or 0 when there is none.
func epInnerPower(e ast.Expr, variable string) int {
	n := 0
	bad := false
	var inCall func(e ast.Expr)
	inCall = func(e ast.Expr) {
		switch v := e.(type) {
		case *ast.Symbol:
			if v.Name == variable {
				bad = true
			}
		case *ast.BinaryExpr:
			if v.Op == ast.BinaryPow {
				if s, ok := v.Left.(*ast.Symbol); ok && s.Name == variable {
					if k, okK := epIntExponent(v.Right); okK && k > 1 && (n == 0 || n == k) {
						n = k
						return
					}
					bad = true
					return
				}
			}
			inCall(v.Left)
			inCall(v.Right)
		case *ast.UnaryExpr:
			inCall(v.Expr)
		case *ast.CallExpr:
			for _, a := range v.Args {
				inCall(a)
			}
		}
	}
	var walk func(e ast.Expr)
	walk = func(e ast.Expr) {
		switch v := e.(type) {
		case *ast.BinaryExpr:
			walk(v.Left)
			walk(v.Right)
		case *ast.UnaryExpr:
			walk(v.Expr)
		case *ast.CallExpr:
			nm, _ := epCallName(v)
			if epTrigNames[nm] || epHypNames[nm] || nm == "exp" {
				for _, a := range v.Args {
					inCall(a)
				}
				return
			}
			for _, a := range v.Args {
				walk(a)
			}
		}
	}
	walk(e)
	if bad {
		return 0
	}
	return n
}

func epReplaceXn(e ast.Expr, variable string, n int, t ast.Expr) ast.Expr {
	switch v := e.(type) {
	case *ast.BinaryExpr:
		if v.Op == ast.BinaryPow {
			if s, ok := v.Left.(*ast.Symbol); ok && s.Name == variable {
				if k, okK := epIntExponent(v.Right); okK && k == n {
					return cloneExprAST(t)
				}
			}
		}
		return &ast.BinaryExpr{Op: v.Op, Left: epReplaceXn(v.Left, variable, n, t), Right: epReplaceXn(v.Right, variable, n, t)}
	case *ast.UnaryExpr:
		return &ast.UnaryExpr{Op: v.Op, Expr: epReplaceXn(v.Expr, variable, n, t)}
	case *ast.CallExpr:
		args := make([]ast.Expr, len(v.Args))
		for i, a := range v.Args {
			args[i] = epReplaceXn(a, variable, n, t)
		}
		return &ast.CallExpr{Callee: v.Callee, Args: args}
	}
	return e
}

// epLitRat reads a rational literal written as a number, a quotient of literals or a negation.
func epLitRat(e ast.Expr) (*big.Rat, bool) {
	switch n := e.(type) {
	case *ast.NumberLiteral:
		return n.Value, true
	case *ast.UnaryExpr:
		if v, ok := epLitRat(n.Expr); ok {
			if n.Op == ast.UnaryMinus {
				return new(big.Rat).Neg(v), true
			}
			return v, true
		}
	case *ast.BinaryExpr:
		l, okL := epLitRat(n.Left)
		r, okR := epLitRat(n.Right)
		if okL && okR && n.Op == ast.BinaryDiv && r.Sign() != 0 {
			return new(big.Rat).Quo(l, r), true
		}
	}
	return nil, false
}
