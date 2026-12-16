package polynomial

// The logarithmic chart of the hyperbolic circular rotation (integrate_hyperbolic_circular_rotation.go):
// f(x) = H(log(g(x))) / x with g(x) = c*x^n (x-free c, n), the substitution w = log(g(x)), dw = (k/x) dx
// with k = x g'/g, so that
//
//	int f dx = (1/k) int H(w) dw.
//
// The identity is exact on any interval where g is nonzero (d/dx log g = g'/g holds on every branch of
// the logarithm), so the answer in w is written back by w -> log(g(x)). The rotation route then
// integrates H(w) in the new variable, and the answer is checked against the ORIGINAL integrand.

import (
	"math/big"
	"strings"

	"ferratica/ast"
)

// hyperbolicLogChart returns H(w)/k, the fresh variable w and the logarithm call it stands for.
func hyperbolicLogChart(parsed ast.Expr, variable string) (ast.Expr, string, ast.Expr, bool) {
	var logs []*ast.CallExpr
	seen := map[string]bool{}
	var collect func(ast.Expr)
	collect = func(e ast.Expr) {
		switch n := e.(type) {
		case *ast.CallExpr:
			if n.Callee != nil && strings.EqualFold(n.Callee.Name, "log") && len(n.Args) == 1 && containsVariable(n.Args[0], variable) {
				if key := sfbpKey(n); !seen[key] {
					seen[key] = true
					logs = append(logs, n)
				}
				return
			}
			for _, a := range n.Args {
				collect(a)
			}
		case *ast.BinaryExpr:
			collect(n.Left)
			collect(n.Right)
		case *ast.UnaryExpr:
			collect(n.Expr)
		}
	}
	collect(parsed)
	if len(logs) != 1 {
		return nil, "", nil, false
	}
	logCall := logs[0]
	k, ok := logArgumentExponent(logCall.Args[0], variable)
	if !ok {
		return nil, "", nil, false
	}
	xExp := 0
	var num, den []ast.Expr
	logChartFactors(parsed, variable, 1, &xExp, &num, &den)
	if xExp != -1 {
		return nil, "", nil, false
	}
	w := freshVariableName("w", parsed)
	product := func(fs []ast.Expr) ast.Expr {
		var p ast.Expr = ast.NewInteger(big.NewInt(1))
		for i, f := range fs {
			if i == 0 {
				p = f
			} else {
				p = ast.NewMul(p, f)
			}
		}
		return p
	}
	rest := ast.Expr(ast.NewDiv(product(num), product(den)))
	rest = replaceSubtreeByKey(rest, sfbpKey(logCall), ast.NewVar(w))
	if containsVariable(rest, variable) {
		return nil, "", nil, false
	}
	return ast.NewDiv(rest, k), w, cloneExprAST(logCall), true
}

// logChartFactors flattens the products and quotients of e: powers of the variable with integer exponent
// add to xExp, every other factor goes to the numerator or denominator list.
func logChartFactors(e ast.Expr, variable string, sign int, xExp *int, num, den *[]ast.Expr) {
	switch n := e.(type) {
	case *ast.BinaryExpr:
		switch n.Op {
		case ast.BinaryMul:
			logChartFactors(n.Left, variable, sign, xExp, num, den)
			logChartFactors(n.Right, variable, sign, xExp, num, den)
			return
		case ast.BinaryDiv:
			logChartFactors(n.Left, variable, sign, xExp, num, den)
			logChartFactors(n.Right, variable, -sign, xExp, num, den)
			return
		case ast.BinaryPow:
			if sym, ok := n.Left.(*ast.Symbol); ok && sym.Name == variable {
				if r, okR := ratOfExpr(n.Right); okR && r.IsInt() && r.Num().IsInt64() {
					*xExp += sign * int(r.Num().Int64())
					return
				}
			}
		}
	case *ast.Symbol:
		if n.Name == variable {
			*xExp += sign
			return
		}
	}
	if sign > 0 {
		*num = append(*num, e)
	} else {
		*den = append(*den, e)
	}
}

// logArgumentExponent is k = x g'/g for g = c*x^n, (c*x)^n, x^n or c*x with x-free c and n.
func logArgumentExponent(g ast.Expr, variable string) (ast.Expr, bool) {
	switch n := g.(type) {
	case *ast.Symbol:
		if n.Name == variable {
			return ast.NewInteger(big.NewInt(1)), true
		}
	case *ast.BinaryExpr:
		switch n.Op {
		case ast.BinaryMul:
			if !containsVariable(n.Left, variable) {
				return logArgumentExponent(n.Right, variable)
			}
			if !containsVariable(n.Right, variable) {
				return logArgumentExponent(n.Left, variable)
			}
		case ast.BinaryDiv:
			if !containsVariable(n.Right, variable) {
				return logArgumentExponent(n.Left, variable)
			}
		case ast.BinaryPow:
			if !containsVariable(n.Right, variable) {
				if inner, ok := logArgumentExponent(n.Left, variable); ok {
					if lit, isRat := ratOfExpr(inner); isRat && lit.Cmp(big.NewRat(1, 1)) == 0 {
						return cloneExprAST(n.Right), true
					}
					return ast.NewMul(cloneExprAST(n.Right), inner), true
				}
			}
		}
	}
	return nil, false
}

// replaceSubtreeByKey replaces every subtree whose printed form is key.
func replaceSubtreeByKey(e ast.Expr, key string, with ast.Expr) ast.Expr {
	if sfbpKey(e) == key {
		return cloneExprAST(with)
	}
	switch n := e.(type) {
	case *ast.CallExpr:
		args := make([]ast.Expr, len(n.Args))
		for i, a := range n.Args {
			args[i] = replaceSubtreeByKey(a, key, with)
		}
		return &ast.CallExpr{Callee: n.Callee, Args: args}
	case *ast.BinaryExpr:
		return &ast.BinaryExpr{Op: n.Op, Left: replaceSubtreeByKey(n.Left, key, with), Right: replaceSubtreeByKey(n.Right, key, with)}
	case *ast.UnaryExpr:
		return &ast.UnaryExpr{Op: n.Op, Expr: replaceSubtreeByKey(n.Expr, key, with)}
	}
	return cloneExprAST(e)
}
