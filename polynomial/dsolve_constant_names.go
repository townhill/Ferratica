package polynomial

import (
	"math/big"

	"ferratica/ast"
)

// dsolveRenamedConstantOf writes C for p*C in the largest part p*C + q that holds the only C, when p is free of x, and otherwise for r*C
// with the rational factor r of p.
func dsolveRenamedConstantOf(text, constant, x string) string {
	e, err := parseStandaloneExpr(text)
	if err != nil || countSymbol(e, constant) != 1 {
		return text
	}
	done := false
	var walk func(ast.Expr) ast.Expr
	walk = func(e ast.Expr) ast.Expr {
		if done || countSymbol(e, constant) == 0 {
			return e
		}
		if p, _, ok := affineInSymbol(e, constant); ok && ast.Format(e) != constant {
			factor := dsolveClean(ast.Format(p), x)
			if containsVariableText(factor, x) {
				factor = ast.Format(dsolveRationalFactor(factor))
			}
			if other, err := SubsExprString(ast.Format(e), map[string]string{constant: "(" + constant + "/(" + factor + "))"}); err == nil {
				if out, err := parseStandaloneExpr(dsolveClean(other, x)); err == nil {
					done = true
					return out
				}
			}
		}
		switch n := e.(type) {
		case *ast.UnaryExpr:
			return &ast.UnaryExpr{Op: n.Op, Expr: walk(n.Expr)}
		case *ast.BinaryExpr:
			return &ast.BinaryExpr{Op: n.Op, Left: walk(n.Left), Right: walk(n.Right)}
		case *ast.CallExpr:
			args := make([]ast.Expr, len(n.Args))
			for i, a := range n.Args {
				args[i] = walk(a)
			}
			return &ast.CallExpr{Callee: n.Callee, Args: args}
		}
		return e
	}
	renamed := walk(e)
	if !done {
		return text
	}
	return ast.Format(renamed)
}

func containsVariableText(text, symbol string) bool {
	e, err := parseStandaloneExpr(text)
	return err != nil || containsVariable(e, symbol)
}

// dsolveRationalFactor is the number that multiplies a product, 1 without one.
func dsolveRationalFactor(text string) ast.Expr {
	one := ast.NewInteger(big.NewInt(1))
	e, err := parseStandaloneExpr(text)
	if err != nil {
		return one
	}
	for {
		b, ok := e.(*ast.BinaryExpr)
		if !ok || b.Op != ast.BinaryMul {
			break
		}
		if r, ok := evalNumericRat(b.Left); ok && r.Sign() != 0 {
			return b.Left
		}
		e = b.Left
	}
	return one
}
