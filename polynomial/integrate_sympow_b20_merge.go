package polynomial

// Binomials with one common exponent merged into one (RUBI 1.1.3 line 382):
//
//	(a-b*x^n)^p*(a+b*x^n)^p*(a^2+b^2*x^(2*n))^p.
//
// The product of the bases B = prod B_i is formed exactly (the atom y = x^n turns x^(k*n), k an integer, into
// y^k: (x^n)^k = x^(k*n) for integer k on every branch) and must again be a sum of two terms, here
// a^4 - b^4*x^(4*n). Then I = prod B_i^p and B^p have the same logarithmic derivative, so rho =
// prod B_i^p / B^p is locally constant (Corless-Jeffrey, The Unwinding Number, Thm 1) and
// int I = rho * int B^p, the second integral by the generalized binomial route. rho stays in the answer.

import (
	"math/big"

	"ferratica/ast"
)

func spProduct(factors []spFactor) ast.Expr {
	var out ast.Expr
	for _, f := range factors {
		term := cloneExprAST(f.base)
		if f.exp != nil {
			term = ast.NewPower(term, cloneExprAST(f.exp))
		}
		if out == nil {
			out = term
		} else {
			out = ast.NewMul(out, term)
		}
	}
	if out == nil {
		return sfbpOne()
	}
	return out
}

// spAtomRewrite replaces x^E, E = k*n0 with k an integer, by y^k.
func spAtomRewrite(e ast.Expr, variable, y string, n0 ast.Expr, eng *sfbpEngine) ast.Expr {
	switch n := e.(type) {
	case *ast.BinaryExpr:
		if n.Op == ast.BinaryPow {
			if sym, ok := n.Left.(*ast.Symbol); ok && sym.Name == variable && n0 != nil {
				if k, okK := sfbpSmallInteger(eng.tidy(ast.NewDiv(cloneExprAST(n.Right), cloneExprAST(n0)))); okK {
					return ast.NewPower(ast.NewVar(y), ast.NewInteger(big.NewInt(k)))
				}
			}
		}
		return &ast.BinaryExpr{Op: n.Op, Left: spAtomRewrite(n.Left, variable, y, n0, eng), Right: spAtomRewrite(n.Right, variable, y, n0, eng)}
	case *ast.UnaryExpr:
		return &ast.UnaryExpr{Op: n.Op, Expr: spAtomRewrite(n.Expr, variable, y, n0, eng)}
	}
	return e
}

// spFirstSymbolicXPower finds an exponent E of a power x^E that is not a rational number.
func spFirstSymbolicXPower(e ast.Expr, variable string) ast.Expr {
	switch n := e.(type) {
	case *ast.BinaryExpr:
		if n.Op == ast.BinaryPow {
			if sym, ok := n.Left.(*ast.Symbol); ok && sym.Name == variable && !isRationalLiteralExpr(n.Right) && !containsVariable(n.Right, variable) {
				return n.Right
			}
		}
		if l := spFirstSymbolicXPower(n.Left, variable); l != nil {
			return l
		}
		return spFirstSymbolicXPower(n.Right, variable)
	case *ast.UnaryExpr:
		return spFirstSymbolicXPower(n.Expr, variable)
	}
	return nil
}

// sympowMergeEqualExponents merges the first group of two or more binomials sharing an exponent.
func sympowMergeEqualExponents(factors []spFactor, variable string, params []string) ([]spFactor, ast.Expr, bool) {
	groups := map[string][]int{}
	for i, f := range factors {
		if f.exp == nil || !containsVariable(f.base, variable) {
			continue
		}
		if _, _, ok := spTwoTerms(f.base); ok {
			groups[sfbpKey(f.exp)] = append(groups[sfbpKey(f.exp)], i)
		}
	}
	for _, idx := range groups {
		if len(idx) < 2 {
			continue
		}
		if merged, rho, ok := spMergeGroup(factors, idx, variable, params); ok {
			return merged, rho, true
		}
	}
	return nil, nil, false
}

func spMergeGroup(factors []spFactor, idx []int, variable string, params []string) ([]spFactor, ast.Expr, bool) {
	y := freshVariableName("y", spProduct(factors))
	eng := &sfbpEngine{variable: variable, params: append(append([]string(nil), params...), y), inner: sfbpMaxInner, memo: map[string]ast.Expr{}}
	var n0 ast.Expr
	for _, i := range idx {
		if n0 = spFirstSymbolicXPower(factors[i].base, variable); n0 != nil {
			break
		}
	}
	var prod ast.Expr
	inGroup := map[int]bool{}
	for _, i := range idx {
		inGroup[i] = true
		b := spAtomRewrite(cloneExprAST(factors[i].base), variable, y, n0, eng)
		if prod == nil {
			prod = b
		} else {
			prod = ast.NewMul(prod, b)
		}
	}
	base := eng.tidy(prod)
	if n0 != nil {
		base = substituteSymbolAST(base, y, ast.NewPower(ast.NewVar(variable), cloneExprAST(n0)))
	}
	if _, _, ok := spTwoTerms(base); !ok {
		return nil, nil, false
	}
	p := factors[idx[0]].exp
	var rho ast.Expr
	for _, i := range idx {
		term := ast.NewPower(cloneExprAST(factors[i].base), cloneExprAST(p))
		if rho == nil {
			rho = term
		} else {
			rho = ast.NewMul(rho, term)
		}
	}
	rho = ast.NewDiv(rho, ast.NewPower(cloneExprAST(base), cloneExprAST(p)))
	merged := []spFactor{{base: base, exp: cloneExprAST(p)}}
	for i, f := range factors {
		if !inGroup[i] {
			merged = append(merged, f)
		}
	}
	return merged, rho, true
}
