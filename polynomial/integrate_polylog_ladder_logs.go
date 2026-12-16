package polynomial

// The logarithms of a primitive in the polylogarithm order ladder (integrate_polylog_ladder.go): the
// arguments the integrand already carries, and the rewriting of a primitive's logarithms over them.

import (
	"math/big"
	"strings"

	"ferratica/ast"
)

// addRef records a logarithm argument of the integrand.
func (p *plgEngine) addRef(arg ast.Expr) {
	key := sfbpKey(arg)
	for _, r := range p.refs {
		if sfbpKey(r) == key {
			return
		}
	}
	p.refs = append(p.refs, cloneExprAST(arg))
}

func (p *plgEngine) collectRefs(e ast.Expr) {
	switch n := e.(type) {
	case *ast.CallExpr:
		if n.Callee != nil && strings.EqualFold(n.Callee.Name, "log") && len(n.Args) == 1 && containsVariable(n, p.variable) {
			p.addRef(n.Args[0])
		}
		for _, a := range n.Args {
			p.collectRefs(a)
		}
	case *ast.BinaryExpr:
		p.collectRefs(n.Left)
		p.collectRefs(n.Right)
	case *ast.UnaryExpr:
		p.collectRefs(n.Expr)
	}
}

// alignLogs rewrites the logarithms of a PRIMITIVE over the recorded arguments. log(g) with g equal to a
// recorded r is respelled (the same function). log(g) with g/r free of x, or g a product of such
// factors, differs from the aligned logarithms by a locally constant term: it is replaced only where it
// occurs linearly with a coefficient free of x, so that the primitive changes by a locally constant term
// and is still a primitive of the same function. The pipeline spells log(1-c*x) as log(x*c-1) or
// log((x*c-1)/c), which the next step would read as a second logarithm at the same point.
func (p *plgEngine) alignLogs(e ast.Expr) ast.Expr {
	var calls []*ast.CallExpr
	seen := map[string]bool{}
	var walk func(ast.Expr)
	walk = func(n ast.Expr) {
		switch v := n.(type) {
		case *ast.CallExpr:
			if v.Callee != nil && strings.EqualFold(v.Callee.Name, "log") && len(v.Args) == 1 && containsVariable(v, p.variable) {
				if key := sfbpKey(v); !seen[key] {
					seen[key] = true
					calls = append(calls, v)
				}
				return
			}
			for _, a := range v.Args {
				walk(a)
			}
		case *ast.BinaryExpr:
			walk(v.Left)
			walk(v.Right)
		case *ast.UnaryExpr:
			walk(v.Expr)
		}
	}
	walk(e)
	for _, call := range calls {
		key := sfbpKey(call)
		if same, ok := p.sameRef(call.Args[0]); ok {
			if sfbpKey(same) != key {
				e = sfbpReplaceSubexpr(e, key, same)
			}
			continue
		}
		aligned := p.alignLogArgument(call.Args[0])
		if sfbpKey(aligned) == key {
			continue
		}
		parts, ok := sfbpCollect(e, key)
		if !ok {
			continue
		}
		linear := true
		for power, coef := range parts {
			if power != 0 && (power != 1 || containsVariable(p.tidy(coef), p.variable)) {
				linear = false
			}
		}
		if linear {
			e = sfbpReplaceSubexpr(e, key, aligned)
		}
	}
	return e
}

// sameRef returns log(r) for a recorded r equal to g.
func (p *plgEngine) sameRef(g ast.Expr) (ast.Expr, bool) {
	for _, r := range p.refs {
		if sfbpKey(r) == sfbpKey(g) || sfbpIsZero(p.tidy(ast.NewSub(cloneExprAST(g), cloneExprAST(r)))) {
			return ast.NewLog(cloneExprAST(r)), true
		}
	}
	return nil, false
}

// alignLogArgument writes log(g) up to a locally constant term: over a recorded argument r with g/r free
// of x, else as the sum of the logarithms of the factors of g, each aligned in turn.
func (p *plgEngine) alignLogArgument(g ast.Expr) ast.Expr {
	if !containsVariable(g, p.variable) {
		return sfbpZero()
	}
	for _, r := range p.refs {
		if ratio := p.tidy(ast.NewDiv(cloneExprAST(g), cloneExprAST(r))); !containsVariable(ratio, p.variable) {
			return ast.NewLog(cloneExprAST(r))
		}
	}
	switch n := g.(type) {
	case *ast.UnaryExpr:
		if n.Op == ast.UnaryMinus || n.Op == ast.UnaryPlus {
			return p.alignLogArgument(n.Expr)
		}
	case *ast.BinaryExpr:
		switch n.Op {
		case ast.BinaryMul:
			return ast.NewAdd(p.alignLogArgument(n.Left), p.alignLogArgument(n.Right))
		case ast.BinaryDiv:
			return ast.NewSub(p.alignLogArgument(n.Left), p.alignLogArgument(n.Right))
		case ast.BinaryPow:
			if k, ok := sfbpSmallInteger(n.Right); ok {
				return ast.NewMul(ast.NewInteger(big.NewInt(k)), p.alignLogArgument(n.Left))
			}
		}
	}
	return ast.NewLog(cloneExprAST(g))
}
