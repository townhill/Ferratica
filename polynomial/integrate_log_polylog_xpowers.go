package polynomial

// Powers of the variable for the change of variable x^n = t of the log-polylog route
// (integrate_log_polylog.go, integrate_log_polylog_cov.go), RUBI batch 22 family E round 2.
//
//  1. lpMergeXPowers combines the factors x and x^q (q free of x) of every product into ONE power of x,
//     so that x * x^(-1+m) is the single power x^m (the tidy of the engine keeps them apart).
//  2. lpSplitScaledPowers rewrites a factor (g*x)^q, g free of x and not 1, as
//     g^q * x^q * kappa  with  kappa = (g*x)^q / (g^q * x^q) carried as a fresh CONSTANT symbol. The ratio
//     has logarithmic derivative q*(g'/g + 1/x) - q*g'/g - q/x = 0, so it is locally constant
//     (Corless-Jeffrey, The Unwinding Number, Thm 1 p.30), but NOT 1 in general: it is exp(2*pi*i*q*K)
//     with an unwinding number K. The route treats kappa as a constant and the answer is written back with
//     kappa replaced by the ratio, exactly as RUBI's answers carry (g*x)^q/(g^q*x^q).

import (
	"fmt"

	"ferratica/ast"
)

// lpMergeXPowers distributes e and merges the x-powers of each term.
func lpMergeXPowers(e ast.Expr, variable string, s *sfbpEngine) ast.Expr {
	terms := sfbpDistribute(e)
	if len(terms) == 0 || len(terms) > 64 {
		return e
	}
	var out ast.Expr
	for _, term := range terms {
		out = sfbpAdd(out, lpMergeTerm(term, variable, s))
	}
	return out
}

func lpIsXPower(f ast.Expr, variable string) (ast.Expr, bool) {
	if sy, ok := f.(*ast.Symbol); ok && sy.Name == variable {
		return sfbpOne(), true
	}
	if b, ok := f.(*ast.BinaryExpr); ok && b.Op == ast.BinaryPow {
		if sy, okS := b.Left.(*ast.Symbol); okS && sy.Name == variable && !containsVariable(b.Right, variable) {
			return b.Right, true
		}
	}
	return nil, false
}

func lpMergeTerm(term ast.Expr, variable string, s *sfbpEngine) ast.Expr {
	nums, dens, sign := collectMulFactors(term)
	var exps []ast.Expr
	var rest ast.Expr
	restDen := ast.Expr(nil)
	count := 0
	for _, f := range nums {
		if q, ok := lpIsXPower(f, variable); ok {
			exps = append(exps, cloneExprAST(q))
			count++
			continue
		}
		rest = lpTimes(rest, f)
	}
	for _, f := range dens {
		if q, ok := lpIsXPower(f, variable); ok {
			exps = append(exps, sfbpNegate(cloneExprAST(q)))
			count++
			continue
		}
		restDen = lpTimes(restDen, f)
	}
	if count < 2 {
		return term
	}
	sum := exps[0]
	for _, q := range exps[1:] {
		sum = ast.NewAdd(sum, q)
	}
	merged := lpPowerOfX(s.tidy(sum), variable)
	rest = lpTimes(rest, merged)
	if restDen != nil {
		rest = ast.NewDiv(rest, restDen)
	}
	if sign < 0 {
		rest = sfbpNegate(rest)
	}
	return rest
}

func lpTimes(a, b ast.Expr) ast.Expr {
	if a == nil {
		return b
	}
	return ast.NewMul(a, b)
}

func lpPowerOfX(q ast.Expr, variable string) ast.Expr {
	if sfbpIsZero(q) {
		return sfbpOne()
	}
	if k, ok := sfbpSmallInteger(q); ok && k == 1 {
		return ast.NewVar(variable)
	}
	return ast.NewPower(ast.NewVar(variable), q)
}

// lpSplitScaledPowers replaces every (g*x)^q by g^q*x^q*kappa_j and returns the constants' definitions.
func lpSplitScaledPowers(e ast.Expr, variable string) (ast.Expr, map[string]ast.Expr, []string) {
	defs := map[string]ast.Expr{}
	var names []string
	var walk func(ast.Expr) ast.Expr
	walk = func(n ast.Expr) ast.Expr {
		switch v := n.(type) {
		case *ast.BinaryExpr:
			if v.Op == ast.BinaryPow && !containsVariable(v.Right, variable) {
				if g, ok := lpScaleOfX(v.Left, variable); ok {
					name := freshVariableName(fmt.Sprintf("qkap%d", len(names)), e)
					defs[name] = cloneExprAST(n)
					names = append(names, name)
					q := v.Right
					return ast.NewMul(ast.NewMul(ast.NewPower(cloneExprAST(g), cloneExprAST(q)),
						ast.NewPower(ast.NewVar(variable), cloneExprAST(q))), ast.NewVar(name))
				}
			}
			return &ast.BinaryExpr{Op: v.Op, Left: walk(v.Left), Right: walk(v.Right)}
		case *ast.UnaryExpr:
			return &ast.UnaryExpr{Op: v.Op, Expr: walk(v.Expr)}
		}
		return n
	}
	out := walk(e)
	for name, d := range defs {
		b := d.(*ast.BinaryExpr)
		g, _ := lpScaleOfX(b.Left, variable)
		den := ast.NewMul(ast.NewPower(cloneExprAST(g), cloneExprAST(b.Right)), ast.NewPower(ast.NewVar(variable), cloneExprAST(b.Right)))
		defs[name] = ast.NewDiv(cloneExprAST(d), den)
	}
	return out, defs, names
}

// lpScaleOfX reads g*x (or x*g) with g free of x and not a plain number 1.
func lpScaleOfX(e ast.Expr, variable string) (ast.Expr, bool) {
	b, ok := e.(*ast.BinaryExpr)
	if !ok || b.Op != ast.BinaryMul {
		return nil, false
	}
	if sy, okS := b.Right.(*ast.Symbol); okS && sy.Name == variable && !containsVariable(b.Left, variable) {
		return b.Left, true
	}
	if sy, okS := b.Left.(*ast.Symbol); okS && sy.Name == variable && !containsVariable(b.Right, variable) {
		return b.Right, true
	}
	return nil, false
}
