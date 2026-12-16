package polynomial

// Changes of variable of the log-polylog route (integrate_log_polylog.go): x = t^n for fractional or
// symbolic powers of x, so that dx/x = dt/(n t).

import (
	"math/big"
	"strings"

	"ferratica/ast"
)

// lpPowerExponents lists the exponents q of x^q (sqrt(x) is 1/2) in e.
func lpPowerExponents(e ast.Expr, variable string, out *[]ast.Expr) {
	switch n := e.(type) {
	case *ast.BinaryExpr:
		if s, ok := n.Left.(*ast.Symbol); ok && s.Name == variable && n.Op == ast.BinaryPow {
			*out = append(*out, n.Right)
			return
		}
		lpPowerExponents(n.Left, variable, out)
		lpPowerExponents(n.Right, variable, out)
	case *ast.UnaryExpr:
		lpPowerExponents(n.Expr, variable, out)
	case *ast.CallExpr:
		if n.Callee != nil && strings.EqualFold(n.Callee.Name, "sqrt") && len(n.Args) == 1 {
			if s, ok := n.Args[0].(*ast.Symbol); ok && s.Name == variable {
				*out = append(*out, ast.NewDiv(sfbpOne(), lpInt(2)))
				return
			}
		}
		for _, a := range n.Args {
			lpPowerExponents(a, variable, out)
		}
	}
}

// lpCarryMonomialLogs replaces every log call u of the variable with x*D u = q free of x (log(f*x^m),
// q = m) by the placeholder log(j*t^(q/n)), j = 2, 3, ... distinct per call. Under x^n = t the call has
// D_t u = (q/x)*(dx/dt) = q/(n*t), which is the derivative of the placeholder, and the reduction uses a
// symbol only through its derivative; so the answer in t with every placeholder replaced by the user's call
// (the returned map, keyed by the placeholder's text) is an antiderivative of the image on every branch.
// The user's call is never rewritten: log(f*x^m) and log(f*(x^n)^(m/n)) differ by a locally constant term.
func lpCarryMonomialLogs(e ast.Expr, variable, t string, n ast.Expr, s *sfbpEngine) (ast.Expr, map[string]ast.Expr) {
	placeholders := map[string]ast.Expr{}
	byCall := map[string]ast.Expr{}
	var walk func(ast.Expr) ast.Expr
	walk = func(node ast.Expr) ast.Expr {
		switch v := node.(type) {
		case *ast.BinaryExpr:
			return &ast.BinaryExpr{Op: v.Op, Left: walk(v.Left), Right: walk(v.Right)}
		case *ast.UnaryExpr:
			return &ast.UnaryExpr{Op: v.Op, Expr: walk(v.Expr)}
		case *ast.CallExpr:
			if v.Callee == nil || !strings.EqualFold(v.Callee.Name, "log") || len(v.Args) != 1 || !containsVariable(v, variable) {
				return node
			}
			key := sfbpKey(v)
			if ph, seen := byCall[key]; seen {
				return cloneExprAST(ph)
			}
			du, ok := sfbpParse(computeDerivative(v, variable))
			if !ok {
				return node
			}
			q := s.tidy(ast.NewMul(ast.NewVar(variable), du))
			if containsVariable(q, variable) || sfbpIsZero(q) {
				return node
			}
			if _, plain := lpToPower(cloneExprAST(v), variable, t, n, s); plain {
				return node // readable in t as written
			}
			exponent := s.tidy(ast.NewDiv(q, cloneExprAST(n)))
			ph := ast.NewCall("log", ast.NewMul(lpInt(int64(len(byCall)+2)), ast.NewPower(ast.NewVar(t), exponent)))
			byCall[key] = ph
			placeholders[sfbpKey(ph)] = cloneExprAST(v)
			return cloneExprAST(ph)
		}
		return node
	}
	return walk(e), placeholders
}

// lpToPower rewrites x^q as t^(q/n) (an integer exponent); ok=false when a bare x or another exponent remains.
func lpToPower(e ast.Expr, variable, t string, n ast.Expr, s *sfbpEngine) (ast.Expr, bool) {
	switch v := e.(type) {
	case *ast.Symbol:
		if v.Name == variable {
			return nil, false
		}
		return e, true
	case *ast.BinaryExpr:
		var q ast.Expr
		if b, ok := v.Left.(*ast.Symbol); ok && b.Name == variable && v.Op == ast.BinaryPow {
			q = v.Right
		}
		if q != nil {
			k, ok := sfbpSmallInteger(s.tidy(ast.NewDiv(cloneExprAST(q), cloneExprAST(n))))
			if !ok {
				return nil, false
			}
			if k == 1 {
				return ast.NewVar(t), true
			}
			return ast.NewPower(ast.NewVar(t), lpInt(k)), true
		}
		l, ok1 := lpToPower(v.Left, variable, t, n, s)
		r, ok2 := lpToPower(v.Right, variable, t, n, s)
		if !ok1 || !ok2 {
			return nil, false
		}
		return &ast.BinaryExpr{Op: v.Op, Left: l, Right: r}, true
	case *ast.UnaryExpr:
		in, ok := lpToPower(v.Expr, variable, t, n, s)
		if !ok {
			return nil, false
		}
		return &ast.UnaryExpr{Op: v.Op, Expr: in}, true
	case *ast.CallExpr:
		if v.Callee != nil && strings.EqualFold(v.Callee.Name, "sqrt") && len(v.Args) == 1 {
			if b, ok := v.Args[0].(*ast.Symbol); ok && b.Name == variable {
				k, okK := sfbpSmallInteger(s.tidy(ast.NewDiv(ast.NewDiv(sfbpOne(), lpInt(2)), cloneExprAST(n))))
				if !okK {
					return nil, false
				}
				if k == 1 {
					return ast.NewVar(t), true
				}
				return ast.NewPower(ast.NewVar(t), lpInt(k)), true
			}
		}
		args := make([]ast.Expr, len(v.Args))
		for i, a := range v.Args {
			r, ok := lpToPower(a, variable, t, n, s)
			if !ok {
				return nil, false
			}
			args[i] = r
		}
		return &ast.CallExpr{Callee: v.Callee, Args: args}, true
	}
	return e, true
}

// lpExponentCandidates are the n for which every power of x is an integer power of x^n.
func lpExponentCandidates(work ast.Expr, variable string) []ast.Expr {
	var exps []ast.Expr
	lpPowerExponents(work, variable, &exps)
	if len(exps) == 0 {
		return nil
	}
	var out []ast.Expr
	seen := map[string]bool{}
	denLcm := big.NewInt(1)
	allRational := true
	for _, q := range exps {
		if r, ok := evalNumericRationalConstant(q); ok {
			d := r.Denom()
			g := new(big.Int).GCD(nil, nil, denLcm, d)
			denLcm = new(big.Int).Div(new(big.Int).Mul(denLcm, d), g)
			continue
		}
		allRational = false
		if key := sfbpKey(q); !seen[key] {
			seen[key] = true
			out = append(out, cloneExprAST(q))
		}
	}
	if allRational && denLcm.Cmp(big.NewInt(1)) > 0 {
		out = append(out, ast.NewNumberLiteral(new(big.Rat).SetFrac(big.NewInt(1), denLcm)))
	}
	if len(out) > 4 {
		out = out[:4]
	}
	return out
}
