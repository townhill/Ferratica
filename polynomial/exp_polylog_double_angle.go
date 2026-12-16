package polynomial

// The double-angle retry of the exponential polylogarithm route (RUBI batch 24, 4.7.3 and 4.7.6:
// x^k/(a+b*sin(x)^2), x/(a+b*cos(x)*sin(x)), x*sec(c+d*x)^2/(a+b*tan(c+d*x)^2)).
//
// In E = exp(i u) the denominator a + b sin(u)^2 is a biquadratic in E (degree 4), beyond the partial
// fractions of integrate_exp_polylog.go, whose coefficient field carries one square root. When every trig
// function of u occurs in an even combination it is a rational function of cos(2u), sin(2u) by the exact
// value identities (NIST Handbook 4.21.7, 4.21.6)
//
//	sin(u)^2 = (1 - cos(2u))/2,  cos(u)^2 = (1 + cos(2u))/2,  sin(u) cos(u) = sin(2u)/2,
//
// (and tan^2, cot^2, sec^2, csc^2 as quotients of them), and in E2 = exp(2 i u) the denominator is
// quadratic. The rewrite changes no value, so the answer of the rewritten integrand is an answer of the
// original; the route still certifies it against the ORIGINAL integrand.

import (
	"math/big"
	"strings"

	"ferratica/ast"
)

// trigDoubleAngleRewrite rewrites e as a function of trig calls of 2u only; ok=false when some trig call of
// an argument u remains in an odd combination (or no trig call was rewritten).
func trigDoubleAngleRewrite(e ast.Expr, variable string) (ast.Expr, bool) {
	changed := false
	var arg ast.Expr
	sameArg := func(a ast.Expr) bool {
		if arg == nil {
			arg = a
			return true
		}
		return sfbpKey(arg) == sfbpKey(a)
	}
	half := func() ast.Expr { return ast.NewNumberLiteral(big.NewRat(1, 2)) }
	two := func(u ast.Expr) ast.Expr { return ast.NewMul(ast.NewInteger(big.NewInt(2)), cloneExprAST(u)) }
	cos2 := func(u ast.Expr) ast.Expr { return ast.NewCall("cos", two(u)) }
	one := func() ast.Expr { return ast.NewInteger(big.NewInt(1)) }
	// square of a trig function as a function of 2u
	square := func(name string, u ast.Expr) (ast.Expr, bool) {
		s2 := ast.NewMul(half(), ast.NewSub(one(), cos2(u)))
		c2 := ast.NewMul(half(), ast.NewAdd(one(), cos2(u)))
		switch name {
		case "sin":
			return s2, true
		case "cos":
			return c2, true
		case "tan":
			return ast.NewDiv(ast.NewSub(one(), cos2(u)), ast.NewAdd(one(), cos2(u))), true
		case "cot":
			return ast.NewDiv(ast.NewAdd(one(), cos2(u)), ast.NewSub(one(), cos2(u))), true
		case "sec":
			return ast.NewDiv(ast.NewInteger(big.NewInt(2)), ast.NewAdd(one(), cos2(u))), true
		case "csc":
			return ast.NewDiv(ast.NewInteger(big.NewInt(2)), ast.NewSub(one(), cos2(u))), true
		}
		return nil, false
	}
	trigOf := func(f ast.Expr) (name string, u ast.Expr, k int64, ok bool) {
		base, k := f, int64(1)
		if p, isP := f.(*ast.BinaryExpr); isP && p.Op == ast.BinaryPow {
			n, okN := sfbpSmallInteger(p.Right)
			if !okN {
				return "", nil, 0, false
			}
			base, k = p.Left, n
		}
		call, isC := base.(*ast.CallExpr)
		if !isC || call.Callee == nil || len(call.Args) != 1 || !containsVariable(call.Args[0], variable) {
			return "", nil, 0, false
		}
		name = strings.ToLower(call.Callee.Name)
		if !isTrigName(name) {
			return "", nil, 0, false
		}
		return name, call.Args[0], k, true
	}
	var rewrite func(ast.Expr) (ast.Expr, bool)
	// product rewrites a product node: odd sin^p cos^q pairs combine into sin(2u)/2, even powers square out.
	product := func(n ast.Expr) (ast.Expr, bool) {
		nums, dens, sign := collectMulFactors(n)
		type acc struct {
			name string
			k    int64
		}
		var sinCos [2]int64 // net powers of sin(u), cos(u) gathered from the product
		var rest []ast.Expr
		var restDen []ast.Expr
		var u ast.Expr
		ok := true
		for side, factors := range [][]ast.Expr{nums, dens} {
			for _, f := range factors {
				name, a, k, isT := trigOf(f)
				if !isT {
					g, okG := rewrite(f)
					if !okG {
						ok = false
					}
					if side == 0 {
						rest = append(rest, g)
					} else {
						restDen = append(restDen, g)
					}
					continue
				}
				if !sameArg(a) {
					ok = false
					continue
				}
				u = a
				if side == 1 {
					k = -k
				}
				switch name {
				case "sin":
					sinCos[0] += k
				case "cos":
					sinCos[1] += k
				case "tan":
					sinCos[0] += k
					sinCos[1] -= k
				case "cot":
					sinCos[0] -= k
					sinCos[1] += k
				case "sec":
					sinCos[1] -= k
				case "csc":
					sinCos[0] -= k
				}
			}
		}
		if !ok {
			return nil, false
		}
		out := ast.Expr(nil)
		mul := func(f ast.Expr) {
			if out == nil {
				out = f
			} else {
				out = ast.NewMul(out, f)
			}
		}
		for _, r := range rest {
			mul(r)
		}
		if u != nil {
			s, c := sinCos[0], sinCos[1]
			if (s-c)%2 != 0 {
				return nil, false // odd total degree: not a function of 2u
			}
			// sin^s cos^c = (sin cos)^m * sin^(s-m) cos^(c-m) with m = s when s and c are both odd ... take the
			// odd parts together: if s is odd (then c is odd too) one factor sin*cos = sin(2u)/2.
			if s%2 != 0 {
				mul(ast.NewMul(half(), ast.NewCall("sin", two(u))))
				s--
				c--
			}
			for _, sc := range []struct {
				name string
				k    int64
			}{{"sin", s}, {"cos", c}} {
				if sc.k == 0 {
					continue
				}
				sq, _ := square(sc.name, u)
				mul(ast.NewPower(sq, ast.NewInteger(big.NewInt(sc.k/2))))
			}
			changed = true
		}
		if out == nil {
			out = one()
		}
		if len(restDen) > 0 {
			out = ast.NewDiv(out, multiplyExprs(restDen))
		}
		if sign < 0 {
			out = negateExprAST(out)
		}
		return out, true
	}
	rewrite = func(n ast.Expr) (ast.Expr, bool) {
		if !containsVariable(n, variable) {
			return n, true
		}
		switch v := n.(type) {
		case *ast.BinaryExpr:
			switch v.Op {
			case ast.BinaryMul, ast.BinaryDiv:
				return product(v)
			case ast.BinaryPow:
				if _, _, _, isT := trigOf(v); isT {
					return product(v)
				}
				if !containsVariable(v.Right, variable) {
					l, ok := rewrite(v.Left)
					return &ast.BinaryExpr{Op: v.Op, Left: l, Right: v.Right}, ok
				}
				return nil, false
			default:
				l, okL := rewrite(v.Left)
				r, okR := rewrite(v.Right)
				return &ast.BinaryExpr{Op: v.Op, Left: l, Right: r}, okL && okR
			}
		case *ast.UnaryExpr:
			inner, ok := rewrite(v.Expr)
			return &ast.UnaryExpr{Op: v.Op, Expr: inner}, ok
		case *ast.CallExpr:
			if _, _, _, isT := trigOf(v); isT {
				return product(v)
			}
			args := make([]ast.Expr, len(v.Args))
			for i, a := range v.Args {
				var ok bool
				if args[i], ok = rewrite(a); !ok {
					return nil, false
				}
			}
			return &ast.CallExpr{Callee: v.Callee, Args: args}, true
		}
		return n, true
	}
	out, ok := rewrite(e)
	return out, ok && changed
}
