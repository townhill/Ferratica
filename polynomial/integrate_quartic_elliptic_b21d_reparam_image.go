package polynomial

// The dimensionless image integrand and the write-back of integrate_quartic_elliptic_b21d_reparam.go.
//
// With u1 = P^2, u2 = P^2 tau and the scaling y = P z (dy = P dz) the radicand is
// B = c4 P^4 (z^2-1)(z^2-tau). The image integrand is built factor by factor: every polynomial factor with an INTEGER
// exponent is normalized g(z) = g_k0 z^k0 (1 + ...), the constant g_k0^e going to a constant K outside the integral
// (an exact identity for integer powers: no branch), every radical power B^r becomes c4^r P^(4r) (z^2-1)^r (z^2-tau)^r
// (the constant to K again). What the elliptic engines see has only the dimensionless parameters tau and the
// ratios of the rational part (e P^2/d, B P^2/A, ...), instead of every parameter of the user's integrand.

import (
	"math/big"
	"strconv"

	"ferratica/ast"
)

func qebInt(n int64) ast.Expr { return ast.NewInteger(big.NewInt(n)) }

// qebShifted rewrites the user's integrand in z: x -> P z + s, B^r -> its factored image (constant c4^r P^(4r) kept
// as a separate x-free factor).
func qebShifted(e ast.Expr, plan *qebPlan) ast.Expr {
	v := plan.variable
	switch n := e.(type) {
	case *ast.Symbol:
		if n.Name != v {
			return e
		}
		var z ast.Expr = ast.NewMul(ast.NewVar(plan.pName), ast.NewVar(v))
		if plan.shift != nil {
			z = ast.NewAdd(z, cloneExprAST(plan.shift))
		}
		return z
	case *ast.UnaryExpr:
		return &ast.UnaryExpr{Op: n.Op, Expr: qebShifted(n.Expr, plan)}
	case *ast.CallExpr:
		if n.Callee != nil && n.Callee.Name == "sqrt" && len(n.Args) == 1 && sfbpKey(n.Args[0]) == plan.baseKey {
			return qebImagePower(plan, ast.NewNumberLiteral(big.NewRat(1, 2)))
		}
		args := make([]ast.Expr, len(n.Args))
		for i, a := range n.Args {
			args[i] = qebShifted(a, plan)
		}
		return &ast.CallExpr{Callee: n.Callee, Args: args}
	case *ast.BinaryExpr:
		if n.Op == ast.BinaryPow && sfbpKey(n.Left) == plan.baseKey {
			if r, ok := ratOfExpr(n.Right); ok {
				if r.IsInt() {
					return ast.NewPower(qebImageProduct(plan), cloneExprAST(n.Right))
				}
				return qebImagePower(plan, n.Right)
			}
		}
		return &ast.BinaryExpr{Op: n.Op, Left: qebShifted(n.Left, plan), Right: qebShifted(n.Right, plan)}
	}
	return e
}

func qebZ2(plan *qebPlan) ast.Expr {
	return ast.NewPower(ast.NewVar(plan.variable), qebInt(2))
}

// qebImagePower is c4^r P^(4r) (z^2-1)^r (z^2-tau)^r for a non-integer exponent r.
func qebImagePower(plan *qebPlan, r ast.Expr) ast.Expr {
	fa := ast.NewSub(qebZ2(plan), qebInt(1))
	fb := ast.NewSub(qebZ2(plan), ast.NewVar(plan.tName))
	pPow := ast.NewPower(ast.NewVar(plan.pName), ast.NewMul(qebInt(4), cloneExprAST(r)))
	return ast.NewMul(ast.NewMul(ast.NewPower(cloneExprAST(plan.lead), cloneExprAST(r)), pPow),
		ast.NewMul(ast.NewPower(fa, cloneExprAST(r)), ast.NewPower(fb, cloneExprAST(r))))
}

// qebImageProduct is the polynomial c4 P^4 (z^2-1)(z^2-tau), the image of the radicand under an integer power.
func qebImageProduct(plan *qebPlan) ast.Expr {
	fa := ast.NewSub(qebZ2(plan), qebInt(1))
	fb := ast.NewSub(qebZ2(plan), ast.NewVar(plan.tName))
	return ast.NewMul(ast.NewMul(cloneExprAST(plan.lead), ast.NewPower(ast.NewVar(plan.pName), qebInt(4))), ast.NewMul(fa, fb))
}

func qebPowerOf(base, exp ast.Expr) ast.Expr {
	if exp == nil {
		return cloneExprAST(base)
	}
	return ast.NewPower(cloneExprAST(base), cloneExprAST(exp))
}

// qebNormalizeFactor splits one x-dependent factor into constant parts and normalized x-parts. A factor with a
// non-integer exponent is already an image radical factor and is kept as written; an integer power of a polynomial
// g = g_k0 z^k0 (1 + ...) is split exactly.
func qebNormalizeFactor(f spFactor, variable string, eng *sfbpEngine, syms *qebSyms) (k, n []ast.Expr, ok bool) {
	if !spIsIntegerExponent(f.exp) {
		return nil, []ast.Expr{qebPowerOf(f.base, f.exp)}, true
	}
	coeffs, deg, okC := sharedFactorCoefficients(f.base, variable, eng)
	if !okC || deg < 1 {
		return nil, nil, false
	}
	k0 := 0
	for k0 <= deg && sfbpIsZero(coeffs[k0]) {
		k0++
	}
	if k0 > deg {
		return nil, nil, false
	}
	exp := f.exponent()
	lowest := coeffs[k0]
	if k0 > 0 {
		n = append(n, ast.NewPower(ast.NewVar(variable), ast.NewMul(qebInt(int64(k0)), cloneExprAST(exp))))
	}
	if k0 == deg {
		return []ast.Expr{ast.NewPower(cloneExprAST(lowest), cloneExprAST(exp))}, n, true
	}
	var poly ast.Expr
	for j := k0; j <= deg; j++ {
		ratio := syms.symbolize(eng.tidy(ast.NewDiv(cloneExprAST(coeffs[j]), cloneExprAST(lowest))))
		term := ast.Expr(ratio)
		if j-k0 > 0 {
			term = ast.NewMul(ratio, ast.NewPower(ast.NewVar(variable), qebInt(int64(j-k0))))
		}
		if sfbpIsZero(coeffs[j]) {
			continue
		}
		if poly == nil {
			poly = term
		} else {
			poly = ast.NewAdd(poly, term)
		}
	}
	return []ast.Expr{ast.NewPower(cloneExprAST(lowest), cloneExprAST(exp))}, append(n, ast.NewPower(poly, cloneExprAST(exp))), true
}

// qebSyms replaces each composite constant coefficient of the normalized factors by a fresh symbol, so that the
// elliptic engines and the nested pipeline see the SMALLEST possible number of parameters (the ratios of the
// rational part), and restores the expressions in the finished answer.
type qebSyms struct {
	names []string
	exprs map[string]ast.Expr
}

func newQebSyms() *qebSyms { return &qebSyms{exprs: map[string]ast.Expr{}} }

// symbolize returns e itself when it is a number or a symbol, else a fresh symbol bound to e (one per distinct key).
func (q *qebSyms) symbolize(e ast.Expr) ast.Expr {
	switch e.(type) {
	case *ast.NumberLiteral, *ast.Symbol:
		return e
	}
	if _, isNum := ratOfExpr(e); isNum {
		return e
	}
	key := sfbpKey(e)
	for _, n := range q.names {
		if sfbpKey(q.exprs[n]) == key {
			return ast.NewVar(n)
		}
	}
	name := "qeK" + strconv.Itoa(len(q.names)+1)
	q.names = append(q.names, name)
	q.exprs[name] = cloneExprAST(e)
	return ast.NewVar(name)
}

// restore substitutes the expressions back.
func (q *qebSyms) restore(e ast.Expr) ast.Expr {
	for _, n := range q.names {
		e = substituteSymbolAST(e, n, cloneExprAST(q.exprs[n]))
	}
	return e
}
