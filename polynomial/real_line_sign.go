package polynomial

// A proved sign on the real line (Ferratica-hei75): arctan(u) + arccot(u) is pi/2 where u > 0 and -pi/2 where
// u < 0, so an answer computed with it as a constant need only be defined at the values for the signs that u can have
// (cofunction_sum_divisor.go).

import "ferratica/ast"

// realLineSign returns 1 when u > 0, and -1 when u < 0, at every real value of its symbols where u is defined, except
// where u = 0 (there arccot(u) = arctan(1/u) is undefined). It returns 0 when neither is proved.
func realLineSign(u ast.Expr, variable string) int {
	if s := rationalRealLineSign(u, variable); s != 0 {
		return s
	}
	if v, ok := readExactRational(u); ok && densePolyIsZero(v.num) {
		return 0 // u = 0 is nonnegative and has no sign
	}
	if nonnegativeOnRealLine(u, []string{variable}) {
		return 1
	}
	switch n := u.(type) {
	case *ast.UnaryExpr:
		if n.Op == ast.UnaryMinus {
			return -realLineSign(n.Expr, variable)
		}
	case *ast.BinaryExpr:
		left, right := realLineSign(n.Left, variable), 0
		if left != 0 {
			right = realLineSign(n.Right, variable)
		}
		switch n.Op {
		case ast.BinaryMul, ast.BinaryDiv:
			return left * right
		case ast.BinaryAdd:
			if left == right {
				return left
			}
		case ast.BinarySub:
			if left == -right {
				return left
			}
		}
	}
	return 0
}

// rationalRealLineSign is realLineSign for a rational function p/q of the variable over Q. Its sign is that of p*q, and
// p*q = S^2*Q with Q squarefree (squarefreeSquarePart), so it has one sign exactly when Q has no real root (Sturm).
func rationalRealLineSign(u ast.Expr, variable string) int {
	v, ok := readExactRational(u)
	if !ok || densePolyIsZero(v.num) {
		return 0
	}
	product := NewPolyOverFieldConst(rationalOne)
	for _, p := range []densePoly{v.num, v.den} {
		for _, name := range densePolyVars(p) {
			if name != variable {
				return 0
			}
		}
		q, err := denseToPolyOverFieldByVar(p, variable)
		if err != nil {
			return 0
		}
		product = product.Mul(q)
	}
	odd := product
	if product.Degree() > 0 {
		if _, odd, ok = squarefreeSquarePart(product); !ok || (odd.Degree() > 0 && !polyOverFieldHasNoRealRoots(odd)) {
			return 0
		}
	}
	leading, ok := rationalFuncAsRat(odd.LeadingCoeff())
	if !ok {
		return 0
	}
	return leading.Sign() // odd has no real root, so an even degree and the sign of its leading coefficient everywhere
}
