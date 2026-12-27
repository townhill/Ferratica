package polynomial

import (
	"math/big"

	"ferratica/ast"
)

// The other functions with infinitely many jumps, written with floor for a definite integral.
//
// ceiling(u) = -floor(-u), trunc(u) = sign(u)*floor(abs(u)), frac(u) = u - trunc(u) and
// mod(u, m) = u - m*floor(u/m) hold everywhere (foldStepValues has the definitions). round goes to the even
// neighbour at a half, so round(u) = floor(u + 1/2) fails where u is 2*k + 1/2. An integral does not see that at
// separate points, and it does where u keeps such a value: round(floor(x)/2) is 0 between 1 and 2, not 1. So round
// is written with floor only when u is linear in the variable, or the absolute value of that.

// stepsAsFloor writes the calls of ceiling, round, trunc, frac and mod with the variable in them with floor. ok is
// false when e has none, or one of which only the function itself is known.
func stepsAsFloor(e ast.Expr, variable string) (out ast.Expr, ok bool) {
	found, known := false, true
	number := func(p, q int64) ast.Expr { return ast.NewNumberLiteral(big.NewRat(p, q)) }
	floor := func(u ast.Expr) ast.Expr { return ast.NewCall("floor", u) }
	minus := func(u ast.Expr) ast.Expr { return ast.NewMul(number(-1, 1), u) }
	trunc := func(u ast.Expr) ast.Expr {
		return ast.NewMul(ast.NewCall("sign", u), floor(ast.NewCall("abs", u)))
	}
	out = mapExprAST(e, func(n ast.Expr) ast.Expr {
		c, isCall := n.(*ast.CallExpr)
		if !isCall || !isJumpOf(c, variable) {
			return n
		}
		u := c.Args[0]
		switch stepFunctionName(c) {
		case "ceiling":
			found = true
			return minus(floor(minus(u)))
		case "trunc":
			found = true
			return trunc(u)
		case "frac":
			found = true
			return ast.NewSub(u, trunc(u))
		case "mod":
			m := c.Args[1]
			if containsVariable(m, variable) {
				known = false
				return n
			}
			found = true
			return ast.NewSub(u, ast.NewMul(m, floor(ast.NewDiv(u, m))))
		case "round":
			if !linearUpToSign(u, variable) {
				known = false
				return n
			}
			found = true
			return floor(ast.NewAdd(u, number(1, 2)))
		}
		return n
	})
	return out, found && known
}

// linearUpToSign reports u = p*x + q or its absolute value, with a number p that is not 0.
func linearUpToSign(u ast.Expr, variable string) bool {
	if c, ok := u.(*ast.CallExpr); ok && stepFunctionName(c) == "abs" {
		u = c.Args[0]
	}
	p, _, ok := affineInSymbol(u, variable)
	if !ok {
		return false
	}
	value, ok := systemValue(ast.Format(p), nil)
	return ok && real(value) != 0
}
