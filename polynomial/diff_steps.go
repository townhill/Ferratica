package polynomial

import (
	"fmt"
	"math/big"
	"slices"

	"ferratica/ast"
)

// Derivatives with floor, ceiling, round, trunc, frac and mod.
//
// Where its argument is continuous, floor is constant on a neighbourhood of every point at which the
// argument is not an integer, and so are the others between their jumps. So a call is a constant for
// the derivative, and the points where it may jump are named in DiffResult.Excluded, by an equation:
// floor(x) = x. frac(u) is u - trunc(u), and mod(u, m) is u - m*floor(u/m).

// diffHoldsSteps reports one of these functions of a variable of the differentiation.
func diffHoldsSteps(e ast.Expr, variables []string) bool {
	return holdsCall(e, func(c *ast.CallExpr) bool {
		return slices.ContainsFunc(variables, func(x string) bool { return isJumpOf(c, x) })
	})
}

func diffWithSteps(e ast.Expr, variables []string) (text string, excluded []string, err error) {
	names := map[string]bool{}
	collectSymbolNames(e, names)
	type standIn struct {
		name string
		call ast.Expr
	}
	var constants []standIn
	restore := func(e ast.Expr) ast.Expr {
		for i := len(constants) - 1; i >= 0; i-- { // a later call may hold an earlier one
			e = substituteSymbolAST(e, constants[i].name, constants[i].call)
		}
		return e
	}
	constant := func(call ast.Expr) ast.Expr {
		for _, c := range constants {
			if sameExprAST(c.call, call) {
				return ast.NewVariable(c.name)
			}
		}
		name := ""
		for n := len(constants); name == "" || names[name]; n++ {
			name = fmt.Sprintf("stepvalue%d", n)
		}
		names[name] = true
		constants = append(constants, standIn{name, call})
		return ast.NewVariable(name)
	}
	exclude := func(parts ...ast.Expr) {
		if point := ast.Format(restore(ast.NewConnective(ast.AndHead, parts...))); !slices.Contains(excluded, point) {
			excluded = append(excluded, point)
		}
	}
	equal := func(a, b ast.Expr) ast.Expr { return ast.NewCall(ast.EqualHead, a, b) }
	half := ast.NewNumberLiteral(big.NewRat(1, 2))
	plain := mapExprAST(e, func(n ast.Expr) ast.Expr {
		c, ok := n.(*ast.CallExpr)
		if !ok || err != nil || !slices.Contains(limitJumpNames, stepFunctionName(c)) {
			return n
		}
		if holdsCall(c, func(inner *ast.CallExpr) bool {
			name := stepFunctionName(inner)
			return ast.IsPiecewiseCall(inner) || name == "heaviside" || name == "sign"
		}) {
			err = fmt.Errorf("the derivative of %s is not known: its argument may jump", ast.Format(restore(c)))
			return n
		}
		u := c.Args[0]
		nonzero := ast.NewCall(ast.NotEqualHead, u, zeroExprAST())
		switch stepFunctionName(c) {
		case "round": // it jumps where u - 1/2 is an integer
			exclude(equal(ast.NewCall("floor", u), ast.NewSub(u, half)))
		case "trunc":
			exclude(equal(c, u), nonzero)
		case "frac":
			exclude(equal(c, zeroExprAST()), nonzero)
			return ast.NewSub(u, constant(ast.NewCall("trunc", u)))
		case "mod":
			exclude(equal(c, zeroExprAST()))
			m := c.Args[1]
			return ast.NewSub(u, ast.NewMul(m, constant(ast.NewCall("floor", ast.NewDiv(u, m)))))
		default:
			exclude(equal(c, u))
		}
		return constant(c)
	})
	if err != nil {
		return "", nil, err
	}
	text, points, err := diffEntry(plain, variables)
	if err != nil {
		return "", nil, err
	}
	d, err := parseStandaloneExpr(text)
	if err != nil {
		return "", nil, err
	}
	for _, p := range points {
		point, err := parseCondition(p)
		if err != nil {
			return "", nil, err
		}
		exclude(point)
	}
	return TidyDisplayString(ast.Format(restore(d))), excluded, nil
}

// parseCondition reads a relation, or several joined by "and" and "or". Only a function by cases holds
// one in the grammar.
func parseCondition(text string) (ast.Expr, error) {
	parsed, err := parseStandaloneExpr(ast.PiecewiseHead + "(1, " + text + ")")
	if err != nil {
		return nil, fmt.Errorf("the condition %q could not be read: %w", text, err)
	}
	c, ok := parsed.(*ast.CallExpr)
	if !ok || !ast.IsPiecewiseCall(c) || len(c.Args) != 2 {
		return nil, fmt.Errorf("the condition %q could not be read", text)
	}
	return c.Args[1], nil
}
