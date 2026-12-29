package polynomial

// Roots of negative numbers (Ferratica-06h36).
//
// The principal value of a^(p/q) for a rational a < 0 is |a|^(p/q)*exp(i*pi*p/q) (Corless-Jeffrey 1996, p.28: the
// argument of a is pi). The builder takes a root in its own field instead, -1 for cbrt(-1), so x + cbrt(-1) + 1 became x,
// and x/(cbrt(-1)+1) a division by 0. Written with exp(i*pi*p/q) the root is a constant that it reads rightly, in
// radicals where q divides 12 (exactConstantCallValue).
//
// Square roots are left alone: dependent_numeric_constants.go writes sqrt(-2) as i*sqrt(2) where another constant depends
// on it.

import (
	"math/big"
	"strings"

	"ferratica/ast"
)

// principalRootValue returns the principal value of the node n when n is a root of index 3 or more of a negative rational
// number, written as a power, as cbrt or as exp(r*log(a)).
func principalRootValue(n ast.Expr) (ast.Expr, bool) {
	radicand, exponent, ok := numericPower(n)
	if !ok || radicand.Sign() >= 0 || exponent.IsInt() {
		return nil, false
	}
	if _, isExp := expArgument(n); !isExp && exponent.Denom().Cmp(big.NewInt(2)) == 0 {
		return nil, false
	}
	angle := ast.NewMul(ast.NewMul(ast.NewNumberLiteral(exponent), ast.NewVariable("pi")), imaginaryUnit())
	unit, ok := exactConstantCallValue("exp", angle)
	if !ok {
		unit = ast.NewCall("exp", angle)
	}
	size := new(big.Rat).Abs(radicand)
	if size.Cmp(big.NewRat(1, 1)) == 0 {
		return unit, true
	}
	return ast.NewMul(ast.NewPower(ast.NewNumberLiteral(size), ast.NewNumberLiteral(exponent)), unit), true
}

// numericPower reads n as a^r with rational a and r.
func numericPower(n ast.Expr) (radicand, exponent *big.Rat, ok bool) {
	base, exponent, ok := rationalPower(n)
	if !ok {
		return nil, nil, false
	}
	radicand, ok = evalNumericRationalConstant(base)
	if _, isExp := expArgument(n); isExp && ok && radicand.Sign() == 0 {
		return nil, nil, false // log(0)
	}
	return radicand, exponent, ok
}

// rationalPower reads n as u^r with rational r: a power, sqrt(u), cbrt(u) or exp(r*log(u)), which is u^r by definition.
func rationalPower(n ast.Expr) (u ast.Expr, r *big.Rat, ok bool) {
	switch node := n.(type) {
	case *ast.BinaryExpr:
		if node.Op != ast.BinaryPow {
			return nil, nil, false
		}
		r, ok = evalNumericRationalConstant(node.Right)
		return node.Left, r, ok
	case *ast.CallExpr:
		if node.Callee == nil || len(node.Args) != 1 {
			return nil, nil, false
		}
		switch strings.ToLower(node.Callee.Name) {
		case "sqrt":
			return node.Args[0], big.NewRat(1, 2), true
		case "cbrt":
			return node.Args[0], big.NewRat(1, 3), true
		case "exp":
			return rationalMultipleOfLog(node.Args[0])
		}
	}
	return nil, nil, false
}

func expArgument(n ast.Expr) (ast.Expr, bool) {
	call, ok := n.(*ast.CallExpr)
	if !ok || call.Callee == nil || len(call.Args) != 1 || !strings.EqualFold(call.Callee.Name, "exp") {
		return nil, false
	}
	return call.Args[0], true
}

// rationalMultipleOfLog reads e as r*log(u) with rational r.
func rationalMultipleOfLog(e ast.Expr) (u ast.Expr, r *big.Rat, ok bool) {
	switch n := e.(type) {
	case *ast.CallExpr:
		if n.Callee == nil || len(n.Args) != 1 || !strings.EqualFold(n.Callee.Name, "log") && !strings.EqualFold(n.Callee.Name, "ln") {
			return nil, nil, false
		}
		return n.Args[0], big.NewRat(1, 1), true
	case *ast.UnaryExpr:
		u, r, ok = rationalMultipleOfLog(n.Expr)
		if ok && n.Op == ast.UnaryMinus {
			r = new(big.Rat).Neg(r)
		}
		return u, r, ok
	case *ast.BinaryExpr:
		if n.Op != ast.BinaryMul && n.Op != ast.BinaryDiv {
			return nil, nil, false
		}
		if n.Op == ast.BinaryMul {
			if factor, isNumber := evalNumericRationalConstant(n.Left); isNumber {
				u, r, ok = rationalMultipleOfLog(n.Right)
				if !ok {
					return nil, nil, false
				}
				return u, new(big.Rat).Mul(r, factor), true
			}
		}
		factor, isNumber := evalNumericRationalConstant(n.Right)
		if !isNumber || n.Op == ast.BinaryDiv && factor.Sign() == 0 {
			return nil, nil, false
		}
		if u, r, ok = rationalMultipleOfLog(n.Left); !ok {
			return nil, nil, false
		}
		if n.Op == ast.BinaryDiv {
			factor = new(big.Rat).Inv(factor)
		}
		return u, new(big.Rat).Mul(r, factor), true
	}
	return nil, nil, false
}

// holdsChosenRoot reports a root in e that the builder may read as another root of the same number: it reads (x^3)^(1/3)
// as x and (-8)^(1/3) as -2, so its element is not the value of e. The root of a positive number is the positive one.
func holdsChosenRoot(e ast.Expr) bool {
	if u, r, ok := rationalPower(e); ok && !r.IsInt() {
		if a, isNumber := evalNumericRationalConstant(u); !isNumber || a.Sign() < 0 {
			return true
		}
	}
	switch n := e.(type) {
	case *ast.UnaryExpr:
		return holdsChosenRoot(n.Expr)
	case *ast.BinaryExpr:
		return holdsChosenRoot(n.Left) || holdsChosenRoot(n.Right)
	case *ast.CallExpr:
		for _, a := range n.Args {
			if holdsChosenRoot(a) {
				return true
			}
		}
	}
	return false
}
