package polynomial

import (
	"fmt"
	"math/big"
	"strings"

	"ferratica/ast"
)

// Exact rules for the Bessel functions J, Y, I and K: values at 0, negative orders and derivatives. The equations
// are those of the NIST Handbook of Mathematical Functions, chapter 10. An answer keeps the spelling of the name in
// the input, but for the derivative of a call with symbols in its order. The series and limits are in bessel_series.go and bessel_limit.go, the integrals in bessel_integrate.go and
// the differential equation in dsolve_bessel.go.

// besselKind is the letter of a Bessel function, 'J', 'Y', 'I' or 'K', and 0 for another function.
func besselKind(name string) byte {
	switch {
	case isBesselJLikeName(name):
		return 'J'
	case isBesselYLikeName(name):
		return 'Y'
	case isBesselILikeName(name):
		return 'I'
	case isBesselKLikeName(name):
		return 'K'
	}
	return 0
}

// besselCall reads e as a call of a Bessel function of an order and an argument.
func besselCall(e ast.Expr) (call *ast.CallExpr, kind byte) {
	call, ok := e.(*ast.CallExpr)
	if !ok || call.Callee == nil || len(call.Args) != 2 {
		return nil, 0
	}
	if kind = besselKind(call.Callee.Name); kind == 0 {
		return nil, 0
	}
	return call, kind
}

// containsBesselCall reports a Bessel function, or a zero of one, anywhere in e.
func containsBesselCall(e ast.Expr) bool {
	found := false
	mapExprAST(e, func(n ast.Expr) ast.Expr {
		if call, ok := n.(*ast.CallExpr); ok && call.Callee != nil {
			lower := strings.ToLower(call.Callee.Name)
			found = found || besselKind(lower) != 0 || lower == "besselj_zero" || lower == "bessely_zero"
		}
		return n
	})
	return found
}

// besselIntegerOrder reads an order that is an integer of moderate size.
func besselIntegerOrder(order ast.Expr) (int, bool) {
	r, ok := evalNumericRat(order)
	if !ok || !r.IsInt() || !r.Num().IsInt64() {
		return 0, false
	}
	if n := r.Num().Int64(); n >= -1e6 && n <= 1e6 {
		return int(n), true
	}
	return 0, false
}

func negatedAST(e ast.Expr) ast.Expr { return &ast.UnaryExpr{Op: ast.UnaryMinus, Expr: e} }

func integerAST(n int64) ast.Expr { return ast.NewNumberLiteral(big.NewRat(n, 1)) }

// besselFold writes a call with a number for its order in its simplest form: the order as one number and, by
// (10.4.1), (10.27.1) and (10.27.3), not negative where the function of the negative order is one of the positive,
//
//	J_(-n) = (-1)^n J_n,  Y_(-n) = (-1)^n Y_n,  I_(-n) = I_n  for an integer n,  K_(-nu) = K_nu,
//
// and the value at 0 of J and I, 1 for the order 0 and 0 for another integer or positive order (10.2.2), (10.25.2).
// All these hold on the principal branches for every argument. ok is false where nothing changes.
func besselFold(e ast.Expr) (out ast.Expr, ok bool) {
	call, kind := besselCall(e)
	if call == nil {
		return e, false
	}
	order, numeric := evalNumericRat(call.Args[0])
	if !numeric {
		return e, false
	}
	if (kind == 'J' || kind == 'I') && isZeroAST(call.Args[1]) && (order.IsInt() || order.Sign() > 0) {
		if order.Sign() == 0 {
			return integerAST(1), true
		}
		return integerAST(0), true
	}
	negative := false
	folded := new(big.Rat).Set(order)
	if order.Sign() < 0 && (order.IsInt() || kind == 'K') {
		folded.Neg(folded)
		negative = (kind == 'J' || kind == 'Y') && order.Num().Bit(0) == 1
	}
	if literal, isLiteral := call.Args[0].(*ast.NumberLiteral); isLiteral && literal.Value.Cmp(folded) == 0 {
		return e, false
	}
	if folded.Cmp(order) == 0 && ast.Format(call.Args[0]) == ast.Format(explicitRationalExponentAST(folded)) {
		return e, false
	}
	out = ast.NewCall(call.Callee.Name, explicitRationalExponentAST(folded), call.Args[1])
	if negative {
		out = negatedAST(out)
	}
	return out, true
}

// besselFoldAll applies besselFold everywhere in e.
func besselFoldAll(e ast.Expr) (ast.Expr, bool) {
	changed := false
	out := mapExprAST(e, func(n ast.Expr) ast.Expr {
		folded, ok := besselFold(n)
		changed = changed || ok
		return folded
	})
	return out, changed
}

// besselShifted is the call with the order nu + by.
func besselShifted(call *ast.CallExpr, by int64) ast.Expr {
	order := call.Args[0]
	var shifted ast.Expr
	if r, ok := evalNumericRat(order); ok {
		shifted = explicitRationalExponentAST(new(big.Rat).Add(r, big.NewRat(by, 1)))
	} else if by < 0 {
		shifted = ast.NewSub(cloneExprAST(order), integerAST(-by))
	} else {
		shifted = ast.NewAdd(cloneExprAST(order), integerAST(by))
	}
	out, _ := besselFold(ast.NewCall(call.Callee.Name, shifted, cloneExprAST(call.Args[1])))
	return out
}

// besselDerivativeInArgument is the derivative of a call with respect to its argument, by (10.6.1), (10.6.3), (10.29.1)
// and (10.29.3):
//
//	J' = (J_(nu-1) - J_(nu+1))/2,  Y alike;  I' = (I_(nu-1) + I_(nu+1))/2;  K' = -(K_(nu-1) + K_(nu+1))/2;
//	J_0' = -J_1,  Y_0' = -Y_1,  I_0' = I_1,  K_0' = -K_1.
func besselDerivativeInArgument(call *ast.CallExpr, kind byte) ast.Expr {
	if isZeroAST(call.Args[0]) {
		next := besselShifted(call, 1)
		if kind == 'I' {
			return next
		}
		return negatedAST(next)
	}
	below, above := besselShifted(call, -1), besselShifted(call, 1)
	half := ratLiteralAST(halfRat)
	switch kind {
	case 'I':
		return ast.NewMul(half, ast.NewAdd(below, above))
	case 'K':
		return negatedAST(ast.NewMul(half, ast.NewAdd(below, above)))
	}
	if minus, ok := below.(*ast.UnaryExpr); ok && minus.Op == ast.UnaryMinus {
		return negatedAST(ast.NewMul(half, ast.NewAdd(minus.Expr, above)))
	}
	return ast.NewMul(half, ast.NewSub(below, above))
}

// besselDerivative is the derivative of a call with respect to variable. The derivative with respect to the order
// (10.15.1) is no function that this program has, so an order with the variable in it is declined.
func besselDerivative(call *ast.CallExpr, kind byte, variable string, diffArg func(ast.Expr, string) (ast.Expr, error)) (ast.Expr, error) {
	if containsVariable(call.Args[0], variable) {
		return nil, fmt.Errorf("no rule for the derivative of %s with respect to its order", call.Callee.Name)
	}
	if _, numeric := evalNumericRat(call.Args[0]); !numeric { // an order with symbols has always been answered in this spelling
		call = ast.NewCall("Bessel"+string(kind), call.Args[0], call.Args[1])
	}
	argDeriv, err := diffArg(call.Args[1], variable)
	if err != nil {
		return nil, err
	}
	return multiplyByDerivative(besselDerivativeInArgument(call, kind), argDeriv), nil
}
